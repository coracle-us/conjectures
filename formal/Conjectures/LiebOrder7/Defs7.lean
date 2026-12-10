import Conjectures.LiebOrder6.Defs6
import Conjectures.LiebOrder6.FastWBSOS

/-!
# Lieb's Permanental Dominance Conjecture (Order 7): Core Definitions & WB-SOS Engine

Provides the foundational infrastructure for `Conjectures.LiebOrder7`:
1. Exact quadratic integer ring `ZBeta7 = ℤ[(1 + i√7)/2]` (`beta7 = (-1 + i√7)/2`, `β² + β + 2 = 0`)
   with `conj` and homomorphisms into `ℂ` (alongside `ZOmega` from `LiebOrder6.Defs6`).
2. Unboxed 7-element permutation type `P7` and lexicographic bijection
   `perm7Equiv : Fin 5040 ≃ Equiv.Perm (Fin 7)` with chunked `forall_fin5040` helpers.
3. Universal certificate dominance bridge `dominance_of_cert7_C` and fast BFS subgroup membership
   lemmas `closure2_mem_iff7` and `closure3_mem_iff7`.
4. Unified degree-7 Walled-Brauer Gram realization theorem `wb7_canonical_realizable` covering all
   5 canonical contraction blocks (`B52_1`, `B52_2`, `B43_1`, `B43_2`, `B43_3`) and all `S_7`-conjugates
   simultaneously via pure unboxed `P7` pair arithmetic `wbPairP7`.
5. `OrbitData7` structure and O(1) `P7`-based verification bridges (`toRep_conj_of_p7`,
   `invOrb_spec_of_p7`, `countOrb5040`, `orb_conj_inv_of_closure2_7`, `orb_conj_inv_of_closure3_7`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5 LiebOrder6

namespace LiebOrder7

/-! ## 1. Quadratic Integer Ring `ZBeta7` (`β = (-1 + i√7)/2`) -/

/-- Root `β_7 = (-1 + i√7)/2` satisfying `β_7^2 + β_7 + 2 = 0` and `star β_7 = -1 - β_7`. -/
noncomputable def beta7 : ℂ := ⟨-1 / 2, Real.sqrt 7 / 2⟩

lemma beta7_sq : beta7 * beta7 = -beta7 - 2 := by
  have hsq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [beta7] <;> nlinarith [hsq]

lemma beta7_star : star beta7 = -1 - beta7 := by
  apply Complex.ext <;> (simp [beta7]; try norm_num)

/-- Algebraic integers `a + b * β_7` in `ℤ[(1 + i√7)/2]`. -/
structure ZBeta7 where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace ZBeta7
def zero : ZBeta7 := ⟨0, 0⟩
def add (x y : ZBeta7) : ZBeta7 := ⟨x.a + y.a, x.b + y.b⟩
def mul (x y : ZBeta7) : ZBeta7 := ⟨x.a * y.a - 2 * x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def conj (x : ZBeta7) : ZBeta7 := ⟨x.a - x.b, -x.b⟩
def smulInt (k : ℤ) (x : ZBeta7) : ZBeta7 := ⟨k * x.a, k * x.b⟩
noncomputable def toC (x : ZBeta7) : ℂ := (x.a : ℂ) + (x.b : ℂ) * beta7

@[simp] lemma toC_zero : toC zero = 0 := by simp [toC, zero]
lemma toC_add (x y : ZBeta7) : toC (add x y) = toC x + toC y := by simp [toC, add]; ring
lemma toC_mul (x y : ZBeta7) : toC (mul x y) = toC x * toC y := by
  dsimp [toC, mul]
  push_cast
  linear_combination -(x.b : ℂ) * (y.b : ℂ) * beta7_sq
lemma toC_conj (x : ZBeta7) : toC (conj x) = star (toC x) := by
  dsimp [toC, conj]
  simp only [map_add, map_mul, map_intCast]
  simp only [← Complex.star_def, beta7_star]
  push_cast
  ring
lemma toC_smulInt (k : ℤ) (x : ZBeta7) : toC (smulInt k x) = (k : ℂ) * toC x := by
  simp [toC, smulInt]; ring
end ZBeta7

lemma zomega_toC_smulNat (n : ℕ) (x : ZOmega) :
    ZOmega.toC (ZOmega.smulInt (n : ℤ) x) = (n : ℂ) * ZOmega.toC x := by
  rw [ZOmega.toC_smulInt]; simp

lemma zbeta7_toC_smulNat (n : ℕ) (x : ZBeta7) :
    ZBeta7.toC (ZBeta7.smulInt (n : ℤ) x) = (n : ℂ) * ZBeta7.toC x := by
  rw [ZBeta7.toC_smulInt]; simp

/-- Compatibility alias `ZHeegner7 := ZBeta7` for character-table and certificate modules. -/
abbrev ZHeegner7 := ZBeta7

namespace ZHeegner7
abbrev zero : ZHeegner7 := ZBeta7.zero
abbrev add := ZBeta7.add
abbrev mul := ZBeta7.mul
abbrev conj := ZBeta7.conj
abbrev smulInt := ZBeta7.smulInt
noncomputable abbrev toC := ZBeta7.toC
abbrev toC_zero := ZBeta7.toC_zero
abbrev toC_add := ZBeta7.toC_add
abbrev toC_mul := ZBeta7.toC_mul
abbrev toC_conj := ZBeta7.toC_conj
abbrev toC_smulInt := ZBeta7.toC_smulInt
end ZHeegner7

/-! ## 2. Unboxed `P7` & Lexicographic `Fin 5040 ≃ Equiv.Perm (Fin 7)` -/

/-- Unboxed 7-element tuple of naturals representing a permutation of `{0..6}` with zero proof
overhead during kernel reduction. -/
structure P7 where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  p6 : Nat
  deriving DecidableEq, Repr

namespace P7

def get (p : P7) : Nat → Nat
  | 0 => p.p0
  | 1 => p.p1
  | 2 => p.p2
  | 3 => p.p3
  | 4 => p.p4
  | 5 => p.p5
  | _ => p.p6

def comp (p q : P7) : P7 :=
  ⟨p.get q.p0, p.get q.p1, p.get q.p2, p.get q.p3, p.get q.p4, p.get q.p5, p.get q.p6⟩

def findPos (p : P7) (y : Nat) : Nat :=
  if p.p0 == y then 0
  else if p.p1 == y then 1
  else if p.p2 == y then 2
  else if p.p3 == y then 3
  else if p.p4 == y then 4
  else if p.p5 == y then 5
  else 6

def inv (p : P7) : P7 :=
  ⟨p.findPos 0, p.findPos 1, p.findPos 2, p.findPos 3, p.findPos 4, p.findPos 5, p.findPos 6⟩

def lehmer (p : P7) : Nat :=
  let a := p.p0
  let b := p.p1
  let c := p.p2
  let d := p.p3
  let e := p.p4
  let f := p.p5
  let b' := if b < a then b else b - 1
  let c' := c - ((if c < a then 0 else 1) + (if c < b then 0 else 1))
  let d' := d - ((if d < a then 0 else 1) + (if d < b then 0 else 1) + (if d < c then 0 else 1))
  let e' := e - ((if e < a then 0 else 1) + (if e < b then 0 else 1) +
    (if e < c then 0 else 1) + (if e < d then 0 else 1))
  let f' := f - ((if f < a then 0 else 1) + (if f < b then 0 else 1) +
    (if f < c then 0 else 1) + (if f < d then 0 else 1) + (if f < e then 0 else 1))
  720 * a + 120 * b' + 24 * c' + 6 * d' + 2 * e' + f'

def ofPerm (σ : Equiv.Perm (Fin 7)) : P7 :=
  ⟨(σ 0).1, (σ 1).1, (σ 2).1, (σ 3).1, (σ 4).1, (σ 5).1, (σ 6).1⟩

lemma get_ofPerm (σ : Equiv.Perm (Fin 7)) (i : Fin 7) : (ofPerm σ).get i.1 = (σ i).1 := by
  fin_cases i <;> rfl

lemma ofPerm_mul (σ τ : Equiv.Perm (Fin 7)) : ofPerm (σ * τ) = (ofPerm σ).comp (ofPerm τ) := by
  unfold ofPerm comp
  simp only [Equiv.Perm.mul_apply, ← get_ofPerm σ]
  rfl

lemma ext_fin7 {p q : P7} (h : ∀ i : Fin 7, p.get i.1 = q.get i.1) : p = q := by
  cases p; cases q
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6
  simp only [get] at h0 h1 h2 h3 h4 h5 h6
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl

end P7

private def popAt7 : List Nat → Nat → Nat × List Nat
  | x :: xs, 0 => (x, xs)
  | x :: xs, n + 1 => let r := popAt7 xs n; (r.1, x :: r.2)
  | [], _ => (0, [])

/-- Lexicographic Lehmer decoder `k ∈ [0..5039] ↦ P7`, matching `itertools.permutations(range(7))`. -/
def p7OfNat (k : Nat) : P7 :=
  let d0 := k / 720; let r0 := k % 720
  let d1 := r0 / 120; let r1 := r0 % 120
  let d2 := r1 / 24; let r2 := r1 % 24
  let d3 := r2 / 6;  let r3 := r2 % 6
  let d4 := r3 / 2;  let d5 := r3 % 2
  let (v0, l1) := popAt7 [0, 1, 2, 3, 4, 5, 6] d0
  let (v1, l2) := popAt7 l1 d1
  let (v2, l3) := popAt7 l2 d2
  let (v3, l4) := popAt7 l3 d3
  let (v4, l5) := popAt7 l4 d4
  let (v5, l6) := popAt7 l5 d5
  let v6 := l6.headD 0
  ⟨v0, v1, v2, v3, v4, v5, v6⟩

/-- Split universal quantification over `Fin 5040` into `Fin 70 × Fin 72` for fast kernel `decide`. -/
lemma forall_fin5040 {P : Fin 5040 → Prop}
    (h : ∀ q : Fin 70, ∀ r : Fin 72, P ⟨72 * q.1 + r.1, by omega⟩) :
    ∀ k : Fin 5040, P k := by
  intro k
  have hk : (⟨72 * (k.1 / 72) + k.1 % 72, by omega⟩ : Fin 5040) = k := by
    apply Fin.ext; dsimp; omega
  rw [← hk]
  exact h ⟨k.1 / 72, by omega⟩ ⟨k.1 % 72, by omega⟩

/-- Split universal quantification over `Fin 5040` into 7 chunks of `30 × 24` (`Fin 30 × Fin 24`). -/
lemma forall_fin5040_7 {P : Fin 5040 → Prop}
    (h0 : ∀ q : Fin 30, ∀ r : Fin 24, P ⟨24 * q.1 + r.1, by omega⟩)
    (h1 : ∀ q : Fin 30, ∀ r : Fin 24, P ⟨720 + (24 * q.1 + r.1), by omega⟩)
    (h2 : ∀ q : Fin 30, ∀ r : Fin 24, P ⟨1440 + (24 * q.1 + r.1), by omega⟩)
    (h3 : ∀ q : Fin 30, ∀ r : Fin 24, P ⟨2160 + (24 * q.1 + r.1), by omega⟩)
    (h4 : ∀ q : Fin 30, ∀ r : Fin 24, P ⟨2880 + (24 * q.1 + r.1), by omega⟩)
    (h5 : ∀ q : Fin 30, ∀ r : Fin 24, P ⟨3600 + (24 * q.1 + r.1), by omega⟩)
    (h6 : ∀ q : Fin 30, ∀ r : Fin 24, P ⟨4320 + (24 * q.1 + r.1), by omega⟩) :
    ∀ k : Fin 5040, P k := by
  intro k
  let q : Fin 30 := ⟨(k.1 % 720) / 24, by omega⟩
  let r : Fin 24 := ⟨(k.1 % 720) % 24, by omega⟩
  have hlt : k.1 / 720 < 7 := by omega
  interval_cases hq : k.1 / 720
  · have hk : (⟨24 * q.1 + r.1, by omega⟩ : Fin 5040) = k := by apply Fin.ext; dsimp [q, r]; omega
    rw [← hk]; exact h0 q r
  · have hk : (⟨720 + (24 * q.1 + r.1), by omega⟩ : Fin 5040) = k := by apply Fin.ext; dsimp [q, r]; omega
    rw [← hk]; exact h1 q r
  · have hk : (⟨1440 + (24 * q.1 + r.1), by omega⟩ : Fin 5040) = k := by apply Fin.ext; dsimp [q, r]; omega
    rw [← hk]; exact h2 q r
  · have hk : (⟨2160 + (24 * q.1 + r.1), by omega⟩ : Fin 5040) = k := by apply Fin.ext; dsimp [q, r]; omega
    rw [← hk]; exact h3 q r
  · have hk : (⟨2880 + (24 * q.1 + r.1), by omega⟩ : Fin 5040) = k := by apply Fin.ext; dsimp [q, r]; omega
    rw [← hk]; exact h4 q r
  · have hk : (⟨3600 + (24 * q.1 + r.1), by omega⟩ : Fin 5040) = k := by apply Fin.ext; dsimp [q, r]; omega
    rw [← hk]; exact h5 q r
  · have hk : (⟨4320 + (24 * q.1 + r.1), by omega⟩ : Fin 5040) = k := by apply Fin.ext; dsimp [q, r]; omega
    rw [← hk]; exact h6 q r

private lemma p7OfNat_lt : ∀ k : Fin 5040, ∀ i : Fin 7, (p7OfNat k.1).get i.1 < 7 :=
  forall_fin5040_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma p7OfNat_inv_lt : ∀ k : Fin 5040, ∀ i : Fin 7, (p7OfNat k.1).inv.get i.1 < 7 :=
  forall_fin5040_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma p7OfNat_left_inv :
    ∀ k : Fin 5040, ∀ i : Fin 7, (p7OfNat k.1).inv.get ((p7OfNat k.1).get i.1) = i.1 :=
  forall_fin5040_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma p7OfNat_right_inv :
    ∀ k : Fin 5040, ∀ i : Fin 7, (p7OfNat k.1).get ((p7OfNat k.1).inv.get i.1) = i.1 :=
  forall_fin5040_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma p7OfNat_lehmer : ∀ k : Fin 5040, (p7OfNat k.1).lehmer = k.1 :=
  forall_fin5040_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Lexicographic enumeration `Fin 5040 → Equiv.Perm (Fin 7)`. -/
def perm7OfFin (k : Fin 5040) : Equiv.Perm (Fin 7) where
  toFun i := ⟨(p7OfNat k.1).get i.1, p7OfNat_lt k i⟩
  invFun i := ⟨(p7OfNat k.1).inv.get i.1, p7OfNat_inv_lt k i⟩
  left_inv i := Fin.ext (p7OfNat_left_inv k i)
  right_inv i := Fin.ext (p7OfNat_right_inv k i)

/-- Lehmer-code index `Equiv.Perm (Fin 7) → Fin 5040`. -/
def finOfPerm7 (σ : Equiv.Perm (Fin 7)) : Fin 5040 :=
  ⟨(P7.ofPerm σ).lehmer % 5040, Nat.mod_lt _ (by decide)⟩

lemma p7_ofPerm_perm7OfFin (k : Fin 5040) : P7.ofPerm (perm7OfFin k) = p7OfNat k.1 := by
  apply P7.ext_fin7
  intro i
  rw [P7.get_ofPerm]
  rfl

lemma finOfPerm7_perm7OfFin (k : Fin 5040) : finOfPerm7 (perm7OfFin k) = k := by
  apply Fin.ext
  change (P7.ofPerm (perm7OfFin k)).lehmer % 5040 = k.1
  rw [p7_ofPerm_perm7OfFin, p7OfNat_lehmer, Nat.mod_eq_of_lt k.2]

lemma perm7OfFin_finOfPerm7 : ∀ σ : Equiv.Perm (Fin 7), perm7OfFin (finOfPerm7 σ) = σ := by
  have hbij : Function.Bijective perm7OfFin :=
    (Fintype.bijective_iff_injective_and_card perm7OfFin).mpr
      ⟨Function.LeftInverse.injective finOfPerm7_perm7OfFin, by simp [Fintype.card_perm]; decide⟩
  intro σ
  rcases hbij.2 σ with ⟨k, rfl⟩
  rw [finOfPerm7_perm7OfFin]

/-- Canonical lexicographic bijection `Fin 5040 ≃ Equiv.Perm (Fin 7)`. -/
def perm7Equiv : Fin 5040 ≃ Equiv.Perm (Fin 7) :=
  ⟨perm7OfFin, finOfPerm7, finOfPerm7_perm7OfFin, perm7OfFin_finOfPerm7⟩

lemma p7_ofPerm_inv (σ : Equiv.Perm (Fin 7)) : P7.ofPerm σ⁻¹ = (P7.ofPerm σ).inv := by
  have h := perm7OfFin_finOfPerm7 σ
  rw [← h, p7_ofPerm_perm7OfFin]
  apply P7.ext_fin7
  intro i
  rw [P7.get_ofPerm]
  rfl

lemma p7_lehmer_ofPerm (σ : Equiv.Perm (Fin 7)) : (P7.ofPerm σ).lehmer = (finOfPerm7 σ).1 := by
  have h := perm7OfFin_finOfPerm7 σ
  conv_lhs => rw [← h]
  rw [p7_ofPerm_perm7OfFin, p7OfNat_lehmer]

lemma perm7_conj_sum_equiv (g : Equiv.Perm (Fin 7)) (f : Equiv.Perm (Fin 7) → ℂ) :
    ∑ k : Fin 5040, f (g * perm7OfFin k * g⁻¹) = ∑ k : Fin 5040, f (perm7OfFin k) := by
  let e : Fin 5040 ≃ Fin 5040 :=
    perm7Equiv.trans ((Equiv.mulLeft g).trans ((Equiv.mulRight g⁻¹).trans perm7Equiv.symm))
  refine Fintype.sum_equiv e _ _ fun k => ?_
  change f (g * perm7OfFin k * g⁻¹) = f (perm7OfFin (finOfPerm7 (g * perm7OfFin k * g⁻¹)))
  rw [perm7OfFin_finOfPerm7]

/-! ## 3. Universal Certificate Dominance Bridge & Fast Subgroup Closure Helpers -/

open scoped Classical in
/-- Universal bridge converting any nonnegative linear form over `Fin 5040 → ℂ` matching
`scale * (1 - (χ 1)⁻¹ χ)` into permanental dominance `(d_chi_H H χ A).re ≤ A.permanent.re`. -/
lemma dominance_of_cert7_C (H : Subgroup (Equiv.Perm (Fin 7))) (χ : H → ℂ)
    (target : Fin 5040 → ℂ) (scale : ℕ) (hscale : 0 < scale)
    (hmatch : ∀ k : Fin 5040, target k = (scale : ℂ) *
      (1 - if h : perm7OfFin k ∈ H then (χ 1)⁻¹ * χ ⟨perm7OfFin k, h⟩ else 0))
    {A : Matrix (Fin 7) (Fin 7) ℂ}
    (hcert : 0 ≤ (∑ k : Fin 5040, target k * permProd A (perm7OfFin k)).re) :
    (d_chi_H H χ A).re ≤ A.permanent.re := by
  have hsum :
      ∑ k : Fin 5040, target k * permProd A (perm7OfFin k) =
        (scale : ℂ) * (A.permanent - d_chi_H H χ A) := by
    simp_rw [hmatch, mul_assoc, ← Finset.mul_sum]
    apply congrArg ((scale : ℂ) * ·)
    rw [permanent_eq_sum_permProd, ← Fintype.sum_equiv perm7Equiv _ _ (fun _ => rfl)]
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
    apply congrArg (_ - ·)
    unfold d_chi_H
    rw [Finset.mul_sum]
    have hs :
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 7) => σ ∈ H),
          (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ =
        ∑ σ : H, (if h : σ.1 ∈ H then (χ 1)⁻¹ * χ ⟨σ.1, h⟩ else 0) * permProd A σ.1 :=
      Finset.sum_subtype _ (fun _ => by simp) _
    rw [Finset.sum_filter] at hs
    have hrhs : ∑ σ : Equiv.Perm (Fin 7),
        (if σ ∈ H then (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ else 0) =
        ∑ σ : Equiv.Perm (Fin 7),
          (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h : σ ∈ H <;> simp [h]
    rw [hrhs] at hs
    have hperm : ∑ k : Fin 5040,
        (if h : perm7OfFin k ∈ H then (χ 1)⁻¹ * χ ⟨perm7OfFin k, h⟩ else 0) *
          permProd A (perm7OfFin k) =
        ∑ σ : Equiv.Perm (Fin 7),
          (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ :=
      Fintype.sum_equiv perm7Equiv _ _ (fun _ => rfl)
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

/-- Fast BFS-certificate membership characterization for any 2-generator subgroup of `S_7`. -/
lemma closure2_mem_iff7 (g1 g2 : Fin 5040) (inH : Fin 5040 → Bool)
    (depth : Fin 5040 → Nat) (parent : Fin 5040 → Fin 5040 × Bool)
    (h0 : inH 0 = true)
    (hg1 : inH g1 = true) (hg2 : inH g2 = true)
    (hstep : ∀ k : Fin 5040, inH k = true → k ≠ 0 →
      inH (parent k).1 = true ∧ depth (parent k).1 < depth k ∧
      p7OfNat k.1 = (p7OfNat (parent k).1.1).comp (p7OfNat (if (parent k).2 then g2.1 else g1.1)))
    (hmul1 : ∀ k : Fin 5040, inH k = true →
      inH ⟨((p7OfNat k.1).comp (p7OfNat g1.1)).lehmer % 5040, Nat.mod_lt _ (by decide)⟩ = true)
    (hmul2 : ∀ k : Fin 5040, inH k = true →
      inH ⟨((p7OfNat k.1).comp (p7OfNat g2.1)).lehmer % 5040, Nat.mod_lt _ (by decide)⟩ = true)
    (hinv : ∀ k : Fin 5040, inH k = true →
      inH ⟨(p7OfNat k.1).inv.lehmer % 5040, Nat.mod_lt _ (by decide)⟩ = true) :
    ∀ k : Fin 5040, perm7OfFin k ∈ Subgroup.closure ({perm7OfFin g1, perm7OfFin g2} : Set (Equiv.Perm (Fin 7))) ↔
      inH k = true := by
  have h_one : perm7OfFin 0 = 1 := by
    apply Equiv.ext; intro i; fin_cases i <;> decide
  have h_mul_eq : ∀ a b : Fin 5040,
      finOfPerm7 (perm7OfFin a * perm7OfFin b) =
        ⟨((p7OfNat a.1).comp (p7OfNat b.1)).lehmer % 5040, Nat.mod_lt _ (by decide)⟩ := by
    intro a b
    apply Fin.ext
    change (P7.ofPerm (perm7OfFin a * perm7OfFin b)).lehmer % 5040 = _
    rw [P7.ofPerm_mul, p7_ofPerm_perm7OfFin, p7_ofPerm_perm7OfFin]
  have h_inv_eq : ∀ a : Fin 5040,
      finOfPerm7 (perm7OfFin a)⁻¹ =
        ⟨(p7OfNat a.1).inv.lehmer % 5040, Nat.mod_lt _ (by decide)⟩ := by
    intro a
    apply Fin.ext
    change (P7.ofPerm (perm7OfFin a)⁻¹).lehmer % 5040 = _
    rw [p7_ofPerm_inv, p7_ofPerm_perm7OfFin]
  have h_in_closure : ∀ n : Nat, ∀ k : Fin 5040, depth k ≤ n → inH k = true →
      perm7OfFin k ∈ Subgroup.closure ({perm7OfFin g1, perm7OfFin g2} : Set (Equiv.Perm (Fin 7))) := by
    intro n
    induction n with
    | zero =>
      intro k hdk hk
      by_cases hk0 : k = 0
      · rw [hk0, h_one]; exact Subgroup.one_mem _
      · have hs := (hstep k hk hk0).2.1; omega
    | succ n ih =>
      intro k hdk hk
      by_cases hk0 : k = 0
      · rw [hk0, h_one]; exact Subgroup.one_mem _
      · obtain ⟨hp_in, hp_lt, hp_eq⟩ := hstep k hk hk0
        have hp_mem := ih (parent k).1 (by omega) hp_in
        have hperm_eq : perm7OfFin k =
            perm7OfFin (parent k).1 * perm7OfFin (if (parent k).2 then g2 else g1) := by
          apply Equiv.ext; intro i
          have hget := congr_arg (fun p : P7 => p.get i.1) hp_eq
          have h1 : (perm7OfFin k i).1 = (p7OfNat k.1).get i.1 := rfl
          have h2 : ((perm7OfFin (parent k).1 * perm7OfFin (if (parent k).2 then g2 else g1)) i).1 =
              ((p7OfNat (parent k).1.1).comp (p7OfNat (if (parent k).2 then g2.1 else g1.1))).get i.1 := by
            rw [← P7.get_ofPerm, P7.ofPerm_mul, p7_ofPerm_perm7OfFin, p7_ofPerm_perm7OfFin]
            cases (parent k).2 <;> rfl
          exact Fin.ext (h1.trans (hget.trans h2.symm))
        rw [hperm_eq]
        refine Subgroup.mul_mem _ hp_mem ?_
        cases (parent k).2
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.subset_closure (by simp)
  have h_mul_closed : ∀ n : Nat, ∀ b : Fin 5040, depth b ≤ n → inH b = true →
      ∀ a : Fin 5040, inH a = true → inH (finOfPerm7 (perm7OfFin a * perm7OfFin b)) = true := by
    intro n
    induction n with
    | zero =>
      intro b hdb hb a ha
      by_cases hb0 : b = 0
      · rw [hb0, h_one, mul_one, finOfPerm7_perm7OfFin]; exact ha
      · have hs := (hstep b hb hb0).2.1; omega
    | succ n ih =>
      intro b hdb hb a ha
      by_cases hb0 : b = 0
      · rw [hb0, h_one, mul_one, finOfPerm7_perm7OfFin]; exact ha
      · obtain ⟨hp_in, hp_lt, hp_eq⟩ := hstep b hb hb0
        have hperm_eq : perm7OfFin b =
            perm7OfFin (parent b).1 * perm7OfFin (if (parent b).2 then g2 else g1) := by
          apply Equiv.ext; intro i
          have hget := congr_arg (fun p : P7 => p.get i.1) hp_eq
          have h1 : (perm7OfFin b i).1 = (p7OfNat b.1).get i.1 := rfl
          have h2 : ((perm7OfFin (parent b).1 * perm7OfFin (if (parent b).2 then g2 else g1)) i).1 =
              ((p7OfNat (parent b).1.1).comp (p7OfNat (if (parent b).2 then g2.1 else g1.1))).get i.1 := by
            rw [← P7.get_ofPerm, P7.ofPerm_mul, p7_ofPerm_perm7OfFin, p7_ofPerm_perm7OfFin]
            cases (parent b).2 <;> rfl
          exact Fin.ext (h1.trans (hget.trans h2.symm))
        rw [hperm_eq, ← mul_assoc]
        let c := finOfPerm7 (perm7OfFin a * perm7OfFin (parent b).1)
        have hc : inH c = true := ih (parent b).1 (by omega) hp_in a ha
        have hpc : perm7OfFin a * perm7OfFin (parent b).1 = perm7OfFin c :=
          (perm7OfFin_finOfPerm7 _).symm
        rw [hpc]
        cases hbool : (parent b).2
        · simp only [Bool.false_eq_true, ↓reduceIte, h_mul_eq]; exact hmul1 c hc
        · simp only [↓reduceIte, h_mul_eq]; exact hmul2 c hc
  let H_inH : Subgroup (Equiv.Perm (Fin 7)) :=
    { carrier := {σ | inH (finOfPerm7 σ) = true}
      one_mem' := by
        change inH (finOfPerm7 1) = true
        rw [← h_one, finOfPerm7_perm7OfFin]; exact h0
      mul_mem' := by
        intro σ τ hσ hτ
        change inH (finOfPerm7 (σ * τ)) = true
        rw [← perm7OfFin_finOfPerm7 σ, ← perm7OfFin_finOfPerm7 τ]
        exact h_mul_closed (depth (finOfPerm7 τ)) (finOfPerm7 τ) le_rfl hτ (finOfPerm7 σ) hσ
      inv_mem' := by
        intro σ hσ
        change inH (finOfPerm7 σ⁻¹) = true
        rw [← perm7OfFin_finOfPerm7 σ, h_inv_eq]
        exact hinv (finOfPerm7 σ) hσ }
  have hle : Subgroup.closure ({perm7OfFin g1, perm7OfFin g2} : Set (Equiv.Perm (Fin 7))) ≤ H_inH := by
    rw [Subgroup.closure_le]
    intro σ hσ
    rcases hσ with rfl | rfl
    · change inH (finOfPerm7 (perm7OfFin g1)) = true; rw [finOfPerm7_perm7OfFin]; exact hg1
    · change inH (finOfPerm7 (perm7OfFin g2)) = true; rw [finOfPerm7_perm7OfFin]; exact hg2
  intro k
  constructor
  · intro hk
    have hmem : perm7OfFin k ∈ H_inH := hle hk
    change inH (finOfPerm7 (perm7OfFin k)) = true at hmem
    rwa [finOfPerm7_perm7OfFin] at hmem
  · intro hk
    exact h_in_closure (depth k) k le_rfl hk

/-! ## 4. Unified Degree-7 Walled-Brauer SOS Engine -/

private lemma perm_preserves_lt_iff7 {k : ℕ} (σ : Equiv.Perm (Fin 7))
    (h : ∀ i : Fin 7, i.1 < k → (σ i).1 < k) (i : Fin 7) :
    (σ i).1 < k ↔ i.1 < k := by
  let S : Finset (Fin 7) := Finset.univ.filter (fun x : Fin 7 => x.1 < k)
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

private lemma perm_inv_preserves_lt_iff7 {k : ℕ} (σ : Equiv.Perm (Fin 7))
    (h : ∀ i : Fin 7, i.1 < k → (σ i).1 < k) (i : Fin 7) :
    (σ⁻¹ i).1 < k ↔ i.1 < k := by
  have h1 := perm_preserves_lt_iff7 σ h (σ⁻¹ i)
  simpa using h1.symm

/-- Composite domain bijection `wbDom7 k σ₁ σ₂`: acts as `σ₂` on `{0..k-1}` and `σ₁` on `{k..6}`. -/
def wbDom7 (k : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin 7))
    (h₁ : ∀ i : Fin 7, i.1 < k → (σ₁ i).1 < k)
    (h₂ : ∀ i : Fin 7, i.1 < k → (σ₂ i).1 < k) : Equiv.Perm (Fin 7) where
  toFun i := if i.1 < k then σ₂ i else σ₁ i
  invFun x := if x.1 < k then σ₂⁻¹ x else σ₁⁻¹ x
  left_inv i := by
    by_cases hi : i.1 < k
    · have h2 : (σ₂ i).1 < k := h₂ i hi
      simp [hi, h2]
    · have h1 : ¬ (σ₁ i).1 < k := fun hc => hi ((perm_preserves_lt_iff7 σ₁ h₁ i).mp hc)
      simp [hi, h1]
  right_inv x := by
    by_cases hx : x.1 < k
    · have h2 : (σ₂⁻¹ x).1 < k := (perm_inv_preserves_lt_iff7 σ₂ h₂ x).mpr hx
      change (if (if x.1 < k then σ₂⁻¹ x else σ₁⁻¹ x).1 < k
        then σ₂ (if x.1 < k then σ₂⁻¹ x else σ₁⁻¹ x)
        else σ₁ (if x.1 < k then σ₂⁻¹ x else σ₁⁻¹ x)) = x
      rw [if_pos hx, if_pos h2]
      exact Equiv.apply_symm_apply σ₂ x
    · have h1 : ¬ (σ₁⁻¹ x).1 < k := fun hc => hx ((perm_inv_preserves_lt_iff7 σ₁ h₁ x).mp hc)
      change (if (if x.1 < k then σ₂⁻¹ x else σ₁⁻¹ x).1 < k
        then σ₂ (if x.1 < k then σ₂⁻¹ x else σ₁⁻¹ x)
        else σ₁ (if x.1 < k then σ₂⁻¹ x else σ₁⁻¹ x)) = x
      rw [if_neg hx, if_neg h1]
      exact Equiv.apply_symm_apply σ₁ x

/-- Canonical contraction involution swapping `s ↔ k + s` for `0 ≤ s < t` inside `Fin 7`. -/
def wbSwap7 (k t : ℕ) (hk : k ≤ 3) (ht : t ≤ k) : Equiv.Perm (Fin 7) where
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
      have ha : ¬ (⟨i.1 + k, by omega⟩ : Fin 7).1 < t := by dsimp; omega
      have hb : k ≤ (⟨i.1 + k, by omega⟩ : Fin 7).1 ∧ (⟨i.1 + k, by omega⟩ : Fin 7).1 < k + t := by dsimp; omega
      rw [dif_neg ha, dif_pos hb]; apply Fin.ext; dsimp; omega
    · rw [dif_neg h1]
      by_cases h2 : k ≤ i.1 ∧ i.1 < k + t
      · rw [dif_pos h2]
        have ha : (⟨i.1 - k, by omega⟩ : Fin 7).1 < t := by dsimp; omega
        rw [dif_pos ha]; apply Fin.ext; dsimp; omega
      · rw [dif_neg h2, dif_neg h1, dif_neg h2]
  right_inv i := by
    dsimp only
    by_cases h1 : i.1 < t
    · rw [dif_pos h1]
      have ha : ¬ (⟨i.1 + k, by omega⟩ : Fin 7).1 < t := by dsimp; omega
      have hb : k ≤ (⟨i.1 + k, by omega⟩ : Fin 7).1 ∧ (⟨i.1 + k, by omega⟩ : Fin 7).1 < k + t := by dsimp; omega
      rw [dif_neg ha, dif_pos hb]; apply Fin.ext; dsimp; omega
    · rw [dif_neg h1]
      by_cases h2 : k ≤ i.1 ∧ i.1 < k + t
      · rw [dif_pos h2]
        have ha : (⟨i.1 - k, by omega⟩ : Fin 7).1 < t := by dsimp; omega
        rw [dif_pos ha]; apply Fin.ext; dsimp; omega
      · rw [dif_neg h2, dif_neg h1, dif_neg h2]

lemma wbSwap7_inv (k t : ℕ) (hk : k ≤ 3) (ht : t ≤ k) :
    (wbSwap7 k t hk ht)⁻¹ = wbSwap7 k t hk ht := rfl

/-- Canonical degree-7 Walled-Brauer permutation table `wbTbl7 k t τ hτ a b`. -/
def wbTbl7 (k t : ℕ) (hk : k ≤ 3) (ht : t ≤ k) {rd : ℕ}
    (τ : Fin rd → Equiv.Perm (Fin 7))
    (hτ : ∀ a (i : Fin 7), i.1 < k → (τ a i).1 < k)
    (a b : Fin rd) : Equiv.Perm (Fin 7) :=
  wbDom7 k (τ b) (τ a) (hτ b) (hτ a) * wbSwap7 k t hk ht *
    (wbDom7 k (τ a) (τ b) (hτ a) (hτ b))⁻¹

lemma wbTbl7_inv (k t : ℕ) (hk : k ≤ 3) (ht : t ≤ k) {rd : ℕ}
    (τ : Fin rd → Equiv.Perm (Fin 7))
    (hτ : ∀ a (i : Fin 7), i.1 < k → (τ a i).1 < k)
    (a b : Fin rd) :
    (wbTbl7 k t hk ht τ hτ a b)⁻¹ = wbTbl7 k t hk ht τ hτ b a := by
  unfold wbTbl7
  simp [mul_assoc, wbSwap7_inv]

/-- **Unified Degree-7 Walled-Brauer Gram Realization Theorem:**
Simultaneously proves Gram-SOS nonnegativity for ALL 5 canonical degree-7 contraction blocks
`(k, t) ∈ {(2,1), (2,2), (3,1), (3,2), (3,3)}`. -/
theorem wb7_canonical_realizable (k t : ℕ) (hk : k ≤ 3) (ht : t ≤ k) {rd : ℕ}
    (τ : Fin rd → Equiv.Perm (Fin 7))
    (hτ : ∀ a (i : Fin 7), i.1 < k → (τ a i).1 < k)
    {B : Matrix (Fin 7) (Fin 7) ℂ} (hB : B.PosSemidef) (c : Fin rd → ℂ) :
    0 ≤ (∑ a : Fin rd, ∑ b : Fin rd, star (c a) * c b *
      permProd B (wbTbl7 k t hk ht τ hτ a b)).re := by
  obtain ⟨U, hU⟩ := posSemidef_exists_gram hB
  let sw := wbSwap7 k t hk ht
  let S_con : Finset (Fin 7) := Finset.univ.filter fun i : Fin 7 => i.1 < t
  let S_con2 : Finset (Fin 7) := Finset.univ.filter fun i : Fin 7 => k ≤ i.1 ∧ i.1 < k + t
  let S_free : Finset (Fin 7) := Finset.univ.filter fun i : Fin 7 => (t ≤ i.1 ∧ i.1 < k) ∨ k + t ≤ i.1
  let v : Fin rd → ({i : Fin 7 // i ∈ S_free} → Fin 7) → ℂ := fun a p =>
    (∏ i ∈ S_con, B (τ a i) (τ a (sw i))) *
    (∏ i : {i : Fin 7 // i ∈ S_free},
      if i.1.1 < k then star (U (p i) (τ a i.1)) else U (p i) (τ a i.1))
  refine gram_sos_term_nonneg v c _ fun a b => ?_
  have hfree_sum :
      ∑ p : {i : Fin 7 // i ∈ S_free} → Fin 7,
        (∏ i : {i : Fin 7 // i ∈ S_free},
          star (if i.1.1 < k then star (U (p i) (τ a i.1)) else U (p i) (τ a i.1)) *
          (if i.1.1 < k then star (U (p i) (τ b i.1)) else U (p i) (τ b i.1))) =
      ∏ i ∈ S_free, if i.1 < k then B (τ b i) (τ a i) else B (τ a i) (τ b i) := by
    rw [← Fintype.prod_sum (fun (i : {i : Fin 7 // i ∈ S_free}) (u : Fin 7) =>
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
      ∑ p : {i : Fin 7 // i ∈ S_free} → Fin 7, star (v a p) * v b p =
        (∏ i ∈ S_con, B (τ a (sw i)) (τ a i)) *
        (∏ i ∈ S_con, B (τ b i) (τ b (sw i))) *
        (∏ i ∈ S_free, if i.1 < k then B (τ b i) (τ a i) else B (τ a i) (τ b i)) := by
    calc
      ∑ p : {i : Fin 7 // i ∈ S_free} → Fin 7, star (v a p) * v b p
          = (star (∏ i ∈ S_con, B (τ a i) (τ a (sw i))) *
              (∏ i ∈ S_con, B (τ b i) (τ b (sw i)))) *
            ∑ p : {i : Fin 7 // i ∈ S_free} → Fin 7,
              (∏ i : {i : Fin 7 // i ∈ S_free},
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
  have hcon2 :
      ∏ i ∈ S_con, B (τ a (sw i)) (τ a i) =
        ∏ j ∈ S_con2, B (τ a j) (τ a (sw j)) := by
    refine Finset.prod_bij (fun i _ => sw i) ?_ ?_ ?_ ?_
    · intro i hi
      have hlt : i.1 < t := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [sw, wbSwap7, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
      omega
    · intro i₁ _ i₂ _ h; exact sw.injective h
    · intro j hj
      have hj' : k ≤ j.1 ∧ j.1 < k + t := (Finset.mem_filter.mp hj).2
      refine ⟨sw j, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hnot : ¬ j.1 < t := by omega
        change (sw j).1 < t
        simp only [sw, wbSwap7, Equiv.coe_fn_mk, dif_neg hnot, dif_pos hj', Fin.val_mk]
        omega
      · exact Equiv.apply_symm_apply sw j
    · intro i _
      have hinv : sw (sw i) = i := Equiv.apply_symm_apply sw i
      rw [hinv]
  rw [hcon2]
  let D_ab := wbDom7 k (τ a) (τ b) (hτ a) (hτ b)
  let D_ba := wbDom7 k (τ b) (τ a) (hτ b) (hτ a)
  change _ = permProd B (D_ba * sw * D_ab⁻¹)
  unfold permProd
  have hprod :
      ∏ x : Fin 7, B x ((D_ba * sw * D_ab⁻¹) x) =
        ∏ i : Fin 7, B (D_ab i) (D_ba (sw i)) := by
    refine (Fintype.prod_equiv D_ab _ _ fun i => ?_).symm
    simp
  rw [hprod]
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
        change (wbSwap7 k t hk ht i).1 < k
        simp only [wbSwap7, Equiv.coe_fn_mk, dif_neg hnott, dif_pos h1, Fin.val_mk]
        omega
      simp only [D_ab, D_ba, wbDom7, Equiv.coe_fn_mk, hnotk, hswk, ↓reduceIte]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have h1 : i.1 < t := (Finset.mem_filter.mp hi).2
      have hk_i : i.1 < k := by omega
      have hsw_notk : ¬ (sw i).1 < k := by
        change ¬ (wbSwap7 k t hk ht i).1 < k
        simp only [wbSwap7, Equiv.coe_fn_mk, dif_pos h1, Fin.val_mk]
        omega
      simp only [D_ab, D_ba, wbDom7, Equiv.coe_fn_mk, hk_i, hsw_notk, ↓reduceIte]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have h1 : (t ≤ i.1 ∧ i.1 < k) ∨ k + t ≤ i.1 := (Finset.mem_filter.mp hi).2
    have hsw_fix : sw i = i := by
      change wbSwap7 k t hk ht i = i
      simp only [wbSwap7, Equiv.coe_fn_mk]
      have hnt : ¬ i.1 < t := by omega
      have hnk : ¬ (k ≤ i.1 ∧ i.1 < k + t) := by omega
      simp [hnt, hnk]
    rw [hsw_fix]
    simp only [D_ab, D_ba, wbDom7, Equiv.coe_fn_mk]
    split_ifs <;> rfl

/-- Pure unboxed `P7` computation of `π * wbTbl7 k t τ hτ a b * π⁻¹`. -/
def wbPairP7 (k t : Nat) (pa ipa pb ipb : P7) : P7 :=
  let step (x : Nat) : Nat :=
    let r := if ipa.get x < k then ipb.get x else ipa.get x
    let r' := if r < t then r + k else if k ≤ r && r < k + t then r - k else r
    if r' < k then pa.get r' else pb.get r'
  ⟨step 0, step 1, step 2, step 3, step 4, step 5, step 6⟩

lemma wbPairP7_eq (k t : ℕ) (hk : k ≤ 3) (ht : t ≤ k) {rd : ℕ}
    (τ : Fin rd → Equiv.Perm (Fin 7))
    (hτ : ∀ a (i : Fin 7), i.1 < k → (τ a i).1 < k)
    (π : Equiv.Perm (Fin 7)) (a b : Fin rd) :
    wbPairP7 k t
      (P7.ofPerm (π * τ a)) (P7.ofPerm (π * τ a)).inv
      (P7.ofPerm (π * τ b)) (P7.ofPerm (π * τ b)).inv =
    P7.ofPerm (π * wbTbl7 k t hk ht τ hτ a b * π⁻¹) := by
  rw [← p7_ofPerm_inv (π * τ a), ← p7_ofPerm_inv (π * τ b)]
  apply P7.ext_fin7
  intro x
  rw [P7.get_ofPerm]
  have hstep :
      (wbPairP7 k t (P7.ofPerm (π * τ a)) (P7.ofPerm (π * τ a)⁻¹)
        (P7.ofPerm (π * τ b)) (P7.ofPerm (π * τ b)⁻¹)).get x.1 =
      let r := if (P7.ofPerm (π * τ a)⁻¹).get x.1 < k
        then (P7.ofPerm (π * τ b)⁻¹).get x.1
        else (P7.ofPerm (π * τ a)⁻¹).get x.1
      let r' := if r < t then r + k else if k ≤ r && r < k + t then r - k else r
      if r' < k then (P7.ofPerm (π * τ a)).get r' else (P7.ofPerm (π * τ b)).get r' := by
    fin_cases x <;> rfl
  rw [hstep, P7.get_ofPerm, P7.get_ofPerm]
  have hinv_a : ((π * τ a)⁻¹ x).1 = ((τ a)⁻¹ (π⁻¹ x)).1 := by
    rw [_root_.mul_inv_rev, Equiv.Perm.mul_apply]
  have hinv_b : ((π * τ b)⁻¹ x).1 = ((τ b)⁻¹ (π⁻¹ x)).1 := by
    rw [_root_.mul_inv_rev, Equiv.Perm.mul_apply]
  have hiff : ((π * τ a)⁻¹ x).1 < k ↔ (π⁻¹ x).1 < k := by
    rw [hinv_a]; exact perm_inv_preserves_lt_iff7 (τ a) (hτ a) (π⁻¹ x)
  let rFin : Fin 7 := (wbDom7 k (τ a) (τ b) (hτ a) (hτ b))⁻¹ (π⁻¹ x)
  have hr_eq : (if ((π * τ a)⁻¹ x).1 < k then ((π * τ b)⁻¹ x).1 else ((π * τ a)⁻¹ x).1) = rFin.1 := by
    change _ = (if (π⁻¹ x).1 < k then (τ b)⁻¹ (π⁻¹ x) else (τ a)⁻¹ (π⁻¹ x)).1
    by_cases hxk : (π⁻¹ x).1 < k
    · have hxa : ((π * τ a)⁻¹ x).1 < k := hiff.mpr hxk
      rw [if_pos hxa, if_pos hxk, hinv_b]
    · have hxa : ¬ ((π * τ a)⁻¹ x).1 < k := fun hc => hxk (hiff.mp hc)
      rw [if_neg hxa, if_neg hxk, hinv_a]
  dsimp only
  rw [hr_eq]
  let r'Fin : Fin 7 := wbSwap7 k t hk ht rFin
  have hr'_eq :
      (if rFin.1 < t then rFin.1 + k
       else if k ≤ rFin.1 && rFin.1 < k + t then rFin.1 - k else rFin.1) = r'Fin.1 := by
    change _ = (wbSwap7 k t hk ht rFin).1
    dsimp only [wbSwap7, Equiv.coe_fn_mk]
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
  rw [hr'_eq, P7.get_ofPerm, P7.get_ofPerm]
  have hrhs_eq :
      (π * wbTbl7 k t hk ht τ hτ a b * π⁻¹) x =
        π (wbDom7 k (τ b) (τ a) (hτ b) (hτ a) r'Fin) := by
    simp only [wbTbl7, Equiv.Perm.mul_apply, r'Fin, rFin]
  rw [hrhs_eq]
  change (if r'Fin.1 < k then (π (τ a r'Fin)).1 else (π (τ b r'Fin)).1) =
    (π (if r'Fin.1 < k then τ a r'Fin else τ b r'Fin)).1
  split_ifs <;> rfl

/-- The 5 canonical degree-7 Walled-Brauer contraction blocks used across all 29 masters. -/
inductive WB7Canon where
  | B52_1
  | B52_2
  | B43_1
  | B43_2
  | B43_3
  deriving DecidableEq, Repr

namespace WB7Canon

def k : WB7Canon → ℕ
  | .B52_1 | .B52_2 => 2
  | .B43_1 | .B43_2 | .B43_3 => 3

def t : WB7Canon → ℕ
  | .B52_1 | .B43_1 => 1
  | .B52_2 | .B43_2 => 2
  | .B43_3 => 3

def rd : WB7Canon → ℕ
  | .B52_1 => 240
  | .B52_2 => 120
  | .B43_1 => 144
  | .B43_2 => 72
  | .B43_3 => 24

lemma hk (blk : WB7Canon) : blk.k ≤ 3 := by cases blk <;> decide
lemma ht (blk : WB7Canon) : blk.t ≤ blk.k := by cases blk <;> decide

/-- Closed-form lexicographic `Fin 5040` basis index matching `build_deg7_block_table([0..k-1], t)`. -/
def tauIdx : (blk : WB7Canon) → Fin blk.rd → Fin 5040
  | .B52_1, a => ⟨720 * (a.1 / 120) + a.1 % 120, by have := a.2; dsimp only [rd] at this; omega⟩
  | .B52_2, a => ⟨a.1, by have := a.2; dsimp only [rd] at this; omega⟩
  | .B43_1, a => ⟨720 * (a.1 / 48) + 120 * (a.1 % 2) + (a.1 % 48) / 2, by
      have := a.2; dsimp only [rd] at this; omega⟩
  | .B43_2, a => ⟨(if a.1 < 24 then 0 else if a.1 < 48 then 120 else 840) + a.1 % 24, by
      have := a.2; dsimp only [rd] at this; split_ifs <;> omega⟩
  | .B43_3, a => ⟨a.1, by have := a.2; dsimp only [rd] at this; omega⟩

def tau (blk : WB7Canon) (a : Fin blk.rd) : Equiv.Perm (Fin 7) :=
  perm7OfFin (blk.tauIdx a)

lemma tau_pres (blk : WB7Canon) :
    ∀ (a : Fin blk.rd) (i : Fin 7), i.1 < blk.k → (blk.tau a i).1 < blk.k := by
  cases blk
  · dsimp only [rd, k]
    have h : ∀ q : Fin 10, ∀ r : Fin 24, ∀ i : Fin 7,
        i.1 < 2 → (WB7Canon.tau .B52_1 ⟨24 * q.1 + r.1, by dsimp only [rd]; omega⟩ i).1 < 2 := by
      decide +kernel
    intro a i hi
    have ha : (⟨24 * (a.1 / 24) + a.1 % 24, by omega⟩ : Fin 240) = a := by
      apply Fin.ext; dsimp; omega
    rw [← ha]; exact h ⟨a.1 / 24, by omega⟩ ⟨a.1 % 24, by omega⟩ i hi
  · decide +kernel
  · dsimp only [rd, k]
    have h : ∀ q : Fin 6, ∀ r : Fin 24, ∀ i : Fin 7,
        i.1 < 3 → (WB7Canon.tau .B43_1 ⟨24 * q.1 + r.1, by dsimp only [rd]; omega⟩ i).1 < 3 := by
      decide +kernel
    intro a i hi
    have ha : (⟨24 * (a.1 / 24) + a.1 % 24, by omega⟩ : Fin 144) = a := by
      apply Fin.ext; dsimp; omega
    rw [← ha]; exact h ⟨a.1 / 24, by omega⟩ ⟨a.1 % 24, by omega⟩ i hi
  · decide +kernel
  · decide +kernel

def tbl (blk : WB7Canon) (a b : Fin blk.rd) : Equiv.Perm (Fin 7) :=
  wbTbl7 blk.k blk.t blk.hk blk.ht blk.tau blk.tau_pres a b

lemma tbl_inv (blk : WB7Canon) (a b : Fin blk.rd) :
    (blk.tbl a b)⁻¹ = blk.tbl b a :=
  wbTbl7_inv blk.k blk.t blk.hk blk.ht blk.tau blk.tau_pres a b

lemma sos_nonneg (blk : WB7Canon) {B : Matrix (Fin 7) (Fin 7) ℂ} (hB : B.PosSemidef)
    (c : Fin blk.rd → ℂ) :
    0 ≤ (∑ a : Fin blk.rd, ∑ b : Fin blk.rd, star (c a) * c b * permProd B (blk.tbl a b)).re :=
  wb7_canonical_realizable blk.k blk.t blk.hk blk.ht blk.tau blk.tau_pres hB c

end WB7Canon

/-! ## 5. `OrbitData7` Structure & O(1) Verification Bridges -/

/-- `H`-conjugacy orbit decomposition data on `S_7` for the Dual Orbit-Sum Bridge. -/
structure OrbitData7 (H : Subgroup (Equiv.Perm (Fin 7))) (norb d : ℕ) where
  hnorb : norb ≤ 2 ^ d
  orb : Nat → Nat
  orb_lt : ∀ k : Fin 5040, orb k.1 < norb
  rep : Fin norb → Fin 5040
  toRep : Fin 5040 → Fin 5040
  invOrb : Nat → Nat
  invOrb_lt : ∀ c : Fin norb, invOrb c.1 < norb
  toRep_mem : ∀ k : Fin 5040, perm7OfFin (toRep k) ∈ H
  toRep_conj : ∀ k : Fin 5040,
    (perm7OfFin (toRep k))⁻¹ * perm7OfFin k * perm7OfFin (toRep k) =
      perm7OfFin (rep ⟨orb k.1, orb_lt k⟩)
  orb_conj_inv : ∀ g : H, ∀ k : Fin 5040,
    orb (finOfPerm7 (g.1 * perm7OfFin k * g.1⁻¹)).1 = orb k.1
  invOrb_spec : ∀ k : Fin 5040,
    orb (finOfPerm7 (perm7OfFin k)⁻¹).1 = invOrb (orb k.1)
  orbSize : Fin norb → ℕ
  orbSize_spec : ∀ c : Fin norb,
    (Finset.univ.filter fun k : Fin 5040 => orb k.1 = c.1).card = orbSize c

/-- Fast helper proving `toRep_conj` from pure unboxed `P7` arithmetic. -/
lemma toRep_conj_of_p7 {norb : ℕ} (orb : Nat → Nat) (orb_lt : ∀ k : Fin 5040, orb k.1 < norb)
    (rep : Fin norb → Fin 5040) (toRep : Fin 5040 → Fin 5040)
    (h : ∀ k : Fin 5040,
      (((p7OfNat (toRep k).1).inv.comp (p7OfNat k.1)).comp (p7OfNat (toRep k).1)).lehmer =
        (rep ⟨orb k.1, orb_lt k⟩).1) :
    ∀ k : Fin 5040,
      (perm7OfFin (toRep k))⁻¹ * perm7OfFin k * perm7OfFin (toRep k) =
        perm7OfFin (rep ⟨orb k.1, orb_lt k⟩) := by
  intro k
  apply perm7Equiv.symm.injective
  apply Fin.ext
  change (finOfPerm7 ((perm7OfFin (toRep k))⁻¹ * perm7OfFin k * perm7OfFin (toRep k))).1 =
    (finOfPerm7 (perm7OfFin (rep ⟨orb k.1, orb_lt k⟩))).1
  rw [finOfPerm7_perm7OfFin, ← p7_lehmer_ofPerm, P7.ofPerm_mul, P7.ofPerm_mul,
    p7_ofPerm_inv, p7_ofPerm_perm7OfFin, p7_ofPerm_perm7OfFin]
  exact h k

/-- Fast helper proving `invOrb_spec` from pure unboxed `P7` arithmetic. -/
lemma invOrb_spec_of_p7 (orb invOrb : Nat → Nat)
    (h : ∀ k : Fin 5040, orb (p7OfNat k.1).inv.lehmer = invOrb (orb k.1)) :
    ∀ k : Fin 5040, orb (finOfPerm7 (perm7OfFin k)⁻¹).1 = invOrb (orb k.1) := by
  intro k
  rw [← p7_lehmer_ofPerm, p7_ofPerm_inv, p7_ofPerm_perm7OfFin]
  exact h k

/-- Depth-70 `70 × 72` orbit-size counter avoiding `List.finRange 5040` recursion depth. -/
def countOrb5040 (orb : Nat → Nat) (c : Nat) : Nat :=
  ((List.finRange 70).map fun q =>
    (List.finRange 72).countP fun r => orb (72 * q.1 + r.1) == c).sum

/-- Fast depth-70 helper proving `orbSize_spec` via `countOrb5040` (`70 × 72` split). -/
lemma orbSize_spec_of_countP7 {norb : ℕ} (orb : Nat → Nat) (orbSize : Fin norb → ℕ)
    (h : ∀ c : Fin norb, countOrb5040 orb c.1 = orbSize c) :
    ∀ c : Fin norb, (Finset.univ.filter fun k : Fin 5040 => orb k.1 = c.1).card = orbSize c := by
  intro c
  rw [← h c]
  let e : Fin 70 × Fin 72 ≃ Fin 5040 :=
    { toFun := fun p => ⟨72 * p.1.1 + p.2.1, by omega⟩
      invFun := fun k => (⟨k.1 / 72, by omega⟩, ⟨k.1 % 72, by omega⟩)
      left_inv := fun ⟨q, r⟩ => by apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
      right_inv := fun k => by apply Fin.ext; dsimp; omega }
  have hcard :
      (Finset.univ.filter fun k : Fin 5040 => orb k.1 = c.1).card =
      ∑ q : Fin 70, ∑ r : Fin 72, if orb (72 * q.1 + r.1) = c.1 then 1 else 0 := by
    rw [Finset.card_filter, ← Fintype.sum_equiv e (fun p => if orb (72 * p.1.1 + p.2.1) = c.1 then 1 else 0)
      (fun k => if orb k.1 = c.1 then 1 else 0) (fun _ => rfl), Fintype.sum_prod_type]
  rw [hcard]
  have hsum_fin : ∀ (n : ℕ) (f : Fin n → ℕ), ∑ i : Fin n, f i = ((List.finRange n).map f).sum := fun n f => by
    have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
    rw [← List.sum_toFinset _ hnodup]
    have htf : (List.finRange n).toFinset = Finset.univ := by ext i; simp
    rw [htf]
  rw [hsum_fin 70]
  unfold countOrb5040
  apply congrArg List.sum
  refine List.map_congr_left fun q _ => ?_
  rw [hsum_fin 72, List.countP_eq_length_filter]
  clear h hcard hsum_fin e
  generalize List.finRange 72 = L
  induction L with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hr : orb (72 * q.1 + r.1) = c.1
    · have hb : (orb (72 * q.1 + r.1) == c.1) = true := beq_iff_eq.mpr hr
      rw [if_pos hr, if_pos hb, List.length_cons, ih, add_comm]
    · have hb : ¬((orb (72 * q.1 + r.1) == c.1) = true) := by
        simpa [beq_iff_eq] using hr
      rw [if_neg hr, if_neg hb, zero_add, ih]

/-- Generator-only proof of `orb_conj_inv` for any 2-generator subgroup `H = closure {g1, g2} ≤ S_7`. -/
lemma orb_conj_inv_of_closure2_7 (g1 g2 : Fin 5040) (orb : Nat → Nat)
    (h1 : ∀ k : Fin 5040,
      orb (((p7OfNat g1.1).comp (p7OfNat k.1)).comp (p7OfNat g1.1).inv).lehmer = orb k.1)
    (h2 : ∀ k : Fin 5040,
      orb (((p7OfNat g2.1).comp (p7OfNat k.1)).comp (p7OfNat g2.1).inv).lehmer = orb k.1) :
    ∀ g : Subgroup.closure ({perm7OfFin g1, perm7OfFin g2} : Set (Equiv.Perm (Fin 7))),
    ∀ k : Fin 5040, orb (finOfPerm7 (g.1 * perm7OfFin k * g.1⁻¹)).1 = orb k.1 := by
  have hgen : ∀ x ∈ ({perm7OfFin g1, perm7OfFin g2} : Set (Equiv.Perm (Fin 7))),
      ∀ k : Fin 5040, orb (finOfPerm7 (x * perm7OfFin k * x⁻¹)).1 = orb k.1 := by
    intro x hx k
    rcases hx with rfl | rfl
    · have hle : (finOfPerm7 (perm7OfFin g1 * perm7OfFin k * (perm7OfFin g1)⁻¹)).1 =
          (((p7OfNat g1.1).comp (p7OfNat k.1)).comp (p7OfNat g1.1).inv).lehmer := by
        rw [← p7_lehmer_ofPerm, P7.ofPerm_mul, P7.ofPerm_mul, p7_ofPerm_inv,
          p7_ofPerm_perm7OfFin, p7_ofPerm_perm7OfFin]
      rw [hle]; exact h1 k
    · have hle : (finOfPerm7 (perm7OfFin g2 * perm7OfFin k * (perm7OfFin g2)⁻¹)).1 =
          (((p7OfNat g2.1).comp (p7OfNat k.1)).comp (p7OfNat g2.1).inv).lehmer := by
        rw [← p7_lehmer_ofPerm, P7.ofPerm_mul, P7.ofPerm_mul, p7_ofPerm_inv,
          p7_ofPerm_perm7OfFin, p7_ofPerm_perm7OfFin]
      rw [hle]; exact h2 k
  intro g
  refine Subgroup.closure_induction (p := fun x _ =>
      ∀ k : Fin 5040, orb (finOfPerm7 (x * perm7OfFin k * x⁻¹)).1 = orb k.1)
    hgen ?_ ?_ ?_ g.2
  · intro k; simp [finOfPerm7_perm7OfFin]
  · intro x y _ _ ihx ihy k
    have hassoc : x * y * perm7OfFin k * (x * y)⁻¹ =
        x * perm7OfFin (finOfPerm7 (y * perm7OfFin k * y⁻¹)) * x⁻¹ := by
      rw [perm7OfFin_finOfPerm7]; group
    rw [hassoc, ihx, ihy]
  · intro x _ ihx k
    let k' := finOfPerm7 (x⁻¹ * perm7OfFin k * x)
    have hback : x * perm7OfFin k' * x⁻¹ = perm7OfFin k := by
      dsimp [k']; rw [perm7OfFin_finOfPerm7]; group
    have h := ihx k'
    rw [hback, finOfPerm7_perm7OfFin] at h
    simpa [k'] using h.symm

/-- Generator-only proof of `orb_conj_inv` for any 3-generator subgroup `H = closure {g1, g2, g3} ≤ S_7`. -/
lemma orb_conj_inv_of_closure3_7 (g1 g2 g3 : Fin 5040) (orb : Nat → Nat)
    (h1 : ∀ k : Fin 5040,
      orb (((p7OfNat g1.1).comp (p7OfNat k.1)).comp (p7OfNat g1.1).inv).lehmer = orb k.1)
    (h2 : ∀ k : Fin 5040,
      orb (((p7OfNat g2.1).comp (p7OfNat k.1)).comp (p7OfNat g2.1).inv).lehmer = orb k.1)
    (h3 : ∀ k : Fin 5040,
      orb (((p7OfNat g3.1).comp (p7OfNat k.1)).comp (p7OfNat g3.1).inv).lehmer = orb k.1) :
    ∀ g : Subgroup.closure ({perm7OfFin g1, perm7OfFin g2, perm7OfFin g3} : Set (Equiv.Perm (Fin 7))),
    ∀ k : Fin 5040, orb (finOfPerm7 (g.1 * perm7OfFin k * g.1⁻¹)).1 = orb k.1 := by
  have hgen : ∀ x ∈ ({perm7OfFin g1, perm7OfFin g2, perm7OfFin g3} : Set (Equiv.Perm (Fin 7))),
      ∀ k : Fin 5040, orb (finOfPerm7 (x * perm7OfFin k * x⁻¹)).1 = orb k.1 := by
    intro x hx k
    rcases hx with rfl | rfl | rfl
    · have hle : (finOfPerm7 (perm7OfFin g1 * perm7OfFin k * (perm7OfFin g1)⁻¹)).1 =
          (((p7OfNat g1.1).comp (p7OfNat k.1)).comp (p7OfNat g1.1).inv).lehmer := by
        rw [← p7_lehmer_ofPerm, P7.ofPerm_mul, P7.ofPerm_mul, p7_ofPerm_inv,
          p7_ofPerm_perm7OfFin, p7_ofPerm_perm7OfFin]
      rw [hle]; exact h1 k
    · have hle : (finOfPerm7 (perm7OfFin g2 * perm7OfFin k * (perm7OfFin g2)⁻¹)).1 =
          (((p7OfNat g2.1).comp (p7OfNat k.1)).comp (p7OfNat g2.1).inv).lehmer := by
        rw [← p7_lehmer_ofPerm, P7.ofPerm_mul, P7.ofPerm_mul, p7_ofPerm_inv,
          p7_ofPerm_perm7OfFin, p7_ofPerm_perm7OfFin]
      rw [hle]; exact h2 k
    · have hle : (finOfPerm7 (perm7OfFin g3 * perm7OfFin k * (perm7OfFin g3)⁻¹)).1 =
          (((p7OfNat g3.1).comp (p7OfNat k.1)).comp (p7OfNat g3.1).inv).lehmer := by
        rw [← p7_lehmer_ofPerm, P7.ofPerm_mul, P7.ofPerm_mul, p7_ofPerm_inv,
          p7_ofPerm_perm7OfFin, p7_ofPerm_perm7OfFin]
      rw [hle]; exact h3 k
  intro g
  refine Subgroup.closure_induction (p := fun x _ =>
      ∀ k : Fin 5040, orb (finOfPerm7 (x * perm7OfFin k * x⁻¹)).1 = orb k.1)
    hgen ?_ ?_ ?_ g.2
  · intro k; simp [finOfPerm7_perm7OfFin]
  · intro x y _ _ ihx ihy k
    have hassoc : x * y * perm7OfFin k * (x * y)⁻¹ =
        x * perm7OfFin (finOfPerm7 (y * perm7OfFin k * y⁻¹)) * x⁻¹ := by
      rw [perm7OfFin_finOfPerm7]; group
    rw [hassoc, ihx, ihy]
  · intro x _ ihx k
    let k' := finOfPerm7 (x⁻¹ * perm7OfFin k * x)
    have hback : x * perm7OfFin k' * x⁻¹ = perm7OfFin k := by
      dsimp [k']; rw [perm7OfFin_finOfPerm7]; group
    have h := ihx k'
    rw [hback, finOfPerm7_perm7OfFin] at h
    simpa [k'] using h.symm

/-- Compatibility alias for 2-generator closure conjugacy invariance. -/
abbrev orb_conj_inv_of_closure2 := @orb_conj_inv_of_closure2_7

end LiebOrder7
