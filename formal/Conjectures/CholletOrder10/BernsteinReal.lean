import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Interval Bernstein Certification and Double-Border Sylvester Minors

This module bridges fast, zero-floating-point, kernel-reducible integer polynomial arithmetic
(`IPoly := List ℤ` and `ScaledIPoly`) directly to strict positivity of Mathlib `Polynomial ℝ`
objects over real closed intervals `Set.Icc (a : ℝ) b`.

Every positivity theorem in this file is proved over `ℝ` without `sorry`, `axiom`, or
`native_decide`:
- `IPoly.fromBernstein` reconstructs a polynomial on `[0, 1]` from strictly positive integer
  Bernstein coefficients using `O(d²)` pure integer subtractions (zero multiplications, zero
  binomials), and `IPoly.eval_fromBernstein_pos` proves strict positivity for every `u ∈ [0, 1]`
  by structural induction.
- `IPoly.hornerAffine` performs exact cleared-denominator affine reparameterization from
  `[α/D, β/D]` to `[0, 1]`, and `IPoly.pos_of_checkPosOnIcc` proves strict positivity of
  `Polynomial.eval r p.toPoly` on `Set.Icc (loN / loD : ℝ) (hiN / hiD)` across arbitrary
  contiguous subdivisions.
- `RealSchedule`, `lowerMinor`, `upperMinor`, and `ScaledIPoly.recurrence_eq` connect these
  integer witnesses directly to the actual real Sylvester minors of the two-parameter
  double-border operators on `Sym^k(ℂ²)`.
-/

namespace CholletOrder10

open Polynomial

/-! ### Fast integer positivity predicates -/

/-- Fast $O(1)$ constructor check for strictly positive integers. -/
def intPos : ℤ → Bool
  | Int.ofNat (Nat.succ _) => true
  | _ => false

theorem intPos_iff (x : ℤ) : intPos x = true ↔ (0 : ℤ) < x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => simp [intPos]
    | succ k => simp [intPos]
  | negSucc k =>
    simp [intPos]

theorem intPos_real {x : ℤ} (h : intPos x = true) : (0 : ℝ) < (x : ℝ) :=
  Int.cast_pos.mpr ((intPos_iff x).mp h)

theorem intPos_ne_zero_real {x : ℤ} (h : intPos x = true) : (x : ℝ) ≠ 0 :=
  ne_of_gt (intPos_real h)

/-- Fast strict inequality `a < b` on `ℤ`. -/
def intLt (a b : ℤ) : Bool := intPos (b - a)

theorem intLt_iff (a b : ℤ) : intLt a b = true ↔ a < b := by
  rw [intLt, intPos_iff]
  omega

/-- Checks that every element of a list of integers is strictly positive. -/
def allIntPos : List ℤ → Bool
  | [] => true
  | b :: bs => intPos b && allIntPos bs

theorem allIntPos_iff : ∀ (bs : List ℤ), allIntPos bs = true ↔ ∀ b ∈ bs, (0 : ℤ) < b
  | [] => by simp [allIntPos]
  | b :: bs => by
    simp only [allIntPos, Bool.and_eq_true, intPos_iff, allIntPos_iff bs, List.mem_cons,
      forall_eq_or_imp]

/-! ### Little-endian integer polynomials and homomorphism to `Polynomial ℝ` -/

/-- Little-endian integer polynomial `[c₀, c₁, …, c_d]` representing `∑ cᵢ Xⁱ`. -/
abbrev IPoly := List ℤ

/-- Interpretation of an integer coefficient list as a real polynomial. -/
noncomputable def IPoly.toPoly : IPoly → Polynomial ℝ
  | [] => 0
  | c :: cs => Polynomial.C (c : ℝ) + Polynomial.X * IPoly.toPoly cs

@[simp] theorem IPoly.toPoly_nil : IPoly.toPoly [] = 0 := rfl

@[simp] theorem IPoly.toPoly_cons (c : ℤ) (cs : IPoly) :
    IPoly.toPoly (c :: cs) = Polynomial.C (c : ℝ) + Polynomial.X * IPoly.toPoly cs := rfl

theorem IPoly.eval_cons (c : ℤ) (cs : IPoly) (x : ℝ) :
    (IPoly.toPoly (c :: cs)).eval x = (c : ℝ) + x * (IPoly.toPoly cs).eval x := by
  simp [IPoly.toPoly_cons]

def IPoly.allZero : IPoly → Bool
  | [] => true
  | c :: cs => (c == 0) && IPoly.allZero cs

theorem IPoly.toPoly_eq_zero_of_allZero :
    ∀ (p : IPoly), IPoly.allZero p = true → IPoly.toPoly p = 0
  | [], _ => rfl
  | c :: cs, h => by
    simp only [IPoly.allZero, Bool.and_eq_true, beq_iff_eq] at h
    rw [IPoly.toPoly_cons, h.1, IPoly.toPoly_eq_zero_of_allZero cs h.2]
    simp

/-- Polynomial equality up to trailing zeros. -/
def IPoly.eqBool : IPoly → IPoly → Bool
  | [], q => IPoly.allZero q
  | p, [] => IPoly.allZero p
  | a :: as, b :: bs => (a == b) && IPoly.eqBool as bs

theorem IPoly.toPoly_eq_of_eqBool :
    ∀ (p q : IPoly), IPoly.eqBool p q = true → IPoly.toPoly p = IPoly.toPoly q
  | [], q, h => by
    rw [IPoly.toPoly_nil, IPoly.toPoly_eq_zero_of_allZero q h]
  | a :: as, [], h => by
    rw [IPoly.toPoly_nil, IPoly.toPoly_eq_zero_of_allZero (a :: as) h]
  | a :: as, b :: bs, h => by
    simp only [IPoly.eqBool, Bool.and_eq_true, beq_iff_eq] at h
    rw [IPoly.toPoly_cons, IPoly.toPoly_cons, h.1, IPoly.toPoly_eq_of_eqBool as bs h.2]

def IPoly.add : IPoly → IPoly → IPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: IPoly.add as bs

theorem IPoly.toPoly_add :
    ∀ (p q : IPoly), IPoly.toPoly (IPoly.add p q) = IPoly.toPoly p + IPoly.toPoly q
  | [], q => by simp [IPoly.add]
  | a :: as, [] => by simp [IPoly.add]
  | a :: as, b :: bs => by
    simp only [IPoly.add, IPoly.toPoly_cons, Int.cast_add, map_add, IPoly.toPoly_add as bs]
    ring

def IPoly.neg : IPoly → IPoly
  | [] => []
  | a :: as => (-a) :: IPoly.neg as

theorem IPoly.toPoly_neg : ∀ (p : IPoly), IPoly.toPoly (IPoly.neg p) = -IPoly.toPoly p
  | [] => by simp [IPoly.neg]
  | a :: as => by
    simp only [IPoly.neg, IPoly.toPoly_cons, Int.cast_neg, map_neg, IPoly.toPoly_neg as]
    ring

def IPoly.sub : IPoly → IPoly → IPoly
  | [], q => IPoly.neg q
  | p, [] => p
  | a :: as, b :: bs => (a - b) :: IPoly.sub as bs

theorem IPoly.toPoly_sub :
    ∀ (p q : IPoly), IPoly.toPoly (IPoly.sub p q) = IPoly.toPoly p - IPoly.toPoly q
  | [], q => by simp [IPoly.sub, IPoly.toPoly_neg]
  | a :: as, [] => by simp [IPoly.sub]
  | a :: as, b :: bs => by
    simp only [IPoly.sub, IPoly.toPoly_cons, Int.cast_sub, map_sub, IPoly.toPoly_sub as bs]
    ring

def IPoly.scale (k : ℤ) : IPoly → IPoly
  | [] => []
  | a :: as => (k * a) :: IPoly.scale k as

theorem IPoly.toPoly_scale (k : ℤ) :
    ∀ (p : IPoly), IPoly.toPoly (IPoly.scale k p) = Polynomial.C (k : ℝ) * IPoly.toPoly p
  | [] => by simp [IPoly.scale]
  | a :: as => by
    simp only [IPoly.scale, IPoly.toPoly_cons, Int.cast_mul, map_mul, IPoly.toPoly_scale k as]
    ring

def IPoly.mul : IPoly → IPoly → IPoly
  | [], _ => []
  | a :: as, q =>
    if a == 0 then 0 :: IPoly.mul as q
    else IPoly.add (IPoly.scale a q) (0 :: IPoly.mul as q)

theorem IPoly.toPoly_mul :
    ∀ (p q : IPoly), IPoly.toPoly (IPoly.mul p q) = IPoly.toPoly p * IPoly.toPoly q
  | [], q => by simp [IPoly.mul]
  | a :: as, q => by
    simp only [IPoly.mul]
    split
    · rename_i ha
      have ha0 : a = 0 := beq_iff_eq.mp ha
      simp only [ha0, IPoly.toPoly_cons, Int.cast_zero, map_zero, zero_add, IPoly.toPoly_mul as q]
      ring
    · simp only [IPoly.toPoly_add, IPoly.toPoly_scale, IPoly.toPoly_cons, Int.cast_zero,
        map_zero, zero_add, IPoly.toPoly_mul as q]
      ring

def IPoly.addConst (k : ℤ) : IPoly → IPoly
  | [] => [k]
  | c :: cs => (c + k) :: cs

theorem IPoly.toPoly_addConst (k : ℤ) :
    ∀ (p : IPoly), IPoly.toPoly (IPoly.addConst k p) = IPoly.toPoly p + Polynomial.C (k : ℝ)
  | [] => by simp [IPoly.addConst]
  | c :: cs => by
    simp only [IPoly.addConst, IPoly.toPoly_cons, Int.cast_add, map_add]
    ring

/-! ### Linear multiplication and affine Horner substitution -/

def IPoly.mulLinAux (a b prev : ℤ) : IPoly → IPoly
  | [] => [b * prev]
  | c :: cs => (a * c + b * prev) :: IPoly.mulLinAux a b c cs

theorem IPoly.toPoly_mulLinAux (a b : ℤ) :
    ∀ (prev : ℤ) (cs : IPoly),
      IPoly.toPoly (IPoly.mulLinAux a b prev cs) =
        (Polynomial.C (a : ℝ) + Polynomial.C (b : ℝ) * Polynomial.X) * IPoly.toPoly cs +
          Polynomial.C ((b * prev : ℤ) : ℝ)
  | prev, [] => by simp [IPoly.mulLinAux]
  | prev, c :: cs => by
    simp only [IPoly.mulLinAux, IPoly.toPoly_cons, IPoly.toPoly_mulLinAux a b c cs,
      Int.cast_add, Int.cast_mul, map_add, map_mul]
    ring

def IPoly.mulLin (a b : ℤ) : IPoly → IPoly
  | [] => []
  | c :: cs => (a * c) :: IPoly.mulLinAux a b c cs

theorem IPoly.toPoly_mulLin (a b : ℤ) :
    ∀ (p : IPoly),
      IPoly.toPoly (IPoly.mulLin a b p) =
        (Polynomial.C (a : ℝ) + Polynomial.C (b : ℝ) * Polynomial.X) * IPoly.toPoly p
  | [] => by simp [IPoly.mulLin]
  | c :: cs => by
    simp only [IPoly.mulLin, IPoly.toPoly_cons, IPoly.toPoly_mulLinAux a b c cs,
      Int.cast_mul, map_mul]
    ring

/-- Cleared-denominator affine reparameterization computing
`D^(deg p) * p((α + h * X) / D)` in a single `O(d²)` Horner pass. -/
def IPoly.hornerAffineAux (α h D : ℤ) : IPoly → IPoly × ℤ
  | [] => ([], 1)
  | [c] => ([c], D)
  | c :: cs =>
    let res := IPoly.hornerAffineAux α h D cs
    (IPoly.addConst (c * res.2) (IPoly.mulLin α h res.1), D * res.2)

def IPoly.hornerAffine (α h D : ℤ) (p : IPoly) : IPoly :=
  (IPoly.hornerAffineAux α h D p).1

theorem IPoly.hornerAffineAux_snd (α h D : ℤ) :
    ∀ (p : IPoly), (IPoly.hornerAffineAux α h D p).2 = D ^ p.length
  | [] => by simp [IPoly.hornerAffineAux]
  | [_] => by simp [IPoly.hornerAffineAux]
  | _ :: c' :: cs => by
    have ih := IPoly.hornerAffineAux_snd α h D (c' :: cs)
    simp only [IPoly.hornerAffineAux, ih, List.length_cons]
    ring

theorem IPoly.eval_hornerAffineAux (α h D : ℤ) (hD : (D : ℝ) ≠ 0) (u : ℝ) :
    ∀ (p : IPoly), p ≠ [] →
      (IPoly.toPoly (IPoly.hornerAffineAux α h D p).1).eval u =
        (D : ℝ) ^ (p.length - 1) *
          (IPoly.toPoly p).eval (((α : ℝ) + (h : ℝ) * u) / (D : ℝ))
  | [], hp => (hp rfl).elim
  | [c], _ => by
    simp [IPoly.hornerAffineAux]
  | c :: c' :: cs, _ => by
    have ih := IPoly.eval_hornerAffineAux α h D hD u (c' :: cs) (List.cons_ne_nil c' cs)
    have hsnd := IPoly.hornerAffineAux_snd α h D (c' :: cs)
    simp only [IPoly.hornerAffineAux, IPoly.toPoly_addConst, IPoly.toPoly_mulLin,
      eval_add, eval_mul, eval_C, eval_X, ih, hsnd]
    simp only [IPoly.eval_cons, List.length_cons, Nat.add_sub_cancel, Int.cast_mul, Int.cast_pow]
    have hpow : (D : ℝ) ^ (cs.length + 1) = (D : ℝ) * (D : ℝ) ^ cs.length := by ring
    rw [hpow]
    field_simp [hD]
    ring

/-! ### Multiplication-free Bernstein expansion and real positivity on `[0, 1]` -/

def IPoly.bernsteinStepAux (prev b : ℤ) : IPoly → IPoly
  | [] => [b - prev]
  | c :: cs => (c - prev) :: IPoly.bernsteinStepAux c b cs

theorem IPoly.toPoly_bernsteinStepAux (b : ℤ) :
    ∀ (prev : ℤ) (cs : IPoly),
      IPoly.toPoly (IPoly.bernsteinStepAux prev b cs) =
        (1 - Polynomial.X) * IPoly.toPoly cs - Polynomial.C (prev : ℝ) +
          Polynomial.C (b : ℝ) * Polynomial.X ^ cs.length
  | prev, [] => by
    simp only [IPoly.bernsteinStepAux, IPoly.toPoly_cons, IPoly.toPoly_nil, List.length_nil,
      pow_zero, Int.cast_sub, map_sub]
    ring
  | prev, c :: cs => by
    simp only [IPoly.bernsteinStepAux, IPoly.toPoly_cons, IPoly.toPoly_bernsteinStepAux b c cs,
      List.length_cons, pow_succ, Int.cast_sub, map_sub]
    ring

def IPoly.bernsteinStep (acc : IPoly) (b : ℤ) : IPoly :=
  match acc with
  | [] => [b]
  | c :: cs => c :: IPoly.bernsteinStepAux c b cs

theorem IPoly.toPoly_bernsteinStep (acc : IPoly) (b : ℤ) :
    IPoly.toPoly (IPoly.bernsteinStep acc b) =
      (1 - Polynomial.X) * IPoly.toPoly acc + Polynomial.C (b : ℝ) * Polynomial.X ^ acc.length := by
  cases acc with
  | nil =>
    simp only [IPoly.bernsteinStep, IPoly.toPoly_cons, IPoly.toPoly_nil, List.length_nil, pow_zero]
    ring
  | cons c cs =>
    simp only [IPoly.bernsteinStep, IPoly.toPoly_cons, IPoly.toPoly_bernsteinStepAux b c cs,
      List.length_cons, pow_succ]
    ring

theorem IPoly.length_bernsteinStepAux (prev b : ℤ) :
    ∀ (cs : IPoly), (IPoly.bernsteinStepAux prev b cs).length = cs.length + 1
  | [] => rfl
  | c :: cs => by simp [IPoly.bernsteinStepAux, IPoly.length_bernsteinStepAux c b cs]

theorem IPoly.length_bernsteinStep (acc : IPoly) (b : ℤ) :
    (IPoly.bernsteinStep acc b).length = acc.length + 1 := by
  cases acc with
  | nil => rfl
  | cons c cs => simp [IPoly.bernsteinStep, IPoly.length_bernsteinStepAux]

def IPoly.fromBernsteinAux (acc : IPoly) : List ℤ → IPoly
  | [] => acc
  | b :: bs => IPoly.fromBernsteinAux (IPoly.bernsteinStep acc b) bs

/-- Expands unnormalized Bernstein coefficients `[B₀, …, B_d]` into `∑ Bⱼ Xʲ (1 - X)^(d - j)`
using pure integer subtractions (zero multiplications, zero binomials). -/
def IPoly.fromBernstein : List ℤ → IPoly
  | [] => []
  | b :: bs => IPoly.fromBernsteinAux [b] bs

theorem IPoly.eval_bernsteinStep_pos {acc : IPoly} {b : ℤ}
    (hlen : 0 < acc.length)
    (hacc : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (IPoly.toPoly acc).eval u)
    (hb : (0 : ℤ) < b) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (IPoly.toPoly (IPoly.bernsteinStep acc b)).eval u := by
  intro u hu
  rw [IPoly.toPoly_bernsteinStep]
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C, eval_pow]
  have hacc_u : 0 < (IPoly.toPoly acc).eval u := hacc u hu
  have hb_r : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · have hpow : (0 : ℝ) ^ acc.length = 0 := zero_pow (Nat.ne_of_gt hlen)
    rw [hpow]
    linarith
  · have h1 : 0 ≤ (1 - u) * (IPoly.toPoly acc).eval u :=
      mul_nonneg (sub_nonneg.mpr hu.2) (le_of_lt hacc_u)
    have h2 : 0 < (b : ℝ) * u ^ acc.length := mul_pos hb_r (pow_pos hu_pos acc.length)
    linarith

theorem IPoly.eval_fromBernsteinAux_pos :
    ∀ (bs : List ℤ) (acc : IPoly),
      0 < acc.length →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (IPoly.toPoly acc).eval u) →
      (∀ b ∈ bs, (0 : ℤ) < b) →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (IPoly.toPoly (IPoly.fromBernsteinAux acc bs)).eval u
  | [], acc, _, hacc, _, u, hu => hacc u hu
  | b :: bs, acc, hlen, hacc, hpos, u, hu => by
    have hb : (0 : ℤ) < b := hpos b (by simp)
    have hrest : ∀ x ∈ bs, (0 : ℤ) < x := fun x hx => hpos x (by simp [hx])
    apply IPoly.eval_fromBernsteinAux_pos bs (IPoly.bernsteinStep acc b)
    · rw [IPoly.length_bernsteinStep]; omega
    · exact IPoly.eval_bernsteinStep_pos hlen hacc hb
    · exact hrest
    · exact hu

theorem IPoly.eval_fromBernstein_pos (bs : List ℤ) (hne : bs ≠ [])
    (hpos : ∀ b ∈ bs, (0 : ℤ) < b) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (IPoly.toPoly (IPoly.fromBernstein bs)).eval u := by
  cases bs with
  | nil => exact (hne rfl).elim
  | cons b bs =>
    apply IPoly.eval_fromBernsteinAux_pos bs [b] (by simp)
    · intro u _
      simp only [IPoly.toPoly_cons, IPoly.toPoly_nil, mul_zero, add_zero, eval_C]
      exact Int.cast_pos.mpr (hpos b (by simp))
    · exact fun x hx => hpos x (by simp [hx])

/-! ### Real-interval Bernstein witness checking and piecewise subdivision -/

/-- Checks a single Bernstein positivity witness `(α, β, D, g, B)` certifying
`∀ r ∈ [α/D, β/D], 0 < p.toPoly.eval r`. -/
def IPoly.checkBernsteinInterval (α β D g : ℤ) (p B : IPoly) : Bool :=
  intPos D && intLt α β && intPos g &&
  (!p.isEmpty) && (!B.isEmpty) && allIntPos B &&
  IPoly.eqBool (IPoly.hornerAffine α (β - α) D p) (IPoly.scale g (IPoly.fromBernstein B))

theorem IPoly.pos_of_checkBernsteinInterval (α β D g : ℤ) (p B : IPoly)
    (h : IPoly.checkBernsteinInterval α β D g p B = true) :
    ∀ r ∈ Set.Icc ((α : ℝ) / (D : ℝ)) ((β : ℝ) / (D : ℝ)), 0 < (IPoly.toPoly p).eval r := by
  simp only [IPoly.checkBernsteinInterval, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hD_b, hlt_b⟩, hg_b⟩, hp_ne⟩, hB_ne⟩, hB_pos_b⟩, heq_b⟩ := h
  have hD : (0 : ℝ) < (D : ℝ) := intPos_real hD_b
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD
  have hαβ : (α : ℝ) < (β : ℝ) := Int.cast_lt.mpr ((intLt_iff α β).mp hlt_b)
  have hdiff : (0 : ℝ) < (β : ℝ) - (α : ℝ) := sub_pos.mpr hαβ
  have hg : (0 : ℝ) < (g : ℝ) := intPos_real hg_b
  have hB_pos : ∀ b ∈ B, (0 : ℤ) < b := (allIntPos_iff B).mp hB_pos_b
  have hpoly_eq := IPoly.toPoly_eq_of_eqBool _ _ heq_b
  intro r hr
  let u : ℝ := ((D : ℝ) * r - (α : ℝ)) / ((β : ℝ) - (α : ℝ))
  have hr_lo : (α : ℝ) ≤ (D : ℝ) * r := by
    have := (div_le_iff₀ hD).mp hr.1
    linarith
  have hr_hi : (D : ℝ) * r ≤ (β : ℝ) := by
    have := (le_div_iff₀ hD).mp hr.2
    linarith
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hr_lo) (le_of_lt hdiff)
    · rw [div_le_one hdiff]
      linarith
  have hu_r : ((α : ℝ) + ((β - α : ℤ) : ℝ) * u) / (D : ℝ) = r := by
    simp only [u, Int.cast_sub]
    have hdiff_ne : (β : ℝ) - (α : ℝ) ≠ 0 := ne_of_gt hdiff
    field_simp [hD_ne, hdiff_ne]
    ring
  have hB_eval : 0 < (IPoly.toPoly (IPoly.fromBernstein B)).eval u :=
    IPoly.eval_fromBernstein_pos B hB_ne hB_pos u hu
  have hrhs_pos : 0 < (IPoly.toPoly (IPoly.scale g (IPoly.fromBernstein B))).eval u := by
    rw [IPoly.toPoly_scale, eval_mul, eval_C]
    exact mul_pos hg hB_eval
  have hlhs_pos : 0 < (IPoly.toPoly (IPoly.hornerAffine α (β - α) D p)).eval u := by
    rwa [hpoly_eq]
  rw [IPoly.hornerAffine, IPoly.eval_hornerAffineAux α (β - α) D hD_ne u p hp_ne, hu_r] at hlhs_pos
  have hDpow : (0 : ℝ) < (D : ℝ) ^ (p.length - 1) := pow_pos hD _
  exact pos_of_mul_pos_right hlhs_pos (le_of_lt hDpow)

/-- Checks a contiguous list of Bernstein subinterval witnesses covering
`[curN / curD, targetN / targetD]`. -/
def IPoly.checkCoverAux (curN curD targetN targetD : ℤ) (p : IPoly) :
    List (ℤ × ℤ × ℤ × ℤ × IPoly) → Bool
  | [] => curN * targetD == targetN * curD
  | (α, β, D, g, B) :: rest =>
    (curN * D == α * curD) &&
    IPoly.checkBernsteinInterval α β D g p B &&
    IPoly.checkCoverAux β D targetN targetD p rest

theorem IPoly.pos_of_checkCoverAux (targetN targetD : ℤ) (htD : (0 : ℝ) < (targetD : ℝ))
    (p : IPoly) :
    ∀ (pieces : List (ℤ × ℤ × ℤ × ℤ × IPoly)) (curN curD : ℤ),
      pieces ≠ [] →
      (0 : ℝ) < (curD : ℝ) →
      IPoly.checkCoverAux curN curD targetN targetD p pieces = true →
      ∀ r ∈ Set.Icc ((curN : ℝ) / (curD : ℝ)) ((targetN : ℝ) / (targetD : ℝ)),
        0 < (IPoly.toPoly p).eval r
  | [], _, _, hne, _, _, _, _ => (hne rfl).elim
  | [(α, β, D, g, B)], curN, curD, _, hcD, h, r, hr => by
    simp only [IPoly.checkCoverAux, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hleft, hcert⟩, hright⟩ := h
    have hD_b : intPos D = true := by
      simp only [IPoly.checkBernsteinInterval, Bool.and_eq_true] at hcert
      exact hcert.1.1.1.1.1.1
    have hD : (0 : ℝ) < (D : ℝ) := intPos_real hD_b
    have hL : (curN : ℝ) / (curD : ℝ) = (α : ℝ) / (D : ℝ) := by
      rw [div_eq_div_iff (ne_of_gt hcD) (ne_of_gt hD)]
      exact_mod_cast hleft
    have hR : (β : ℝ) / (D : ℝ) = (targetN : ℝ) / (targetD : ℝ) := by
      rw [div_eq_div_iff (ne_of_gt hD) (ne_of_gt htD)]
      exact_mod_cast hright
    exact IPoly.pos_of_checkBernsteinInterval α β D g p B hcert r ⟨hL ▸ hr.1, hR.symm ▸ hr.2⟩
  | (α, β, D, g, B) :: next :: rest, curN, curD, _, hcD, h, r, hr => by
    rw [IPoly.checkCoverAux] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hleft, hcert⟩, hrest⟩ := h
    have hD_b : intPos D = true := by
      simp only [IPoly.checkBernsteinInterval, Bool.and_eq_true] at hcert
      exact hcert.1.1.1.1.1.1
    have hD : (0 : ℝ) < (D : ℝ) := intPos_real hD_b
    have hL : (curN : ℝ) / (curD : ℝ) = (α : ℝ) / (D : ℝ) := by
      rw [div_eq_div_iff (ne_of_gt hcD) (ne_of_gt hD)]
      exact_mod_cast hleft
    rcases le_total r ((β : ℝ) / (D : ℝ)) with hr_le | hr_ge
    · exact IPoly.pos_of_checkBernsteinInterval α β D g p B hcert r ⟨hL ▸ hr.1, hr_le⟩
    · exact IPoly.pos_of_checkCoverAux targetN targetD htD p (next :: rest) β D
        (List.cons_ne_nil next rest) hD hrest r ⟨hr_ge, hr.2⟩

/-- Top-level piecewise Bernstein positivity checker on `[loN / loD, hiN / hiD]`. -/
def IPoly.checkPosOnIcc (loN loD hiN hiD : ℤ) (p : IPoly)
    (pieces : List (ℤ × ℤ × ℤ × ℤ × IPoly)) : Bool :=
  intPos loD && intPos hiD && (!pieces.isEmpty) &&
  IPoly.checkCoverAux loN loD hiN hiD p pieces

theorem IPoly.pos_of_checkPosOnIcc (loN loD hiN hiD : ℤ) (p : IPoly)
    (pieces : List (ℤ × ℤ × ℤ × ℤ × IPoly))
    (h : IPoly.checkPosOnIcc loN loD hiN hiD p pieces = true) :
    ∀ r ∈ Set.Icc ((loN : ℝ) / (loD : ℝ)) ((hiN : ℝ) / (hiD : ℝ)),
      0 < (IPoly.toPoly p).eval r := by
  simp only [IPoly.checkPosOnIcc, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨hloD, hhiD⟩, hne⟩, hcov⟩ := h
  exact IPoly.pos_of_checkCoverAux hiN hiD (intPos_real hhiD) p pieces loN loD hne
    (intPos_real hloD) hcov

/-! ### Scaled integer polynomials and fast algebraic identity checkers -/

/-- A primitive integer polynomial with positive rational scale factor `num / den`. -/
structure ScaledIPoly where
  poly : IPoly
  num : ℤ
  den : ℤ

noncomputable def ScaledIPoly.toRealPoly (s : ScaledIPoly) : Polynomial ℝ :=
  Polynomial.C ((s.num : ℝ) / (s.den : ℝ)) * s.poly.toPoly

theorem ScaledIPoly.pos_of_checkPosOnIcc (loN loD hiN hiD : ℤ) (s : ScaledIPoly)
    (pieces : List (ℤ × ℤ × ℤ × ℤ × IPoly))
    (hnum : intPos s.num = true) (hden : intPos s.den = true)
    (h : IPoly.checkPosOnIcc loN loD hiN hiD s.poly pieces = true) :
    ∀ r ∈ Set.Icc ((loN : ℝ) / (loD : ℝ)) ((hiN : ℝ) / (hiD : ℝ)),
      0 < s.toRealPoly.eval r := by
  intro r hr
  rw [ScaledIPoly.toRealPoly, eval_mul, eval_C]
  exact mul_pos (div_pos (intPos_real hnum) (intPos_real hden))
    (IPoly.pos_of_checkPosOnIcc loN loD hiN hiD s.poly pieces h r hr)

/-- Verifies `out = a * b - c * d` in `Polynomial ℝ` via primitive integer arithmetic. -/
def ScaledIPoly.checkRecurrence (k0 k1 k2 : ℤ) (out a b c d : ScaledIPoly) : Bool :=
  intPos k0 && intPos out.den && intPos a.den && intPos b.den && intPos c.den && intPos d.den &&
  (k0 * out.den * a.num * b.num == k1 * out.num * a.den * b.den) &&
  (k0 * out.den * c.num * d.num == k2 * out.num * c.den * d.den) &&
  IPoly.eqBool
    (IPoly.scale k0 out.poly)
    (IPoly.sub (IPoly.scale k1 (IPoly.mul a.poly b.poly))
               (IPoly.scale k2 (IPoly.mul c.poly d.poly)))

theorem ScaledIPoly.recurrence_eq (k0 k1 k2 : ℤ) (out a b c d : ScaledIPoly)
    (h : ScaledIPoly.checkRecurrence k0 k1 k2 out a b c d = true) :
    out.toRealPoly = a.toRealPoly * b.toRealPoly - c.toRealPoly * d.toRealPoly := by
  simp only [ScaledIPoly.checkRecurrence, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hk0_b, houtD_b⟩, haD_b⟩, hbD_b⟩, hcD_b⟩, hdD_b⟩, hsc1⟩, hsc2⟩, hpoly_b⟩ := h
  have hk0 : (k0 : ℝ) ≠ 0 := intPos_ne_zero_real hk0_b
  have houtD : (out.den : ℝ) ≠ 0 := intPos_ne_zero_real houtD_b
  have haD : (a.den : ℝ) ≠ 0 := intPos_ne_zero_real haD_b
  have hbD : (b.den : ℝ) ≠ 0 := intPos_ne_zero_real hbD_b
  have hcD : (c.den : ℝ) ≠ 0 := intPos_ne_zero_real hcD_b
  have hdD : (d.den : ℝ) ≠ 0 := intPos_ne_zero_real hdD_b
  have hpoly := IPoly.toPoly_eq_of_eqBool _ _ hpoly_b
  simp only [IPoly.toPoly_scale, IPoly.toPoly_sub, IPoly.toPoly_mul] at hpoly
  have hs1 : ((k1 : ℝ) * ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ)))) =
      ((a.num : ℝ) / (a.den : ℝ)) * ((b.num : ℝ) / (b.den : ℝ)) := by
    have h1r : (k0 : ℝ) * (out.den : ℝ) * (a.num : ℝ) * (b.num : ℝ) =
        (k1 : ℝ) * (out.num : ℝ) * (a.den : ℝ) * (b.den : ℝ) := by exact_mod_cast hsc1
    field_simp [hk0, houtD, haD, hbD]
    linarith
  have hs2 : ((k2 : ℝ) * ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ)))) =
      ((c.num : ℝ) / (c.den : ℝ)) * ((d.num : ℝ) / (d.den : ℝ)) := by
    have h2r : (k0 : ℝ) * (out.den : ℝ) * (c.num : ℝ) * (d.num : ℝ) =
        (k2 : ℝ) * (out.num : ℝ) * (c.den : ℝ) * (d.den : ℝ) := by exact_mod_cast hsc2
    field_simp [hk0, houtD, hcD, hdD]
    linarith
  have h0 : ((k0 : ℝ) * ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ)))) =
      (out.num : ℝ) / (out.den : ℝ) := by
    field_simp [hk0, houtD]
  have hmul := congrArg (fun P => Polynomial.C ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ))) * P) hpoly
  simp only [ScaledIPoly.toRealPoly]
  calc
    Polynomial.C ((out.num : ℝ) / (out.den : ℝ)) * out.poly.toPoly
      = Polynomial.C ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ))) *
          (Polynomial.C (k0 : ℝ) * out.poly.toPoly) := by
            rw [← mul_assoc, ← map_mul, mul_comm ((out.num : ℝ) / _), h0]
    _ = Polynomial.C ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ))) *
          (Polynomial.C (k1 : ℝ) * (a.poly.toPoly * b.poly.toPoly) -
           Polynomial.C (k2 : ℝ) * (c.poly.toPoly * d.poly.toPoly)) := hmul
    _ = Polynomial.C ((k1 : ℝ) * ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ)))) *
          (a.poly.toPoly * b.poly.toPoly) -
        Polynomial.C ((k2 : ℝ) * ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ)))) *
          (c.poly.toPoly * d.poly.toPoly) := by
            rw [mul_sub]
            congr 1 <;> (rw [← mul_assoc, ← map_mul, mul_comm ((out.num : ℝ) / _)])
    _ = Polynomial.C (((a.num : ℝ) / (a.den : ℝ)) * ((b.num : ℝ) / (b.den : ℝ))) *
          (a.poly.toPoly * b.poly.toPoly) -
        Polynomial.C (((c.num : ℝ) / (c.den : ℝ)) * ((d.num : ℝ) / (d.den : ℝ))) *
          (c.poly.toPoly * d.poly.toPoly) := by rw [hs1, hs2]
    _ = Polynomial.C ((a.num : ℝ) / (a.den : ℝ)) * a.poly.toPoly *
          (Polynomial.C ((b.num : ℝ) / (b.den : ℝ)) * b.poly.toPoly) -
        Polynomial.C ((c.num : ℝ) / (c.den : ℝ)) * c.poly.toPoly *
          (Polynomial.C ((d.num : ℝ) / (d.den : ℝ)) * d.poly.toPoly) := by
            simp only [map_mul]; ring

/-- Verifies `out = a * b + c * d` in `Polynomial ℝ` via primitive integer arithmetic. -/
def ScaledIPoly.checkAddProd (k0 k1 k2 : ℤ) (out a b c d : ScaledIPoly) : Bool :=
  intPos k0 && intPos out.den && intPos a.den && intPos b.den && intPos c.den && intPos d.den &&
  (k0 * out.den * a.num * b.num == k1 * out.num * a.den * b.den) &&
  (k0 * out.den * c.num * d.num == k2 * out.num * c.den * d.den) &&
  IPoly.eqBool
    (IPoly.scale k0 out.poly)
    (IPoly.add (IPoly.scale k1 (IPoly.mul a.poly b.poly))
               (IPoly.scale k2 (IPoly.mul c.poly d.poly)))

theorem ScaledIPoly.addProd_eq (k0 k1 k2 : ℤ) (out a b c d : ScaledIPoly)
    (h : ScaledIPoly.checkAddProd k0 k1 k2 out a b c d = true) :
    out.toRealPoly = a.toRealPoly * b.toRealPoly + c.toRealPoly * d.toRealPoly := by
  simp only [ScaledIPoly.checkAddProd, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hk0_b, houtD_b⟩, haD_b⟩, hbD_b⟩, hcD_b⟩, hdD_b⟩, hsc1⟩, hsc2⟩, hpoly_b⟩ := h
  have hk0 : (k0 : ℝ) ≠ 0 := intPos_ne_zero_real hk0_b
  have houtD : (out.den : ℝ) ≠ 0 := intPos_ne_zero_real houtD_b
  have haD : (a.den : ℝ) ≠ 0 := intPos_ne_zero_real haD_b
  have hbD : (b.den : ℝ) ≠ 0 := intPos_ne_zero_real hbD_b
  have hcD : (c.den : ℝ) ≠ 0 := intPos_ne_zero_real hcD_b
  have hdD : (d.den : ℝ) ≠ 0 := intPos_ne_zero_real hdD_b
  have hpoly := IPoly.toPoly_eq_of_eqBool _ _ hpoly_b
  simp only [IPoly.toPoly_scale, IPoly.toPoly_add, IPoly.toPoly_mul] at hpoly
  have hs1 : ((k1 : ℝ) * ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ)))) =
      ((a.num : ℝ) / (a.den : ℝ)) * ((b.num : ℝ) / (b.den : ℝ)) := by
    have h1r : (k0 : ℝ) * (out.den : ℝ) * (a.num : ℝ) * (b.num : ℝ) =
        (k1 : ℝ) * (out.num : ℝ) * (a.den : ℝ) * (b.den : ℝ) := by exact_mod_cast hsc1
    field_simp [hk0, houtD, haD, hbD]
    linarith
  have hs2 : ((k2 : ℝ) * ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ)))) =
      ((c.num : ℝ) / (c.den : ℝ)) * ((d.num : ℝ) / (d.den : ℝ)) := by
    have h2r : (k0 : ℝ) * (out.den : ℝ) * (c.num : ℝ) * (d.num : ℝ) =
        (k2 : ℝ) * (out.num : ℝ) * (c.den : ℝ) * (d.den : ℝ) := by exact_mod_cast hsc2
    field_simp [hk0, houtD, hcD, hdD]
    linarith
  have h0 : ((k0 : ℝ) * ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ)))) =
      (out.num : ℝ) / (out.den : ℝ) := by
    field_simp [hk0, houtD]
  have hmul := congrArg (fun P => Polynomial.C ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ))) * P) hpoly
  simp only [ScaledIPoly.toRealPoly]
  calc
    Polynomial.C ((out.num : ℝ) / (out.den : ℝ)) * out.poly.toPoly
      = Polynomial.C ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ))) *
          (Polynomial.C (k0 : ℝ) * out.poly.toPoly) := by
            rw [← mul_assoc, ← map_mul, mul_comm ((out.num : ℝ) / _), h0]
    _ = Polynomial.C ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ))) *
          (Polynomial.C (k1 : ℝ) * (a.poly.toPoly * b.poly.toPoly) +
           Polynomial.C (k2 : ℝ) * (c.poly.toPoly * d.poly.toPoly)) := hmul
    _ = Polynomial.C ((k1 : ℝ) * ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ)))) *
          (a.poly.toPoly * b.poly.toPoly) +
        Polynomial.C ((k2 : ℝ) * ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ)))) *
          (c.poly.toPoly * d.poly.toPoly) := by
            rw [mul_add]
            congr 1 <;> (rw [← mul_assoc, ← map_mul, mul_comm ((out.num : ℝ) / _)])
    _ = Polynomial.C (((a.num : ℝ) / (a.den : ℝ)) * ((b.num : ℝ) / (b.den : ℝ))) *
          (a.poly.toPoly * b.poly.toPoly) +
        Polynomial.C (((c.num : ℝ) / (c.den : ℝ)) * ((d.num : ℝ) / (d.den : ℝ))) *
          (c.poly.toPoly * d.poly.toPoly) := by rw [hs1, hs2]
    _ = Polynomial.C ((a.num : ℝ) / (a.den : ℝ)) * a.poly.toPoly *
          (Polynomial.C ((b.num : ℝ) / (b.den : ℝ)) * b.poly.toPoly) +
        Polynomial.C ((c.num : ℝ) / (c.den : ℝ)) * c.poly.toPoly *
          (Polynomial.C ((d.num : ℝ) / (d.den : ℝ)) * d.poly.toPoly) := by
            simp only [map_mul]; ring

/-- Verifies `out = a * b` in `Polynomial ℝ` via primitive integer arithmetic. -/
def ScaledIPoly.checkMul (k0 k1 : ℤ) (out a b : ScaledIPoly) : Bool :=
  intPos k0 && intPos out.den && intPos a.den && intPos b.den &&
  (k0 * out.den * a.num * b.num == k1 * out.num * a.den * b.den) &&
  IPoly.eqBool (IPoly.scale k0 out.poly) (IPoly.scale k1 (IPoly.mul a.poly b.poly))

theorem ScaledIPoly.mul_eq (k0 k1 : ℤ) (out a b : ScaledIPoly)
    (h : ScaledIPoly.checkMul k0 k1 out a b = true) :
    out.toRealPoly = a.toRealPoly * b.toRealPoly := by
  simp only [ScaledIPoly.checkMul, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hk0_b, houtD_b⟩, haD_b⟩, hbD_b⟩, hsc1⟩, hpoly_b⟩ := h
  have hk0 : (k0 : ℝ) ≠ 0 := intPos_ne_zero_real hk0_b
  have houtD : (out.den : ℝ) ≠ 0 := intPos_ne_zero_real houtD_b
  have haD : (a.den : ℝ) ≠ 0 := intPos_ne_zero_real haD_b
  have hbD : (b.den : ℝ) ≠ 0 := intPos_ne_zero_real hbD_b
  have hpoly := IPoly.toPoly_eq_of_eqBool _ _ hpoly_b
  simp only [IPoly.toPoly_scale, IPoly.toPoly_mul] at hpoly
  have hs1 : ((k1 : ℝ) * ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ)))) =
      ((a.num : ℝ) / (a.den : ℝ)) * ((b.num : ℝ) / (b.den : ℝ)) := by
    have h1r : (k0 : ℝ) * (out.den : ℝ) * (a.num : ℝ) * (b.num : ℝ) =
        (k1 : ℝ) * (out.num : ℝ) * (a.den : ℝ) * (b.den : ℝ) := by exact_mod_cast hsc1
    field_simp [hk0, houtD, haD, hbD]
    linarith
  have h0 : ((k0 : ℝ) * ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ)))) =
      (out.num : ℝ) / (out.den : ℝ) := by
    field_simp [hk0, houtD]
  have hmul := congrArg (fun P => Polynomial.C ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ))) * P) hpoly
  simp only [ScaledIPoly.toRealPoly]
  calc
    Polynomial.C ((out.num : ℝ) / (out.den : ℝ)) * out.poly.toPoly
      = Polynomial.C ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ))) *
          (Polynomial.C (k0 : ℝ) * out.poly.toPoly) := by
            rw [← mul_assoc, ← map_mul, mul_comm ((out.num : ℝ) / _), h0]
    _ = Polynomial.C ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ))) *
          (Polynomial.C (k1 : ℝ) * (a.poly.toPoly * b.poly.toPoly)) := hmul
    _ = Polynomial.C ((k1 : ℝ) * ((out.num : ℝ) / ((k0 : ℝ) * (out.den : ℝ)))) *
          (a.poly.toPoly * b.poly.toPoly) := by
            rw [← mul_assoc, ← map_mul, mul_comm _ (k1 : ℝ)]
    _ = Polynomial.C (((a.num : ℝ) / (a.den : ℝ)) * ((b.num : ℝ) / (b.den : ℝ))) *
          (a.poly.toPoly * b.poly.toPoly) := by rw [hs1]
    _ = Polynomial.C ((a.num : ℝ) / (a.den : ℝ)) * a.poly.toPoly *
          (Polynomial.C ((b.num : ℝ) / (b.den : ℝ)) * b.poly.toPoly) := by
            simp only [map_mul]; ring

/-- Unit scaled polynomial `1`. -/
def ScaledIPoly.one : ScaledIPoly := ⟨[1], 1, 1⟩

@[simp] theorem ScaledIPoly.one_toRealPoly : ScaledIPoly.one.toRealPoly = 1 := by
  simp [ScaledIPoly.one, ScaledIPoly.toRealPoly]

/-- Integer constant as a `ScaledIPoly`. -/
def ScaledIPoly.ofNat (m : ℕ) : ScaledIPoly := ⟨[1], (m : ℤ), 1⟩

@[simp] theorem ScaledIPoly.ofNat_toRealPoly (m : ℕ) :
    (ScaledIPoly.ofNat m).toRealPoly = Polynomial.C (m : ℝ) := by
  simp [ScaledIPoly.ofNat, ScaledIPoly.toRealPoly]

theorem ScaledIPoly.toRealPoly_const (a num den : ℤ) (c0 : ℝ)
    (h0 : (num : ℝ) / (den : ℝ) * (a : ℝ) = c0) :
    (ScaledIPoly.mk [a] num den).toRealPoly = Polynomial.C c0 := by
  simp only [ScaledIPoly.toRealPoly, IPoly.toPoly, mul_zero, add_zero, ← map_mul, h0]

theorem ScaledIPoly.toRealPoly_lin (a b num den : ℤ) (c0 c1 : ℝ)
    (h0 : (num : ℝ) / (den : ℝ) * (a : ℝ) = c0)
    (h1 : (num : ℝ) / (den : ℝ) * (b : ℝ) = c1) :
    (ScaledIPoly.mk [a, b] num den).toRealPoly =
      Polynomial.C c0 + Polynomial.C c1 * Polynomial.X := by
  simp only [ScaledIPoly.toRealPoly, IPoly.toPoly, mul_zero, add_zero]
  calc
    Polynomial.C ((num : ℝ) / (den : ℝ)) * (Polynomial.C (a : ℝ) + Polynomial.X * Polynomial.C (b : ℝ))
      = Polynomial.C ((num : ℝ) / (den : ℝ)) * Polynomial.C (a : ℝ) +
        Polynomial.C ((num : ℝ) / (den : ℝ)) * Polynomial.C (b : ℝ) * Polynomial.X := by ring
    _ = Polynomial.C c0 + Polynomial.C c1 * Polynomial.X := by simp only [← map_mul, h0, h1]

theorem ScaledIPoly.toRealPoly_quad (a b c num den : ℤ) (c0 c1 c2 : ℝ)
    (h0 : (num : ℝ) / (den : ℝ) * (a : ℝ) = c0)
    (h1 : (num : ℝ) / (den : ℝ) * (b : ℝ) = c1)
    (h2 : (num : ℝ) / (den : ℝ) * (c : ℝ) = c2) :
    (ScaledIPoly.mk [a, b, c] num den).toRealPoly =
      Polynomial.C c0 + Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2 := by
  simp only [ScaledIPoly.toRealPoly, IPoly.toPoly, mul_zero, add_zero]
  calc
    Polynomial.C ((num : ℝ) / (den : ℝ)) *
        (Polynomial.C (a : ℝ) + Polynomial.X * (Polynomial.C (b : ℝ) + Polynomial.X * Polynomial.C (c : ℝ)))
      = Polynomial.C ((num : ℝ) / (den : ℝ)) * Polynomial.C (a : ℝ) +
        Polynomial.C ((num : ℝ) / (den : ℝ)) * Polynomial.C (b : ℝ) * Polynomial.X +
        Polynomial.C ((num : ℝ) / (den : ℝ)) * Polynomial.C (c : ℝ) * Polynomial.X ^ 2 := by ring
    _ = Polynomial.C c0 + Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2 := by
        simp only [← map_mul, h0, h1, h2]

/-! ### Exact real double-border schedules and tridiagonal Sylvester minors -/

/-- A two-parameter double-border schedule `(t₁(r), t₂(r), μ(r))` over `Polynomial ℝ`. -/
structure RealSchedule where
  t1 : Polynomial ℝ
  t2 : Polynomial ℝ
  mu : Polynomial ℝ

noncomputable def cPoly : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) * Polynomial.X
noncomputable def sPoly : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) - Polynomial.C (1 / 2 : ℝ) * Polynomial.X
noncomputable def c2Poly : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2
noncomputable def s2Poly : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) - Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2

private lemma C_half_sq : (Polynomial.C (1 / 2 : ℝ)) ^ 2 = Polynomial.C (1 / 4 : ℝ) := by
  rw [← map_pow]; norm_num

private lemma C_half_pow4 : (Polynomial.C (1 / 2 : ℝ)) ^ 4 = Polynomial.C (1 / 16 : ℝ) := by
  rw [← map_pow]; norm_num

private lemma C_two : Polynomial.C (2 : ℝ) = (2 : Polynomial ℝ) :=
  map_ofNat Polynomial.C 2

theorem cPoly_sq_add_sPoly_sq : cPoly ^ 2 + sPoly ^ 2 = c2Poly := by
  simp only [cPoly, sPoly, c2Poly]
  have h2 : Polynomial.C (1 / 4 : ℝ) + Polynomial.C (1 / 4 : ℝ) = Polynomial.C (1 / 2 : ℝ) := by
    rw [← map_add]; norm_num
  calc
    (C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * X) ^ 2 + (C (1 / 2 : ℝ) - C (1 / 2 : ℝ) * X) ^ 2
      = (C (1 / 2 : ℝ) ^ 2 + C (1 / 2 : ℝ) ^ 2) + (C (1 / 2 : ℝ) ^ 2 + C (1 / 2 : ℝ) ^ 2) * X ^ 2 := by ring
    _ = C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * X ^ 2 := by rw [C_half_sq, h2]

noncomputable def d00Poly (S : RealSchedule) : Polynomial ℝ := c2Poly * S.t1 ^ 2 - sPoly ^ 2
noncomputable def d11Poly (S : RealSchedule) : Polynomial ℝ := c2Poly * S.t2 ^ 2 - cPoly ^ 2
noncomputable def d01Poly : Polynomial ℝ := cPoly * sPoly
noncomputable def detDPoly (S : RealSchedule) : Polynomial ℝ :=
  c2Poly * (S.t1 ^ 2 * S.t2 ^ 2) - (cPoly ^ 2 * S.t1 ^ 2 + sPoly ^ 2 * S.t2 ^ 2)
noncomputable def quadPoly (S : RealSchedule) : Polynomial ℝ :=
  (cPoly ^ 2 * S.t2 ^ 2 + sPoly ^ 2 * S.t1 ^ 2) - c2Poly
noncomputable def trLamPoly (S : RealSchedule) : Polynomial ℝ :=
  (d00Poly S * quadPoly S - detDPoly S * cPoly ^ 2) +
  (d11Poly S * quadPoly S - detDPoly S * sPoly ^ 2)

/-- Exact polynomial identity `d00 * d11 - d01^2 = c2 * detD`. -/
theorem schur_detD_id (S : RealSchedule) :
    d00Poly S * d11Poly S - d01Poly ^ 2 = c2Poly * detDPoly S := by
  simp only [d00Poly, d11Poly, d01Poly, detDPoly, ← cPoly_sq_add_sPoly_sq]
  ring

/-- Exact polynomial identity `d11 * c^2 - 2 * d01 * c * s + d00 * s^2 = c2 * quad`. -/
theorem schur_quad_id (S : RealSchedule) :
    d11Poly S * cPoly ^ 2 - 2 * d01Poly * (cPoly * sPoly) + d00Poly S * sPoly ^ 2 =
      c2Poly * quadPoly S := by
  simp only [d00Poly, d11Poly, d01Poly, quadPoly, ← cPoly_sq_add_sPoly_sq]
  ring

/-- Exact polynomial identity `lam00 * lam11 - lam01^2 = 0` (`det(Λ) ≡ 0`). -/
theorem lam_det_zero (S : RealSchedule) :
    (d00Poly S * quadPoly S - detDPoly S * cPoly ^ 2) *
      (d11Poly S * quadPoly S - detDPoly S * sPoly ^ 2) -
      (d01Poly * quadPoly S - detDPoly S * (cPoly * sPoly)) ^ 2 = 0 := by
  simp only [d00Poly, d11Poly, d01Poly, detDPoly, quadPoly, ← cPoly_sq_add_sPoly_sq]
  ring

/-- Size of the even (`parity = 0`) or odd (`parity = 1`) tridiagonal block in sector `k`. -/
def blockLen (k parity : ℕ) : ℕ :=
  if parity = 0 then k / 2 + 1 else (k + 1) / 2

/-- Three-term leading principal minor recurrence for a symmetric tridiagonal matrix with
diagonal entries `d j` and squared off-diagonal entries `e2 j`. -/
noncomputable def tridiagMinor (d e2 : ℕ → Polynomial ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => d 0
  | j + 2 => d (j + 1) * tridiagMinor d e2 (j + 1) - e2 j * tridiagMinor d e2 j

/-- Diagonal entry of the Lower double-border block `G_{k,r} - μ D_k(t₁, t₂)²` at index `a`. -/
noncomputable def lowerDiag (S : RealSchedule) (k a : ℕ) : Polynomial ℝ :=
  (Polynomial.C (((a + 2) * (a + 1) : ℕ) : ℝ) * cPoly ^ 2 +
   Polynomial.C (((k - a + 2) * (k - a + 1) : ℕ) : ℝ) * sPoly ^ 2) -
  S.mu * (S.t1 ^ a * S.t2 ^ (k - a))

/-- Squared off-diagonal entry of the Lower double-border block coupling `a` and `a + 2`. -/
noncomputable def lowerOffSq (k a : ℕ) : Polynomial ℝ :=
  Polynomial.C (((a + 2) * (a + 1) * (k - a) * (k - a - 1) : ℕ) : ℝ) * (cPoly ^ 2 * sPoly ^ 2)

/-- Leading principal minors of the Lower double-border block for sector `k` and parity `0/1`. -/
noncomputable def lowerMinor (S : RealSchedule) (k parity : ℕ) : ℕ → Polynomial ℝ :=
  tridiagMinor (fun i => lowerDiag S k (2 * i + parity)) (fun i => lowerOffSq k (2 * i + parity))

/-- Diagonal entry of the cleared-denominator Upper double-border block at index `a`. -/
noncomputable def upperDiag (S : RealSchedule) (k a : ℕ) : Polynomial ℝ :=
  S.mu ^ 2 * ((detDPoly S) ^ a * (S.t1 * S.t2) ^ (k - a)) -
  (quadPoly S) ^ a *
    (Polynomial.C (((a + 2) * (a + 1) : ℕ) : ℝ) * c2Poly ^ 2 +
     Polynomial.C (((k - a + 2) * (k - a + 1) : ℕ) : ℝ) * s2Poly ^ 2)

/-- Squared off-diagonal entry of the cleared-denominator Upper block coupling `a` and `a + 2`. -/
noncomputable def upperOffSq (S : RealSchedule) (k a : ℕ) : Polynomial ℝ :=
  (quadPoly S) ^ (2 * a + 2) *
    (Polynomial.C (((a + 2) * (a + 1) * (k - a) * (k - a - 1) : ℕ) : ℝ) *
      (c2Poly ^ 2 * s2Poly ^ 2))

/-- Leading principal minors of the Upper double-border block for sector `k` and parity `0/1`. -/
noncomputable def upperMinor (S : RealSchedule) (k parity : ℕ) : ℕ → Polynomial ℝ :=
  tridiagMinor (fun i => upperDiag S k (2 * i + parity)) (fun i => upperOffSq S k (2 * i + parity))

/-! ### Fixed ScaledIPoly representations for `c`, `s`, `c²`, `s²`, `c₂`, `s₂`, etc. -/

def c_s : ScaledIPoly := ⟨[1, 1], 1, 2⟩
def s_s : ScaledIPoly := ⟨[1, -1], 1, 2⟩
def cSq_s : ScaledIPoly := ⟨[1, 2, 1], 1, 4⟩
def sSq_s : ScaledIPoly := ⟨[1, -2, 1], 1, 4⟩
def csSq_s : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 1, 16⟩
def c2_s : ScaledIPoly := ⟨[1, 0, 1], 1, 2⟩
def s2_s : ScaledIPoly := ⟨[1, 0, -1], 1, 2⟩
def c2Sq_s : ScaledIPoly := ⟨[1, 0, 2, 0, 1], 1, 4⟩
def s2Sq_s : ScaledIPoly := ⟨[1, 0, -2, 0, 1], 1, 4⟩
def c2s2Sq_s : ScaledIPoly := ⟨[1, 0, 0, 0, -2, 0, 0, 0, 1], 1, 16⟩

theorem c_s_eq : c_s.toRealPoly = cPoly := by
  simpa [c_s, cPoly] using ScaledIPoly.toRealPoly_lin 1 1 1 2 (1 / 2) (1 / 2) (by norm_num) (by norm_num)

theorem s_s_eq : s_s.toRealPoly = sPoly := by
  have h := ScaledIPoly.toRealPoly_lin 1 (-1) 1 2 (1 / 2) (-(1 / 2)) (by norm_num) (by norm_num)
  simp only [s_s, sPoly] at h ⊢
  rw [h, map_neg]; ring

theorem cSq_s_eq : cSq_s.toRealPoly = cPoly ^ 2 := by
  simp only [cSq_s, ScaledIPoly.toRealPoly, IPoly.toPoly, cPoly]
  norm_num
  ring_nf
  rw [C_half_sq, C_two]
  ring

theorem sSq_s_eq : sSq_s.toRealPoly = sPoly ^ 2 := by
  simp only [sSq_s, ScaledIPoly.toRealPoly, IPoly.toPoly, sPoly]
  norm_num
  ring_nf
  rw [C_half_sq, C_two]
  ring

theorem csSq_s_eq : csSq_s.toRealPoly = cPoly ^ 2 * sPoly ^ 2 := by
  simp only [csSq_s, ScaledIPoly.toRealPoly, IPoly.toPoly, cPoly, sPoly]
  norm_num
  ring_nf
  rw [C_half_pow4, C_two]
  ring

theorem c2_s_eq : c2_s.toRealPoly = c2Poly := by
  simpa [c2_s, c2Poly] using
    ScaledIPoly.toRealPoly_quad 1 0 1 1 2 (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)

theorem s2_s_eq : s2_s.toRealPoly = s2Poly := by
  have h := ScaledIPoly.toRealPoly_quad 1 0 (-1) 1 2 (1 / 2) 0 (-(1 / 2)) (by norm_num) (by norm_num) (by norm_num)
  simp only [s2_s, s2Poly, map_zero, zero_mul, add_zero, map_neg] at h ⊢
  rw [h]; ring

theorem c2Sq_s_eq : c2Sq_s.toRealPoly = c2Poly ^ 2 := by
  simp only [c2Sq_s, ScaledIPoly.toRealPoly, IPoly.toPoly, c2Poly]
  norm_num
  ring_nf
  rw [C_half_sq, C_two]
  ring

theorem s2Sq_s_eq : s2Sq_s.toRealPoly = s2Poly ^ 2 := by
  simp only [s2Sq_s, ScaledIPoly.toRealPoly, IPoly.toPoly, s2Poly]
  norm_num
  ring_nf
  rw [C_half_sq, C_two]
  ring

theorem c2s2Sq_s_eq : c2s2Sq_s.toRealPoly = c2Poly ^ 2 * s2Poly ^ 2 := by
  simp only [c2s2Sq_s, ScaledIPoly.toRealPoly, IPoly.toPoly, c2Poly, s2Poly]
  norm_num
  ring_nf
  rw [C_half_pow4, C_two]
  ring

end CholletOrder10
