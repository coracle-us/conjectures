import Conjectures.GyiresConjecture20.Order4Analytic

/-!
# Gyires's Conjecture 20 at Order `n = 4`: Sound Q20 Integer 4D Interval Checker (`Order4Outer`)

This module defines the zero-floating-point, zero-`isqrt`, Q20 (`SCALE = 2^20 = 1048576`)
integer interval tree checker `checkTree : CertTree → Box4 → Bool` and proves its complete
soundness theorem `checkTree_sound`:

If `checkTree t B = true`, then for EVERY doubly stochastic `4 × 4` matrix `A ∈ Ω_4` whose
sorted Walsh–Hadamard scalars `(a, b, c, K)` lie in `B` with `a + b + c ≥ 1/4`,
we have strictly `3 * (A * Aᵀ).permanent < 32 * A.permanent ^ 2`.
-/

open scoped Matrix BigOperators
open Matrix Finset

namespace GyiresConjecture20
namespace Order4

/-! ## Section 1: Q20 Exact Integer Arithmetic Primitives -/

abbrev SCALE : Int := 1048576
abbrev S0_LO : Int := 262144    -- exact 1/4 * SCALE
abbrev HALF  : Int := 524288    -- exact 1/2 * SCALE
abbrev T3_LO : Int := 349525    -- floor(1/3 * SCALE)
abbrev T3_HI : Int := 349526    -- ceil(1/3 * SCALE)

/-- Exact floor division `⌊n / d⌋` for `d > 0` (Euclidean division `Int.ediv`). -/
def divFloor (n d : Int) : Int := n / d

/-- Exact ceiling division `⌈n / d⌉` for `d > 0`. -/
def divCeil (n d : Int) : Int := (n + d - 1) / d

def ratLo (p q : Int) : Int := divFloor (p * SCALE) q
def ratHi (p q : Int) : Int := divCeil (p * SCALE) q
def mulLo (a b : Int) : Int := divFloor (a * b) SCALE
def mulHi (a b : Int) : Int := divCeil (a * b) SCALE

/-- Real value represented by Q20 integer `n`: `(n : ℝ) / (SCALE : ℝ)`. -/
noncomputable def toR (n : Int) : ℝ := (n : ℝ) / (SCALE : ℝ)

lemma scale_pos_R : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]

lemma divFloor_le {n d : Int} (hd : 0 < d) : ((divFloor n d : Int) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hdR]
  have h1 : (n / d) * d ≤ n := by
    have := Int.ediv_mul_le n hd.ne'
    linarith [mul_comm d (n / d)]
  exact_mod_cast h1

lemma le_divCeil {n d : Int} (hd : 0 < d) : (n : ℝ) / (d : ℝ) ≤ ((divCeil n d : Int) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  unfold divCeil
  have hmod : (n + d - 1) % d < d := Int.emod_lt_of_pos (n + d - 1) hd
  have hdiv : d * ((n + d - 1) / d) + (n + d - 1) % d = n + d - 1 :=
    Int.mul_ediv_add_emod (n + d - 1) d
  have hint : n ≤ ((n + d - 1) / d) * d := by nlinarith
  exact_mod_cast hint

lemma toR_le_toR {x y : Int} (h : x ≤ y) : toR x ≤ toR y := by
  unfold toR; exact div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos_R.le

lemma toR_lt_toR {x y : Int} (h : x < y) : toR x < toR y := by
  unfold toR; exact div_lt_div_of_pos_right (by exact_mod_cast h) scale_pos_R

lemma toR_zero : toR 0 = 0 := by unfold toR; simp
lemma toR_scale : toR SCALE = 1 := by unfold toR; norm_num [SCALE]
lemma toR_S0 : toR S0_LO = 1 / 4 := by unfold toR; norm_num [S0_LO, SCALE]
lemma toR_half : toR HALF = 1 / 2 := by unfold toR; norm_num [HALF, SCALE]
lemma toR_add (x y : Int) : toR (x + y) = toR x + toR y := by unfold toR; push_cast; ring
lemma toR_sub (x y : Int) : toR (x - y) = toR x - toR y := by unfold toR; push_cast; ring
lemma toR_neg (x : Int) : toR (-x) = -toR x := by unfold toR; push_cast; ring
lemma toR_mul_int (k x : Int) : toR (k * x) = (k : ℝ) * toR x := by unfold toR; push_cast; ring
lemma toR_min (x y : Int) : toR (min x y) = min (toR x) (toR y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (toR_le_toR h)]
  · rw [min_eq_right h, min_eq_right (toR_le_toR h)]
lemma toR_max (x y : Int) : toR (max x y) = max (toR x) (toR y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (toR_le_toR h)]
  · rw [max_eq_left h, max_eq_left (toR_le_toR h)]

lemma toR_divFloor_le {n d : Int} (hd : 0 < d) :
    toR (divFloor n d) ≤ toR n / (d : ℝ) := by
  unfold toR
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h := divFloor_le hd (n := n)
  rw [div_div, le_div_iff₀ (mul_pos scale_pos_R hdR)]
  have h1 : ((divFloor n d : Int) : ℝ) * (d : ℝ) ≤ (n : ℝ) := (le_div_iff₀ hdR).mp h
  have h2 : ((divFloor n d : Int) : ℝ) / (SCALE : ℝ) * ((SCALE : ℝ) * (d : ℝ)) =
      ((divFloor n d : Int) : ℝ) * (d : ℝ) := by field_simp [scale_pos_R.ne']
  linarith

lemma toR_le_divCeil {n d : Int} (hd : 0 < d) :
    toR n / (d : ℝ) ≤ toR (divCeil n d) := by
  unfold toR
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h := le_divCeil hd (n := n)
  rw [div_div, div_le_iff₀ (mul_pos scale_pos_R hdR)]
  have h1 : (n : ℝ) ≤ ((divCeil n d : Int) : ℝ) * (d : ℝ) := (div_le_iff₀ hdR).mp h
  have h2 : ((divCeil n d : Int) : ℝ) / (SCALE : ℝ) * ((SCALE : ℝ) * (d : ℝ)) =
      ((divCeil n d : Int) : ℝ) * (d : ℝ) := by field_simp [scale_pos_R.ne']
  linarith

lemma toR_ratLo_le {p q : Int} (hq : 0 < q) : toR (ratLo p q) ≤ (p : ℝ) / (q : ℝ) := by
  unfold ratLo
  have h := toR_divFloor_le hq (n := p * SCALE)
  have heq : toR (p * SCALE) = (p : ℝ) := by
    unfold toR; push_cast; field_simp [scale_pos_R.ne']
  rw [heq] at h; exact h

lemma toR_le_ratHi {p q : Int} (hq : 0 < q) : (p : ℝ) / (q : ℝ) ≤ toR (ratHi p q) := by
  unfold ratHi
  have h := toR_le_divCeil hq (n := p * SCALE)
  have heq : toR (p * SCALE) = (p : ℝ) := by
    unfold toR; push_cast; field_simp [scale_pos_R.ne']
  rw [heq] at h; exact h

lemma toR_mulLo_le (a b : Int) : toR (mulLo a b) ≤ toR a * toR b := by
  unfold mulLo toR
  have h := divFloor_le (show (0 : Int) < SCALE by decide) (n := a * b)
  have hs := scale_pos_R
  have h1 : ((divFloor (a * b) SCALE : Int) : ℝ) * (SCALE : ℝ) ≤ ((a * b : Int) : ℝ) :=
    (le_div_iff₀ hs).mp h
  rw [div_mul_div_comm, div_le_div_iff₀ hs (mul_pos hs hs)]
  push_cast at h1 ⊢
  nlinarith

lemma toR_le_mulHi (a b : Int) : toR a * toR b ≤ toR (mulHi a b) := by
  unfold mulHi toR
  have h := le_divCeil (show (0 : Int) < SCALE by decide) (n := a * b)
  have hs := scale_pos_R
  have h1 : ((a * b : Int) : ℝ) ≤ ((divCeil (a * b) SCALE : Int) : ℝ) * (SCALE : ℝ) :=
    (div_le_iff₀ hs).mp h
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hs hs) hs]
  push_cast at h1 ⊢
  nlinarith

lemma toR_divFloor_mul_le {a b d : Int} (hd : 0 < d) :
    toR (divFloor (a * b) (d * SCALE)) ≤ toR a * toR b / (d : ℝ) := by
  unfold toR
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs := scale_pos_R
  have hds : (0 : Int) < d * SCALE := Int.mul_pos hd (by decide)
  have h := divFloor_le hds (n := a * b)
  have h1 : ((divFloor (a * b) (d * SCALE) : Int) : ℝ) * ((d * SCALE : Int) : ℝ) ≤
      ((a * b : Int) : ℝ) := (le_div_iff₀ (by exact_mod_cast hds)).mp h
  rw [div_mul_div_comm, div_div, div_le_div_iff₀ hs (mul_pos (mul_pos hs hs) hdR)]
  push_cast at h1 ⊢
  nlinarith

lemma toR_le_divCeil_mul {a b d : Int} (hd : 0 < d) :
    toR a * toR b / (d : ℝ) ≤ toR (divCeil (a * b) (d * SCALE)) := by
  unfold toR
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs := scale_pos_R
  have hds : (0 : Int) < d * SCALE := Int.mul_pos hd (by decide)
  have h := le_divCeil hds (n := a * b)
  have h1 : ((a * b : Int) : ℝ) ≤
      ((divCeil (a * b) (d * SCALE) : Int) : ℝ) * ((d * SCALE : Int) : ℝ) :=
    (div_le_iff₀ (by exact_mod_cast hds)).mp h
  rw [div_mul_div_comm, div_div, div_le_div_iff₀ (mul_pos (mul_pos hs hs) hdR) hs]
  push_cast at h1 ⊢
  nlinarith

lemma toR_divFloor_lin_sq_le {a b d : Int} (hd : 0 < d) :
    toR (divFloor (3 * (a * a + b * b)) (d * SCALE)) ≤
      3 * ((toR a) ^ 2 + (toR b) ^ 2) / (d : ℝ) := by
  unfold toR
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs := scale_pos_R
  have hds : (0 : Int) < d * SCALE := Int.mul_pos hd (by decide)
  have h := divFloor_le hds (n := 3 * (a * a + b * b))
  have h1 : ((divFloor (3 * (a * a + b * b)) (d * SCALE) : Int) : ℝ) * ((d * SCALE : Int) : ℝ) ≤
      ((3 * (a * a + b * b) : Int) : ℝ) := (le_div_iff₀ (by exact_mod_cast hds)).mp h
  have hRHS : 3 * (((a : ℝ) / (SCALE : ℝ)) ^ 2 + ((b : ℝ) / (SCALE : ℝ)) ^ 2) / (d : ℝ) =
      3 * ((a : ℝ) * (a : ℝ) + (b : ℝ) * (b : ℝ)) / ((SCALE : ℝ) * (SCALE : ℝ) * (d : ℝ)) := by
    field_simp [hs.ne', hdR.ne']
  rw [hRHS, div_le_div_iff₀ hs (mul_pos (mul_pos hs hs) hdR)]
  push_cast at h1 ⊢
  nlinarith

/-! ## Section 2: Executable Q20 Interval Bounds (`q2`, `psi0`, `psi1`, `psi3`, `uMax`, `Phi1`) -/

def q2PtHi (R : Int) : Int :=
  if R ≤ 0 || R ≥ SCALE then 0
  else if 3 * R ≤ SCALE then divCeil (R * R) (3 * SCALE)
  else if 8 * R ≤ 3 * SCALE then divCeil (57 * R + 13 * SCALE) 864
  else if 2 * R ≤ SCALE then divCeil (314 * R - 49 * SCALE) 1728
  else
    let d := SCALE - R
    divCeil (d * d) (4 * SCALE)

def q2IvHi (lo hi : Int) : Int :=
  let l := max 0 lo
  let h := min SCALE hi
  if l > h then 0
  else if h ≤ HALF then q2PtHi h
  else if l ≥ HALF then q2PtHi l
  else 65536 -- exact SCALE / 16

def psi0Lo (R : Int) : Int :=
  if R ≤ 0 then 0
  else if 3 * R ≤ SCALE then divFloor (R * R) (32 * SCALE)
  else divFloor (5 * mulLo R R) 32 - divCeil (3 * q2PtHi R) 8

def psi1PtLo (R : Int) : Int :=
  -(divCeil (mulHi R R) 16) - divCeil (3 * q2PtHi R) 8

def psi1IvLo (lo hi : Int) : Int :=
  let r0 := min (psi1PtLo lo) (psi1PtLo hi)
  if lo ≤ HALF && HALF ≤ hi then min r0 (ratLo (-5) 128) else r0

def psi3PtLo (R : Int) : Int :=
  if R ≤ 0 then 0
  else if 3 * R ≤ SCALE then -(divCeil (R * R) (16 * SCALE))
  else divFloor (mulLo R R) 16 - divCeil (3 * q2PtHi R) 8

def psi3IvLo (lo hi : Int) : Int :=
  let r0 := min (psi3PtLo lo) (psi3PtLo hi)
  let r1 := if lo ≤ T3_HI && T3_LO ≤ hi then min r0 (ratLo (-1) 144) else r0
  if lo ≤ HALF && HALF ≤ hi then min r1 (ratLo (-1) 128) else r1

def uMaxHi (s : Int) : Int :=
  if s ≤ SCALE then mulHi s s
  else if s ≤ 2 * SCALE then
    let d := s - SCALE
    SCALE + mulHi d d
  else
    let d := s - 2 * SCALE
    2 * SCALE + mulHi d d

def phi1Pair (slo shi Cmax pLo pHi pq qLo qHi qq : Int) (acc : Int) : Int :=
  let il := max 0 (slo - pHi - qHi)
  let ih := min Cmax (shi - pLo - qLo)
  if il ≤ ih then max acc (pq + qq + q2IvHi il ih) else acc

def phi1RangeHi (slo shi Cmax : Int) : Int :=
  if Cmax < 0 || 3 * Cmax < slo then -1
  else
    let has1 := T3_LO ≤ Cmax
    let has2 := HALF ≤ Cmax
    let has3 := 0 < Cmax
    let b1Hi := min Cmax T3_HI
    let q1 := ratHi 1 27
    let q3 := q2PtHi Cmax
    let acc := phi1Pair slo shi Cmax 0 0 0 0 0 0 (-1)
    let acc := if has1 then phi1Pair slo shi Cmax 0 0 0 T3_LO b1Hi q1 acc else acc
    let acc := if has2 then phi1Pair slo shi Cmax 0 0 0 HALF HALF 65536 acc else acc
    let acc := if has3 then phi1Pair slo shi Cmax 0 0 0 Cmax Cmax q3 acc else acc
    let acc := if has1 then phi1Pair slo shi Cmax T3_LO b1Hi q1 T3_LO b1Hi q1 acc else acc
    let acc := if has1 && has2 then phi1Pair slo shi Cmax T3_LO b1Hi q1 HALF HALF 65536 acc else acc
    let acc := if has1 && has3 then phi1Pair slo shi Cmax T3_LO b1Hi q1 Cmax Cmax q3 acc else acc
    let acc := if has2 then phi1Pair slo shi Cmax HALF HALF 65536 HALF HALF 65536 acc else acc
    let acc := if has2 && has3 then phi1Pair slo shi Cmax HALF HALF 65536 Cmax Cmax q3 acc else acc
    let acc := if has3 then phi1Pair slo shi Cmax Cmax Cmax q3 Cmax Cmax q3 acc else acc
    acc

/-! ## Section 3: Box, Single-Pass `tighten1`, `CertTree`, and `checkTree` -/

structure Box4 where
  aLo : Int
  aHi : Int
  bLo : Int
  bHi : Int
  cLo : Int
  cHi : Int
  kLo : Int
  kHi : Int
  deriving DecidableEq, Repr

def rootBox : Box4 := ⟨0, SCALE, 0, SCALE, 0, SCALE, 0, 3 * SCALE⟩

def isEmptyBox (B : Box4) : Bool :=
  B.aLo > B.aHi || B.bLo > B.bHi || B.cLo > B.cHi || B.kLo > B.kHi

def tighten1 (B : Box4) : Box4 :=
  let aLo0 := max 0 B.aLo
  let aHi0 := min SCALE B.aHi
  let bLo0 := max 0 B.bLo
  let bHi0 := min SCALE B.bHi
  let cLo0 := max 0 B.cLo
  let cHi0 := min SCALE B.cHi
  let kLo0 := max 0 B.kLo
  let aLo1 := max aLo0 bLo0
  let bHi1 := min bHi0 aHi0
  let bLo1 := max bLo0 cLo0
  let cHi1 := min cHi0 bHi1
  let aLo2 := max aLo1 bLo1
  let cHi2 := min cHi1 bHi1
  let aLo3 := max aLo2 (S0_LO - bHi1 - cHi2)
  let bLo3 := max bLo1 (S0_LO - aHi0 - cHi2)
  let cLo3 := max cLo0 (S0_LO - aHi0 - bHi1)
  if aLo3 > aHi0 || bLo3 > bHi1 || cLo3 > cHi2 then
    ⟨aLo3, aHi0, bLo3, bHi1, cLo3, cHi2, kLo0, B.kHi⟩
  else
    let Ud := min (mulHi aHi0 bHi1) (mulHi (SCALE - aLo3) (SCALE - bLo3))
    let Ue := min (mulHi aHi0 cHi2) (mulHi (SCALE - aLo3) (SCALE - cLo3))
    let Uf := min (mulHi bHi1 cHi2) (mulHi (SCALE - bLo3) (SCALE - cLo3))
    let Dlo := mulLo aLo3 aLo3 + mulLo bLo3 bLo3 + mulLo cLo3 cLo3
    let e2Hi := mulHi aHi0 bHi1 + mulHi aHi0 cHi2 + mulHi bHi1 cHi2
    let kmaxUm := uMaxHi (aHi0 + bHi1 + cHi2) - Dlo
    let kHi3 := min B.kHi (min (2 * (Ud + Ue + Uf)) (min kmaxUm (2 * e2Hi)))
    ⟨aLo3, aHi0, bLo3, bHi1, cLo3, cHi2, kLo0, kHi3⟩

def splitLeft (B : Box4) (dim : Nat) (mid : Int) : Box4 :=
  match dim with
  | 0 => { B with aHi := mid }
  | 1 => { B with bHi := mid }
  | 2 => { B with cHi := mid }
  | _ => { B with kHi := mid }

def splitRight (B : Box4) (dim : Nat) (mid : Int) : Box4 :=
  match dim with
  | 0 => { B with aLo := mid }
  | 1 => { B with bLo := mid }
  | 2 => { B with cLo := mid }
  | _ => { B with kLo := mid }

def spreadCorner (av bv cv : Int) : Int :=
  let x1 := av - bv
  let x2 := av - cv
  let x3 := bv - cv
  mulHi x1 x1 + mulHi x2 x2 + mulHi x3 x3

def maxSpreadHi (B : Box4) : Int :=
  max (max (max (spreadCorner B.aLo B.bLo B.cLo) (spreadCorner B.aLo B.bLo B.cHi))
           (max (spreadCorner B.aLo B.bHi B.cLo) (spreadCorner B.aLo B.bHi B.cHi)))
      (max (max (spreadCorner B.aHi B.bLo B.cLo) (spreadCorner B.aHi B.bLo B.cHi))
           (max (spreadCorner B.aHi B.bHi B.cLo) (spreadCorner B.aHi B.bHi B.cHi)))

def f_s48 (sv : Int) : Int := divFloor sv 48 - divCeil (mulHi sv sv) 48

def permTriple (p : Nat) (Wd We Wf Ud Ue Uf : Int) : Int × Int × Int × Int × Int :=
  match p with
  | 0 => (Wd, We, Wf, Ud, Ue)
  | 1 => (Wd, Wf, We, Ud, Uf)
  | 2 => (We, Wd, Wf, Ue, Ud)
  | 3 => (We, Wf, Wd, Ue, Uf)
  | 4 => (Wf, Wd, We, Uf, Ud)
  | _ => (Wf, We, Wd, Uf, Ue)

inductive CertTree where
  | pruneEmpty
  | pruneU
  | pruneDet2 (alt : Bool)
  | prunePhi1 (rcWit : Int)
  | leaf (lMode : Nat) (detMode : Nat) (kLin : Bool) (toffPerm : Nat) (dlWit : Int) (rcWit : Int)
  | split (dim : Nat) (mid : Int) (left right : CertTree)
  deriving DecidableEq, Repr

def checkLeaf (B : Box4) (lMode detMode : Nat) (kLin : Bool) (toffPerm : Nat)
    (dlWit rcWit : Int) : Bool :=
  if isEmptyBox B then false
  else if B.aLo < 0 || B.aHi > SCALE || B.bLo < 0 || B.bHi > SCALE ||
          B.cLo < 0 || B.cHi > SCALE || B.kLo < 0 then false
  else
    let sLo := B.aLo + B.bLo + B.cLo
    let sHi := B.aHi + B.bHi + B.cHi
    let Dlo := mulLo B.aLo B.aLo + mulLo B.bLo B.bLo + mulLo B.cLo B.cLo
    let Dhi := mulHi B.aHi B.aHi + mulHi B.bHi B.bHi + mulHi B.cHi B.cHi
    let umHi := uMaxHi sHi
    let uLo := max (Dlo + B.kLo) (divFloor (sLo * sLo) (3 * SCALE))
    let uHi := min (Dhi + B.kHi) umHi
    if uLo > uHi then false
    else
      let abch := mulHi (mulHi B.aHi B.bHi) B.cHi
      let s2l := mulLo sLo sLo
      let s2h := mulHi sHi sHi
      let (detOk, detHi) :=
        match detMode with
        | 0 => (true, abch)
        | 1 =>
          let sm1 := max (Int.natAbs (sLo - SCALE) : Int) (Int.natAbs (sHi - SCALE) : Int)
          (true, divCeil (mulHi sm1 sm1 + SCALE - uLo) 2)
        | 2 =>
          (true, mulHi (mulHi (SCALE - B.aLo) (SCALE - B.bLo)) (SCALE - B.cLo) +
            abch - divFloor B.kLo 2)
        | _ =>
          let dab := max 0 (B.aLo - B.bHi)
          let dac := max 0 (B.aLo - B.cHi)
          let dbc := max 0 (B.bLo - B.cHi)
          let spreadLo := mulLo dab dab + mulLo dac dac + mulLo dbc dbc + 3 * B.kLo
          let d2Lo := max 0 (max (divFloor (3 * uLo - s2h) 2) (divFloor spreadLo 2))
          if dlWit < 0 || dlWit * dlWit > d2Lo * SCALE then (false, 0)
          else
            let d3 := if dlWit ≥ sHi then 0
                      else divCeil (mulHi (sHi - dlWit) (sHi - dlWit) * (sHi + 2 * dlWit)) (27 * SCALE)
            (true, d3)
      if !detOk then false
      else
        let Ud := min (mulHi B.aHi B.bHi) (mulHi (SCALE - B.aLo) (SCALE - B.bLo))
        let Ue := min (mulHi B.aHi B.cHi) (mulHi (SCALE - B.aLo) (SCALE - B.cLo))
        let Uf := min (mulHi B.bHi B.cHi) (mulHi (SCALE - B.bLo) (SCALE - B.cLo))
        let Wd := divCeil B.cHi 2 - divFloor (3 * (B.aLo * B.aLo + B.bLo * B.bLo)) (4 * SCALE)
        let We := divCeil B.bHi 2 - divFloor (3 * (B.aLo * B.aLo + B.cLo * B.cLo)) (4 * SCALE)
        let Wf := divCeil B.aHi 2 - divFloor (3 * (B.bLo * B.bLo + B.cLo * B.cLo)) (4 * SCALE)
        let (W1, W2, W3, U1, U2) := permTriple toffPerm Wd We Wf Ud Ue Uf
        if !(W1 ≥ W2 && W2 ≥ W3) then false
        else
          let (lOk, L, alpha) :=
            match lMode with
            | 0 =>
              let v := ratLo 3 32 + min (f_s48 sLo) (f_s48 sHi) +
                psi0Lo B.aLo + psi0Lo B.bLo + psi0Lo B.cLo + divFloor (5 * B.kLo) 96
              (true, v, ratLo 5 96)
            | 1 =>
              let v := ratLo 3 32 + divFloor sLo 48 + divFloor (7 * s2l) 96 +
                psi1IvLo B.aLo B.aHi + psi1IvLo B.bLo B.bHi + psi1IvLo B.cLo B.cHi +
                divFloor B.kLo 48
              (true, v, ratLo 1 48)
            | _ =>
              let discC := min (max 0 (6 * uHi - 2 * s2l)) (2 * maxSpreadHi B + 6 * B.kHi)
              if rcWit < 0 || rcWit * rcWit < discC * SCALE then (false, 0, 0)
              else
                let Cmax := min SCALE (divCeil (sHi + rcWit) 3)
                let qcol0 := phi1RangeHi sLo sHi Cmax
                if qcol0 < 0 then (false, 0, 0)
                else
                  let v := ratLo 3 32 + divFloor sLo 48 + divFloor (7 * s2l) 96 +
                    psi3IvLo B.aLo B.aHi + psi3IvLo B.bLo B.bHi + psi3IvLo B.cLo B.cHi +
                    divFloor (7 * B.kLo) 48 - divCeil (3 * qcol0) 8
                  (true, v, ratLo 7 48)
          if !lOk || L ≤ 0 then false
          else
            let detTerm := divCeil ((SCALE + sHi) * detHi) (4 * SCALE)
            let e2Lo := mulLo B.aLo B.bLo + mulLo B.aLo B.cLo + mulLo B.bLo B.cLo
            if !kLin then
              let smul := max 0 (max (s2l - uHi) (2 * e2Lo - B.kHi))
              let polyHi := 3 * mulHi uHi uHi - mulLo smul smul
              let Slo := divFloor B.kLo 2
              let Shi := divCeil B.kHi 2
              let toffHi := mulHi (W1 - W2) (min U1 Shi) + mulHi (W2 - W3) (min (U1 + U2) Shi) +
                mulHi W3 (if W3 ≥ 0 then Shi else Slo)
              let pZHi := ratHi 3 32 + divCeil uHi 16 + divCeil polyHi 32 + detTerm + toffHi
              32 * mulLo L L > 3 * pZHi
            else
              let u0Hi := min (Dhi + B.kLo) umHi
              let smul0 := max 0 (max (s2l - u0Hi) (2 * e2Lo - B.kLo))
              let poly0Hi := 3 * mulHi u0Hi u0Hi - mulLo smul0 smul0
              let polySlope := divCeil (2 * (u0Hi + uHi) + 2 * s2h) 32
              let SloPt := divFloor B.kLo 2
              let ShiPt := divCeil B.kLo 2
              let toffKlo := mulHi (W1 - W2) (min U1 ShiPt) +
                mulHi (W2 - W3) (min (U1 + U2) ShiPt) +
                mulHi W3 (if W3 ≥ 0 then ShiPt else SloPt)
              let slopeS := if SloPt ≥ U1 + U2 then W3 else if SloPt ≥ U1 then W2 else W1
              let pZKlo := ratHi 3 32 + divCeil u0Hi 16 + divCeil poly0Hi 32 + detTerm + toffKlo
              let pZKslope := ratHi 1 16 + polySlope + divCeil slopeS 2
              let baseG := 32 * mulLo L L - 3 * pZKlo
              let slopeG := 64 * mulLo L alpha - 3 * pZKslope
              let g := if slopeG ≥ 0 then baseG else baseG + mulLo slopeG (B.kHi - B.kLo)
              g > 0

def checkTree : CertTree → Box4 → Bool
  | CertTree.pruneEmpty, B => isEmptyBox (tighten1 B)
  | CertTree.pruneU, B =>
    let B := tighten1 B
    if isEmptyBox B || B.aLo < 0 || B.aHi > SCALE || B.bLo < 0 || B.bHi > SCALE ||
       B.cLo < 0 || B.cHi > SCALE || B.kLo < 0 then false
    else
      let sLo := B.aLo + B.bLo + B.cLo
      let sHi := B.aHi + B.bHi + B.cHi
      let Dlo := mulLo B.aLo B.aLo + mulLo B.bLo B.bLo + mulLo B.cLo B.cLo
      let Dhi := mulHi B.aHi B.aHi + mulHi B.bHi B.bHi + mulHi B.cHi B.cHi
      let uLo := max (Dlo + B.kLo) (divFloor (sLo * sLo) (3 * SCALE))
      let uHi := min (Dhi + B.kHi) (uMaxHi sHi)
      uLo > uHi
  | CertTree.pruneDet2 alt, B =>
    let B := tighten1 B
    if isEmptyBox B || B.aLo < 0 || B.aHi > SCALE || B.bLo < 0 || B.bHi > SCALE ||
       B.cLo < 0 || B.cHi > SCALE || B.kLo < 0 then false
    else
      let sLo := B.aLo + B.bLo + B.cLo
      let sHi := B.aHi + B.bHi + B.cHi
      let Dlo := mulLo B.aLo B.aLo + mulLo B.bLo B.bLo + mulLo B.cLo B.cLo
      let uLo := max (Dlo + B.kLo) (divFloor (sLo * sLo) (3 * SCALE))
      if !alt then
        let sm1 := max (Int.natAbs (sLo - SCALE) : Int) (Int.natAbs (sHi - SCALE) : Int)
        divCeil (mulHi sm1 sm1 + SCALE - uLo) 2 < 0
      else
        let abch := mulHi (mulHi B.aHi B.bHi) B.cHi
        mulHi (mulHi (SCALE - B.aLo) (SCALE - B.bLo)) (SCALE - B.cLo) +
          abch - divFloor B.kLo 2 < 0
  | CertTree.prunePhi1 rcWit, B =>
    let B := tighten1 B
    if isEmptyBox B || B.aLo < 0 || B.aHi > SCALE || B.bLo < 0 || B.bHi > SCALE ||
       B.cLo < 0 || B.cHi > SCALE || B.kLo < 0 then false
    else
      let sLo := B.aLo + B.bLo + B.cLo
      let sHi := B.aHi + B.bHi + B.cHi
      let Dhi := mulHi B.aHi B.aHi + mulHi B.bHi B.bHi + mulHi B.cHi B.cHi
      let uHi := min (Dhi + B.kHi) (uMaxHi sHi)
      let s2l := mulLo sLo sLo
      let discC := min (max 0 (6 * uHi - 2 * s2l)) (2 * maxSpreadHi B + 6 * B.kHi)
      if rcWit < 0 || rcWit * rcWit < discC * SCALE then false
      else
        let Cmax := min SCALE (divCeil (sHi + rcWit) 3)
        3 * Cmax < sLo
  | CertTree.leaf lMode detMode kLin toffPerm dlWit rcWit, B =>
    checkLeaf (tighten1 B) lMode detMode kLin toffPerm dlWit rcWit
  | CertTree.split dim mid l r, B =>
    let B' := tighten1 B
    checkTree l (splitLeft B' dim mid) && checkTree r (splitRight B' dim mid)

/-! ## Section 4: Soundness Proofs for All Q20 Primitives -/

lemma q2PtHi_sound {R : Int} (h0 : 0 ≤ R) (h1 : R ≤ SCALE) :
    q2 (toR R) ≤ toR (q2PtHi R) := by
  unfold q2PtHi
  by_cases hR0 : R = 0
  · subst hR0; simp [q2, toR_zero]
  · by_cases hRS : R = SCALE
    · subst hRS
      have hcond : (SCALE ≤ 0 || SCALE ≥ SCALE) = true := by decide
      rw [hcond, if_pos rfl]
      unfold q2; rw [toR_scale, toR_zero]; norm_num
    · have hlt0 : ¬(R ≤ 0) := by omega
      have hltS : ¬(R ≥ SCALE) := by omega
      have hcond : (R ≤ 0 || R ≥ SCALE) = false := by simp [hlt0, hltS]
      rw [hcond, if_neg (by decide)]
      split_ifs with h13 h38 h12
      · have hr13 : toR R ≤ 1 / 3 := by
          unfold toR; rw [div_le_div_iff₀ scale_pos_R (by norm_num)]
          have : ((3 * R : Int) : ℝ) ≤ (SCALE : ℝ) := by exact_mod_cast h13
          push_cast at this ⊢; linarith
        unfold q2; rw [if_pos hr13]
        have h := toR_le_divCeil_mul (a := R) (b := R) (d := 3) (by decide)
        have hsq : toR R * toR R / (3 : ℝ) = (toR R) ^ 2 / 3 := by ring
        linarith
      · have hr13 : ¬(toR R ≤ 1 / 3) := by
          unfold toR; push Not; rw [div_lt_div_iff₀ (by norm_num) scale_pos_R]
          have : (SCALE : ℝ) < ((3 * R : Int) : ℝ) := by exact_mod_cast (show SCALE < 3 * R by omega)
          push_cast at this ⊢; linarith
        have hr38 : toR R ≤ 3 / 8 := by
          unfold toR; rw [div_le_div_iff₀ scale_pos_R (by norm_num)]
          have : ((8 * R : Int) : ℝ) ≤ ((3 * SCALE : Int) : ℝ) := by exact_mod_cast h38
          push_cast at this ⊢; linarith
        unfold q2; rw [if_neg hr13, if_pos hr38]
        have h := toR_le_divCeil (n := 57 * R + 13 * SCALE) (d := 864) (by decide)
        rw [toR_add, toR_mul_int, toR_mul_int, toR_scale] at h
        norm_num at h ⊢; linarith
      · have hr13 : ¬(toR R ≤ 1 / 3) := by
          unfold toR; push Not; rw [div_lt_div_iff₀ (by norm_num) scale_pos_R]
          have : (SCALE : ℝ) < ((3 * R : Int) : ℝ) := by exact_mod_cast (show SCALE < 3 * R by omega)
          push_cast at this ⊢; linarith
        have hr38 : ¬(toR R ≤ 3 / 8) := by
          unfold toR; push Not; rw [div_lt_div_iff₀ (by norm_num) scale_pos_R]
          have : ((3 * SCALE : Int) : ℝ) < ((8 * R : Int) : ℝ) := by exact_mod_cast (show 3 * SCALE < 8 * R by omega)
          push_cast at this ⊢; linarith
        have hr12 : toR R ≤ 1 / 2 := by
          unfold toR; rw [div_le_div_iff₀ scale_pos_R (by norm_num)]
          have : ((2 * R : Int) : ℝ) ≤ (SCALE : ℝ) := by exact_mod_cast h12
          push_cast at this ⊢; linarith
        unfold q2; rw [if_neg hr13, if_neg hr38, if_pos hr12]
        have h := toR_le_divCeil (n := 314 * R - 49 * SCALE) (d := 1728) (by decide)
        rw [toR_sub, toR_mul_int, toR_mul_int, toR_scale] at h
        norm_num at h ⊢; linarith
      · have hr13 : ¬(toR R ≤ 1 / 3) := by
          unfold toR; push Not; rw [div_lt_div_iff₀ (by norm_num) scale_pos_R]
          have : (SCALE : ℝ) < ((3 * R : Int) : ℝ) := by exact_mod_cast (show SCALE < 3 * R by omega)
          push_cast at this ⊢; linarith
        have hr38 : ¬(toR R ≤ 3 / 8) := by
          unfold toR; push Not; rw [div_lt_div_iff₀ (by norm_num) scale_pos_R]
          have : ((3 * SCALE : Int) : ℝ) < ((8 * R : Int) : ℝ) := by exact_mod_cast (show 3 * SCALE < 8 * R by omega)
          push_cast at this ⊢; linarith
        have hr12 : ¬(toR R ≤ 1 / 2) := by
          unfold toR; push Not; rw [div_lt_div_iff₀ (by norm_num) scale_pos_R]
          have : (SCALE : ℝ) < ((2 * R : Int) : ℝ) := by exact_mod_cast (show SCALE < 2 * R by omega)
          push_cast at this ⊢; linarith
        unfold q2; rw [if_neg hr13, if_neg hr38, if_neg hr12]
        dsimp only
        have h := toR_le_divCeil_mul (a := SCALE - R) (b := SCALE - R) (d := 4) (by decide)
        rw [toR_sub, toR_scale] at h
        have hsq : (1 - toR R) * (1 - toR R) / (4 : ℝ) = (1 - toR R) ^ 2 / 4 := by ring
        linarith

lemma q2IvHi_sound {lo hi : Int} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hlo : toR lo ≤ x) (hhi : x ≤ toR hi) :
    q2 x ≤ toR (q2IvHi lo hi) := by
  unfold q2IvHi
  set l := max 0 lo
  set h := min SCALE hi
  have hl0 : 0 ≤ l := le_max_left 0 lo
  have hhS : h ≤ SCALE := min_le_left SCALE hi
  have hlx : toR l ≤ x := by rw [toR_max, toR_zero]; exact max_le hx0 hlo
  have hxh : x ≤ toR h := by rw [toR_min, toR_scale]; exact le_min hx1 hhi
  have hlh : l ≤ h := by
    by_contra hgt; push Not at hgt; linarith [toR_lt_toR hgt]
  rw [if_neg (by omega : ¬(l > h))]
  split_ifs with hh2 hl2
  · have hhR : toR h ≤ 1 / 2 := (toR_le_toR hh2).trans (by rw [toR_half])
    exact (q2_mono_left hx0 hxh hhR).trans (q2PtHi_sound (hl0.trans hlh) hhS)
  · have hlR : 1 / 2 ≤ toR l := by rw [← toR_half]; exact toR_le_toR hl2
    exact (q2_anti_right hlR hlx hx1).trans (q2PtHi_sound hl0 (hlh.trans hhS))
  · have h65 : toR 65536 = 1 / 16 := by unfold toR; norm_num [SCALE]
    rw [h65]; exact q2_le_inv16 hx0 hx1

lemma psi0Lo_sound {R : Int} (h0 : 0 ≤ R) (h1 : R ≤ SCALE) :
    toR (psi0Lo R) ≤ psi0 (toR R) := by
  unfold psi0Lo
  by_cases hR0 : R = 0
  · subst hR0; simp [psi0, q2, toR_zero]
  · rw [if_neg (by omega : ¬(R ≤ 0))]
    split_ifs with h13
    · have hr13 : toR R ≤ 1 / 3 := by
        unfold toR; rw [div_le_div_iff₀ scale_pos_R (by norm_num)]
        have : (3 * R : ℝ) ≤ (SCALE : ℝ) := by exact_mod_cast h13
        linarith
      have hpsi : psi0 (toR R) = (toR R) ^ 2 / 32 := by
        unfold psi0 q2; rw [if_pos hr13]; ring
      rw [hpsi]
      have h := toR_divFloor_mul_le (a := R) (b := R) (d := 32) (by decide)
      have : toR R * toR R / (32 : ℝ) = (toR R) ^ 2 / 32 := by ring
      linarith
    · rw [toR_sub]
      have h1' := toR_divFloor_le (n := 5 * mulLo R R) (d := 32) (by decide)
      rw [toR_mul_int] at h1'
      have hm := toR_mulLo_le R R
      have h2' := toR_le_divCeil (n := 3 * q2PtHi R) (d := 8) (by decide)
      rw [toR_mul_int] at h2'
      have hq := q2PtHi_sound h0 h1
      unfold psi0
      norm_num at h1' h2' ⊢
      nlinarith

lemma psi1PtLo_sound {R : Int} (h0 : 0 ≤ R) (h1 : R ≤ SCALE) :
    toR (psi1PtLo R) ≤ psi1 (toR R) := by
  unfold psi1PtLo psi1
  rw [toR_sub, toR_neg]
  have h1' := toR_le_divCeil (n := mulHi R R) (d := 16) (by decide)
  have hm := toR_le_mulHi R R
  have h2' := toR_le_divCeil (n := 3 * q2PtHi R) (d := 8) (by decide)
  rw [toR_mul_int] at h2'
  have hq := q2PtHi_sound h0 h1
  norm_num at h1' h2' ⊢
  nlinarith

lemma psi1IvLo_sound {lo hi : Int} {x : ℝ} (h0 : 0 ≤ lo) (h1 : hi ≤ SCALE)
    (hlo : toR lo ≤ x) (hhi : x ≤ toR hi) :
    toR (psi1IvLo lo hi) ≤ psi1 x := by
  have hlh : lo ≤ hi := by
    by_contra hgt; push Not at hgt; linarith [toR_lt_toR hgt]
  have hlo0 : 0 ≤ toR lo := by rw [← toR_zero]; exact toR_le_toR h0
  have hhi1 : toR hi ≤ 1 := by rw [← toR_scale]; exact toR_le_toR h1
  have hge := psi1_iv_ge hlo0 hhi1 hlo hhi
  have hp_lo := psi1PtLo_sound h0 (hlh.trans h1)
  have hp_hi := psi1PtLo_sound (h0.trans hlh) h1
  unfold psi1IvLo
  split_ifs with hmid
  · have hmidR : toR lo ≤ 1 / 2 ∧ 1 / 2 ≤ toR hi := by
      rw [← toR_half]
      have hmid' : lo ≤ HALF ∧ HALF ≤ hi := by simpa using hmid
      exact ⟨toR_le_toR hmid'.1, toR_le_toR hmid'.2⟩
    rw [if_pos hmidR] at hge
    rw [toR_min, toR_min]
    have hrat : toR (ratLo (-5) 128) ≤ -5 / 128 := by
      have := toR_ratLo_le (p := -5) (q := 128) (by decide); norm_num at this; linarith
    exact le_trans (min_le_min (min_le_min hp_lo hp_hi) hrat) hge
  · rw [toR_min]
    by_cases hmidR : toR lo ≤ 1 / 2 ∧ 1 / 2 ≤ toR hi
    · exfalso
      have h1' : lo ≤ HALF := by
        by_contra hgt; push Not at hgt
        have := toR_lt_toR hgt; rw [toR_half] at this; linarith
      have h2' : HALF ≤ hi := by
        by_contra hgt; push Not at hgt
        have := toR_lt_toR hgt; rw [toR_half] at this; linarith
      simp [h1', h2'] at hmid
    · rw [if_neg hmidR] at hge
      have hmin : min (psi1 (toR lo)) (psi1 (toR hi)) ≤
          min (min (psi1 (toR lo)) (psi1 (toR hi))) (psi1 (toR lo)) :=
        le_min le_rfl (min_le_left _ _)
      exact (min_le_min hp_lo hp_hi).trans (hmin.trans hge)

lemma psi3PtLo_sound {R : Int} (h0 : 0 ≤ R) (h1 : R ≤ SCALE) :
    toR (psi3PtLo R) ≤ psi3 (toR R) := by
  unfold psi3PtLo
  by_cases hR0 : R = 0
  · subst hR0; simp [psi3, q2, toR_zero]
  · rw [if_neg (by omega : ¬(R ≤ 0))]
    split_ifs with h13
    · have hr13 : toR R ≤ 1 / 3 := by
        unfold toR; rw [div_le_div_iff₀ scale_pos_R (by norm_num)]
        have : (3 * R : ℝ) ≤ (SCALE : ℝ) := by exact_mod_cast h13
        linarith
      have hpsi : psi3 (toR R) = -((toR R) ^ 2 / 16) := by
        unfold psi3 q2; rw [if_pos hr13]; ring
      rw [hpsi, toR_neg]
      have h := toR_le_divCeil_mul (a := R) (b := R) (d := 16) (by decide)
      have : toR R * toR R / (16 : ℝ) = (toR R) ^ 2 / 16 := by ring
      linarith
    · rw [toR_sub]
      have h1' := toR_divFloor_le (n := mulLo R R) (d := 16) (by decide)
      have hm := toR_mulLo_le R R
      have h2' := toR_le_divCeil (n := 3 * q2PtHi R) (d := 8) (by decide)
      rw [toR_mul_int] at h2'
      have hq := q2PtHi_sound h0 h1
      unfold psi3
      norm_num at h1' h2' ⊢
      nlinarith

lemma psi3IvLo_sound {lo hi : Int} {x : ℝ} (h0 : 0 ≤ lo) (h1 : hi ≤ SCALE)
    (hlo : toR lo ≤ x) (hhi : x ≤ toR hi) :
    toR (psi3IvLo lo hi) ≤ psi3 x := by
  have hlh : lo ≤ hi := by
    by_contra hgt; push Not at hgt; linarith [toR_lt_toR hgt]
  have hlo0 : 0 ≤ toR lo := by rw [← toR_zero]; exact toR_le_toR h0
  have hhi1 : toR hi ≤ 1 := by rw [← toR_scale]; exact toR_le_toR h1
  have hge := psi3_iv_ge hlo0 hhi1 hlo hhi
  have hp_lo := psi3PtLo_sound h0 (hlh.trans h1)
  have hp_hi := psi3PtLo_sound (h0.trans hlh) h1
  have hT3_lo : toR T3_LO < 1 / 3 := by unfold toR; norm_num [T3_LO, SCALE]
  have hT3_hi : 1 / 3 < toR T3_HI := by unfold toR; norm_num [T3_HI, SCALE]
  have hrat144 : toR (ratLo (-1) 144) ≤ -1 / 144 := by
    have := toR_ratLo_le (p := -1) (q := 144) (by decide); norm_num at this; linarith
  have hrat128 : toR (ratLo (-1) 128) ≤ -1 / 128 := by
    have := toR_ratLo_le (p := -1) (q := 128) (by decide); norm_num at this; linarith
  have hle0 : toR (psi3IvLo lo hi) ≤ psi3 (toR lo) := by
    unfold psi3IvLo
    split_ifs <;> simp only [toR_min] <;>
      linarith [min_le_left (toR (psi3PtLo lo)) (toR (psi3PtLo hi)),
        min_le_left (min (toR (psi3PtLo lo)) (toR (psi3PtLo hi))) (toR (ratLo (-1) 144)),
        min_le_left (min (min (toR (psi3PtLo lo)) (toR (psi3PtLo hi))) (toR (ratLo (-1) 144))) (toR (ratLo (-1) 128)),
        min_le_left (min (toR (psi3PtLo lo)) (toR (psi3PtLo hi))) (toR (ratLo (-1) 128))]
  have hle1 : toR (psi3IvLo lo hi) ≤ psi3 (toR hi) := by
    unfold psi3IvLo
    split_ifs <;> simp only [toR_min] <;>
      linarith [min_le_right (toR (psi3PtLo lo)) (toR (psi3PtLo hi)),
        min_le_left (min (toR (psi3PtLo lo)) (toR (psi3PtLo hi))) (toR (ratLo (-1) 144)),
        min_le_left (min (min (toR (psi3PtLo lo)) (toR (psi3PtLo hi))) (toR (ratLo (-1) 144))) (toR (ratLo (-1) 128)),
        min_le_left (min (toR (psi3PtLo lo)) (toR (psi3PtLo hi))) (toR (ratLo (-1) 128))]
  have hle2 : toR lo ≤ 1 / 3 ∧ 1 / 3 ≤ toR hi → toR (psi3IvLo lo hi) ≤ -1 / 144 := by
    intro ⟨ha, hb⟩
    have hc1 : lo ≤ T3_HI := by by_contra hgt; push Not at hgt; linarith [toR_lt_toR hgt]
    have hc2 : T3_LO ≤ hi := by by_contra hgt; push Not at hgt; linarith [toR_lt_toR hgt]
    unfold psi3IvLo
    have hcond : (lo ≤ T3_HI && T3_LO ≤ hi) = true := by simp [hc1, hc2]
    rw [hcond]; simp only [ite_true]
    split_ifs <;> simp only [toR_min]
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans hrat144
    · exact (min_le_right _ _).trans hrat144
  have hle3 : toR lo ≤ 1 / 2 ∧ 1 / 2 ≤ toR hi → toR (psi3IvLo lo hi) ≤ -1 / 128 := by
    intro ⟨ha, hb⟩
    have hc1 : lo ≤ HALF := by
      by_contra hgt; push Not at hgt; have := toR_lt_toR hgt; rw [toR_half] at this; linarith
    have hc2 : HALF ≤ hi := by
      by_contra hgt; push Not at hgt; have := toR_lt_toR hgt; rw [toR_half] at this; linarith
    unfold psi3IvLo
    have hcond : (lo ≤ HALF && HALF ≤ hi) = true := by simp [hc1, hc2]
    rw [hcond]; simp only [ite_true, toR_min]
    exact (min_le_right _ _).trans hrat128
  refine le_trans ?_ hge
  apply le_min (le_min hle0 hle1)
  apply le_min
  · split_ifs with hc
    · exact hle2 hc
    · exact hle0
  · split_ifs with hc
    · exact hle3 hc
    · exact hle0

lemma uMaxHi_sound {s : Int} {sv : ℝ} (hs0 : 0 ≤ sv) (hs : sv ≤ toR s) :
    uMax sv ≤ toR (uMaxHi s) := by
  have hmono := uMax_mono hs0 hs
  refine hmono.trans ?_
  unfold uMaxHi
  split_ifs with h1 h2
  · have hs1 : toR s ≤ 1 := by rw [← toR_scale]; exact toR_le_toR h1
    unfold uMax; rw [if_pos hs1]
    have h := toR_le_mulHi s s; nlinarith
  · have hs1 : ¬(toR s ≤ 1) := by
      push Not; rw [← toR_scale]; exact toR_lt_toR (by omega)
    have hs2 : toR s ≤ 2 := by
      have := toR_le_toR h2; rw [toR_mul_int, toR_scale] at this; norm_num at this; linarith
    unfold uMax; rw [if_neg hs1, if_pos hs2]
    dsimp only; rw [toR_add, toR_scale]
    have h := toR_le_mulHi (s - SCALE) (s - SCALE)
    rw [toR_sub, toR_scale] at h; nlinarith
  · have hs1 : ¬(toR s ≤ 1) := by
      push Not; rw [← toR_scale]; exact toR_lt_toR (by omega)
    have hs2 : ¬(toR s ≤ 2) := by
      push Not
      have := toR_lt_toR (show 2 * SCALE < s by omega)
      rw [toR_mul_int, toR_scale] at this; norm_num at this; linarith
    unfold uMax; rw [if_neg hs1, if_neg hs2]
    dsimp only; rw [toR_add, toR_mul_int, toR_scale]
    have h := toR_le_mulHi (s - 2 * SCALE) (s - 2 * SCALE)
    rw [toR_sub, toR_mul_int, toR_scale] at h
    norm_num at h ⊢; nlinarith

lemma maxSpreadHi_sound {B : Box4} {a b c : ℝ}
    (ha1 : toR B.aLo ≤ a) (ha2 : a ≤ toR B.aHi)
    (hb1 : toR B.bLo ≤ b) (hb2 : b ≤ toR B.bHi)
    (hc1 : toR B.cLo ≤ c) (hc2 : c ≤ toR B.cHi) :
    (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2 ≤ toR (maxSpreadHi B) := by
  let f (x y z : ℝ) : ℝ := (x - y) ^ 2 + (x - z) ^ 2 + (y - z) ^ 2
  have h1d : ∀ (lo hi x y z : ℝ), lo ≤ x → x ≤ hi →
      f x y z ≤ max (f lo y z) (f hi y z) := by
    intro lo hi x y z hx1 hx2
    by_cases heq : lo = hi
    · have : x = lo := by linarith
      rw [this, heq, max_self]
    · have hpos : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne (hx1.trans hx2) heq)
      let t := (x - lo) / (hi - lo)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hx : x = (1 - t) * lo + t * hi := by dsimp only [t]; field_simp [hpos.ne']; ring
      have hconv : f x y z ≤ (1 - t) * f lo y z + t * f hi y z := by
        rw [hx]
        have hid : ((1 - t) * f lo y z + t * f hi y z) - f ((1 - t) * lo + t * hi) y z =
            2 * t * (1 - t) * (lo - hi) ^ 2 := by dsimp only [f]; ring
        have hnn : 0 ≤ 2 * t * (1 - t) * (lo - hi) ^ 2 := by
          have : 0 ≤ 1 - t := by linarith
          positivity
        linarith
      rcases le_total (f lo y z) (f hi y z) with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
  have hsym_xy : ∀ x y z : ℝ, f x y z = f y x z := fun x y z => by dsimp only [f]; ring
  have hsym_xz : ∀ x y z : ℝ, f x y z = f z y x := fun x y z => by dsimp only [f]; ring
  have hcorner : ∀ (av bv cv : Int), f (toR av) (toR bv) (toR cv) ≤ toR (spreadCorner av bv cv) := by
    intro av bv cv
    unfold spreadCorner
    rw [toR_add, toR_add]
    have h1 := toR_le_mulHi (av - bv) (av - bv)
    have h2 := toR_le_mulHi (av - cv) (av - cv)
    have h3 := toR_le_mulHi (bv - cv) (bv - cv)
    rw [toR_sub] at h1 h2 h3
    dsimp only [f]; nlinarith
  have step_a := h1d (toR B.aLo) (toR B.aHi) a b c ha1 ha2
  have step_b : ∀ av : Int, f (toR av) b c ≤
      max (f (toR av) (toR B.bLo) c) (f (toR av) (toR B.bHi) c) := fun av => by
    rw [hsym_xy (toR av) b c, hsym_xy (toR av) (toR B.bLo) c, hsym_xy (toR av) (toR B.bHi) c]
    exact h1d (toR B.bLo) (toR B.bHi) b (toR av) c hb1 hb2
  have step_c : ∀ av bv : Int, f (toR av) (toR bv) c ≤
      max (toR (spreadCorner av bv B.cLo)) (toR (spreadCorner av bv B.cHi)) := fun av bv => by
    have h1 : f (toR av) (toR bv) c ≤
        max (f (toR av) (toR bv) (toR B.cLo)) (f (toR av) (toR bv) (toR B.cHi)) := by
      rw [hsym_xz (toR av) (toR bv) c, hsym_xz (toR av) (toR bv) (toR B.cLo),
        hsym_xz (toR av) (toR bv) (toR B.cHi)]
      exact h1d (toR B.cLo) (toR B.cHi) c (toR bv) (toR av) hc1 hc2
    exact h1.trans (max_le_max (hcorner av bv B.cLo) (hcorner av bv B.cHi))
  have step_bc : ∀ av : Int, f (toR av) b c ≤
      max (max (toR (spreadCorner av B.bLo B.cLo)) (toR (spreadCorner av B.bLo B.cHi)))
          (max (toR (spreadCorner av B.bHi B.cLo)) (toR (spreadCorner av B.bHi B.cHi))) := fun av =>
    (step_b av).trans (max_le_max (step_c av B.bLo) (step_c av B.bHi))
  unfold maxSpreadHi
  simp only [toR_max]
  exact step_a.trans (max_le_max (step_bc B.aLo) (step_bc B.aHi))

lemma phi1Pair_ge_acc (slo shi Cmax pLo pHi pq qLo qHi qq acc : Int) :
    acc ≤ phi1Pair slo shi Cmax pLo pHi pq qLo qHi qq acc := by
  unfold phi1Pair; dsimp only
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma phi1Pair_sound {slo shi Cmax pLo pHi pq qLo qHi qq acc : Int}
    {s p q : ℝ} (hC1 : Cmax ≤ SCALE)
    (hs1 : toR slo ≤ s) (hs2 : s ≤ toR shi)
    (hp1 : toR pLo ≤ p) (hp2 : p ≤ toR pHi) (hpq : q2 p ≤ toR pq)
    (hq1 : toR qLo ≤ q) (hq2 : q ≤ toR qHi) (hqq : q2 q ≤ toR qq)
    (hz0 : 0 ≤ s - p - q) (hzC : s - p - q ≤ toR Cmax) :
    q2 p + q2 q + q2 (s - p - q) ≤ toR (phi1Pair slo shi Cmax pLo pHi pq qLo qHi qq acc) := by
  unfold phi1Pair
  set il := max 0 (slo - pHi - qHi)
  set ih := min Cmax (shi - pLo - qLo)
  have hil : toR il ≤ s - p - q := by
    rw [toR_max, toR_zero, toR_sub, toR_sub]; exact max_le hz0 (by linarith)
  have hih : s - p - q ≤ toR ih := by
    rw [toR_min, toR_sub, toR_sub]; exact le_min hzC (by linarith)
  have hilh : il ≤ ih := by
    by_contra hgt; push Not at hgt; linarith [toR_lt_toR hgt]
  rw [if_pos hilh]
  have hz1 : s - p - q ≤ 1 := hzC.trans (by rw [← toR_scale]; exact toR_le_toR hC1)
  have hqz := q2IvHi_sound hz0 hz1 hil hih
  have hmax := toR_le_toR (le_max_right acc (pq + qq + q2IvHi il ih))
  rw [toR_add, toR_add] at hmax
  linarith

lemma phi1RangeHi_sound {slo shi Cmax : Int} {x0 x1 x2 : ℝ}
    (hC0 : 0 ≤ Cmax) (hC1 : Cmax ≤ SCALE)
    (hs1 : toR slo ≤ x0 + x1 + x2) (hs2 : x0 + x1 + x2 ≤ toR shi)
    (hx0a : 0 ≤ x0) (hx0b : x0 ≤ toR Cmax)
    (hx1a : 0 ≤ x1) (hx1b : x1 ≤ toR Cmax)
    (hx2a : 0 ≤ x2) (hx2b : x2 ≤ toR Cmax) :
    0 ≤ phi1RangeHi slo shi Cmax ∧
    q2 x0 + q2 x1 + q2 x2 ≤ toR (phi1RangeHi slo shi Cmax) := by
  have h3C : ¬(3 * Cmax < slo) := by
    intro hlt
    have h1 := toR_lt_toR hlt
    rw [toR_mul_int] at h1; norm_num at h1; linarith
  have hCmR0 : 0 ≤ toR Cmax := by rw [← toR_zero]; exact toR_le_toR hC0
  have hCmR1 : toR Cmax ≤ 1 := by rw [← toR_scale]; exact toR_le_toR hC1
  obtain ⟨p, q, hp, hq, hz0, hzC, hsum⟩ :=
    Phi1_vertex_bound hCmR0 hCmR1 hx0a hx0b hx1a hx1b hx2a hx2b
  have hT3_lo : toR T3_LO ≤ 1 / 3 := by unfold toR; norm_num [T3_LO, SCALE]
  have hT3_hi : 1 / 3 ≤ toR T3_HI := by unfold toR; norm_num [T3_HI, SCALE]
  have hq_13 : q2 (1 / 3) ≤ toR (ratHi 1 27) := by
    rw [q2_at_third]; have := toR_le_ratHi (p := 1) (q := 27) (by decide); norm_num at this; exact this
  have hq_12 : q2 (1 / 2) ≤ toR 65536 := by
    rw [q2_at_half]; unfold toR; norm_num [SCALE]
  have hq_0 : q2 0 ≤ toR 0 := by simp [q2, toR_zero]
  have hq_C : q2 (toR Cmax) ≤ toR (q2PtHi Cmax) := q2PtHi_sound hC0 hC1
  have hstep : q2 p + q2 q + q2 (x0 + x1 + x2 - p - q) ≤ toR (phi1RangeHi slo shi Cmax) := by
    unfold phi1RangeHi
    have hcond : (Cmax < 0 || 3 * Cmax < slo) = false := by
      simp [show ¬(Cmax < 0) by omega, h3C]
    rw [hcond, if_neg (by decide)]
    let has1 := T3_LO ≤ Cmax
    let has2 := HALF ≤ Cmax
    let has3 := 0 < Cmax
    let b1Hi := min Cmax T3_HI
    let q1 := ratHi 1 27
    let q3 := q2PtHi Cmax
    let acc0 := phi1Pair slo shi Cmax 0 0 0 0 0 0 (-1)
    let acc1 := if has1 then phi1Pair slo shi Cmax 0 0 0 T3_LO b1Hi q1 acc0 else acc0
    let acc2 := if has2 then phi1Pair slo shi Cmax 0 0 0 HALF HALF 65536 acc1 else acc1
    let acc3 := if has3 then phi1Pair slo shi Cmax 0 0 0 Cmax Cmax q3 acc2 else acc2
    let acc4 := if has1 then phi1Pair slo shi Cmax T3_LO b1Hi q1 T3_LO b1Hi q1 acc3 else acc3
    let acc5 := if has1 && has2 then phi1Pair slo shi Cmax T3_LO b1Hi q1 HALF HALF 65536 acc4 else acc4
    let acc6 := if has1 && has3 then phi1Pair slo shi Cmax T3_LO b1Hi q1 Cmax Cmax q3 acc5 else acc5
    let acc7 := if has2 then phi1Pair slo shi Cmax HALF HALF 65536 HALF HALF 65536 acc6 else acc6
    let acc8 := if has2 && has3 then phi1Pair slo shi Cmax HALF HALF 65536 Cmax Cmax q3 acc7 else acc7
    let acc9 := if has3 then phi1Pair slo shi Cmax Cmax Cmax q3 Cmax Cmax q3 acc8 else acc8
    change q2 p + q2 q + q2 (x0 + x1 + x2 - p - q) ≤ toR acc9
    have hif_ge : ∀ {P : Prop} [Decidable P] (pLo pHi pq qLo qHi qq acc : Int),
        acc ≤ (if P then phi1Pair slo shi Cmax pLo pHi pq qLo qHi qq acc else acc) := by
      intro P _ pLo pHi pq qLo qHi qq acc
      split_ifs <;> simp [phi1Pair_ge_acc]
    have h01 : acc0 ≤ acc1 := hif_ge (P := has1) 0 0 0 T3_LO b1Hi q1 acc0
    have h12 : acc1 ≤ acc2 := hif_ge (P := has2) 0 0 0 HALF HALF 65536 acc1
    have h23 : acc2 ≤ acc3 := hif_ge (P := has3) 0 0 0 Cmax Cmax q3 acc2
    have h34 : acc3 ≤ acc4 := hif_ge (P := has1) T3_LO b1Hi q1 T3_LO b1Hi q1 acc3
    have h45 : acc4 ≤ acc5 := hif_ge (P := (has1 && has2) = true) T3_LO b1Hi q1 HALF HALF 65536 acc4
    have h56 : acc5 ≤ acc6 := hif_ge (P := (has1 && has3) = true) T3_LO b1Hi q1 Cmax Cmax q3 acc5
    have h67 : acc6 ≤ acc7 := hif_ge (P := has2) HALF HALF 65536 HALF HALF 65536 acc6
    have h78 : acc7 ≤ acc8 := hif_ge (P := (has2 && has3) = true) HALF HALF 65536 Cmax Cmax q3 acc7
    have h89 : acc8 ≤ acc9 := hif_ge (P := has3) Cmax Cmax q3 Cmax Cmax q3 acc8
    have htag : ∀ r : ℝ,
        (r = 0 ∨ (r = 1 / 3 ∧ 1 / 3 ≤ toR Cmax) ∨ (r = 1 / 2 ∧ 1 / 2 ≤ toR Cmax) ∨ r = toR Cmax) →
        (r = 0) ∨
        (T3_LO ≤ Cmax ∧ toR T3_LO ≤ r ∧ r ≤ toR b1Hi ∧ q2 r ≤ toR q1) ∨
        (HALF ≤ Cmax ∧ toR HALF ≤ r ∧ r ≤ toR HALF ∧ q2 r ≤ toR 65536) ∨
        (0 < Cmax ∧ toR Cmax ≤ r ∧ r ≤ toR Cmax ∧ q2 r ≤ toR q3) := by
      intro r hr
      rcases hr with rfl | ⟨rfl, h13C⟩ | ⟨rfl, h12C⟩ | rfl
      · exact Or.inl rfl
      · right; left
        have hT3C : T3_LO ≤ Cmax := by by_contra hgt; push Not at hgt; linarith [toR_lt_toR hgt]
        refine ⟨hT3C, hT3_lo, ?_, hq_13⟩
        dsimp only [b1Hi]; rw [toR_min]; exact le_min h13C hT3_hi
      · right; right; left
        have hHC : HALF ≤ Cmax := by
          by_contra hgt; push Not at hgt
          have := toR_lt_toR hgt; rw [toR_half] at this; linarith
        exact ⟨hHC, by rw [toR_half], by rw [toR_half], hq_12⟩
      · by_cases hCz : Cmax = 0
        · left; rw [hCz, toR_zero]
        · right; right; right; exact ⟨by omega, le_rfl, le_rfl, hq_C⟩
    have hsym : ∀ a b : ℝ, q2 a + q2 b + q2 (x0 + x1 + x2 - a - b) =
        q2 b + q2 a + q2 (x0 + x1 + x2 - b - a) := fun a b => by
      have : x0 + x1 + x2 - a - b = x0 + x1 + x2 - b - a := by ring
      rw [this]; ring
    rcases htag p hp with rfl | ⟨h1, hp1a, hp1b, hp1q⟩ | ⟨h2, hp2a, hp2b, hp2q⟩ | ⟨h3, hp3a, hp3b, hp3q⟩ <;>
    rcases htag q hq with rfl | ⟨k1, hq1a, hq1b, hq1q⟩ | ⟨k2, hq2a, hq2b, hq2q⟩ | ⟨k3, hq3a, hq3b, hq3q⟩
    · have h0 := phi1Pair_sound hC1 hs1 hs2 (by rw [toR_zero]) (by rw [toR_zero]) hq_0
        (by rw [toR_zero]) (by rw [toR_zero]) hq_0 hz0 hzC (acc := -1)
      exact h0.trans (toR_le_toR (by omega))
    · have h0 := phi1Pair_sound hC1 hs1 hs2 (by rw [toR_zero]) (by rw [toR_zero]) hq_0
        hq1a hq1b hq1q hz0 hzC (acc := acc0)
      have heq : acc1 = phi1Pair slo shi Cmax 0 0 0 T3_LO b1Hi q1 acc0 := by simp [acc1, has1, k1]
      rw [← heq] at h0; exact h0.trans (toR_le_toR (by omega))
    · have h0 := phi1Pair_sound hC1 hs1 hs2 (by rw [toR_zero]) (by rw [toR_zero]) hq_0
        hq2a hq2b hq2q hz0 hzC (acc := acc1)
      have heq : acc2 = phi1Pair slo shi Cmax 0 0 0 HALF HALF 65536 acc1 := by simp [acc2, has2, k2]
      rw [← heq] at h0; exact h0.trans (toR_le_toR (by omega))
    · have h0 := phi1Pair_sound hC1 hs1 hs2 (by rw [toR_zero]) (by rw [toR_zero]) hq_0
        hq3a hq3b hq3q hz0 hzC (acc := acc2)
      have heq : acc3 = phi1Pair slo shi Cmax 0 0 0 Cmax Cmax q3 acc2 := by simp [acc3, has3, k3]
      rw [← heq] at h0; exact h0.trans (toR_le_toR (by omega))
    · rw [hsym]
      have h0 := phi1Pair_sound hC1 hs1 hs2 (by rw [toR_zero]) (by rw [toR_zero]) hq_0
        hp1a hp1b hp1q (by linarith) (by linarith) (acc := acc0)
      have heq : acc1 = phi1Pair slo shi Cmax 0 0 0 T3_LO b1Hi q1 acc0 := by simp [acc1, has1, h1]
      rw [← heq] at h0; exact h0.trans (toR_le_toR (by omega))
    · have h0 := phi1Pair_sound hC1 hs1 hs2 hp1a hp1b hp1q hq1a hq1b hq1q hz0 hzC (acc := acc3)
      have heq : acc4 = phi1Pair slo shi Cmax T3_LO b1Hi q1 T3_LO b1Hi q1 acc3 := by simp [acc4, has1, h1]
      rw [← heq] at h0; exact h0.trans (toR_le_toR (by omega))
    · have h0 := phi1Pair_sound hC1 hs1 hs2 hp1a hp1b hp1q hq2a hq2b hq2q hz0 hzC (acc := acc4)
      have heq : acc5 = phi1Pair slo shi Cmax T3_LO b1Hi q1 HALF HALF 65536 acc4 := by
        simp [acc5, has1, has2, h1, k2]
      rw [← heq] at h0; exact h0.trans (toR_le_toR (by omega))
    · have h0 := phi1Pair_sound hC1 hs1 hs2 hp1a hp1b hp1q hq3a hq3b hq3q hz0 hzC (acc := acc5)
      have heq : acc6 = phi1Pair slo shi Cmax T3_LO b1Hi q1 Cmax Cmax q3 acc5 := by
        simp [acc6, has1, has3, h1, k3]
      rw [← heq] at h0; exact h0.trans (toR_le_toR (by omega))
    · rw [hsym]
      have h0 := phi1Pair_sound hC1 hs1 hs2 (by rw [toR_zero]) (by rw [toR_zero]) hq_0
        hp2a hp2b hp2q (by linarith) (by linarith) (acc := acc1)
      have heq : acc2 = phi1Pair slo shi Cmax 0 0 0 HALF HALF 65536 acc1 := by simp [acc2, has2, h2]
      rw [← heq] at h0; exact h0.trans (toR_le_toR (by omega))
    · rw [hsym]
      have h0 := phi1Pair_sound hC1 hs1 hs2 hq1a hq1b hq1q hp2a hp2b hp2q
        (by linarith) (by linarith) (acc := acc4)
      have heq : acc5 = phi1Pair slo shi Cmax T3_LO b1Hi q1 HALF HALF 65536 acc4 := by
        simp [acc5, has1, has2, k1, h2]
      rw [← heq] at h0; exact h0.trans (toR_le_toR (by omega))
    · have h0 := phi1Pair_sound hC1 hs1 hs2 hp2a hp2b hp2q hq2a hq2b hq2q hz0 hzC (acc := acc6)
      have heq : acc7 = phi1Pair slo shi Cmax HALF HALF 65536 HALF HALF 65536 acc6 := by
        simp [acc7, has2, h2]
      rw [← heq] at h0; exact h0.trans (toR_le_toR (by omega))
    · have h0 := phi1Pair_sound hC1 hs1 hs2 hp2a hp2b hp2q hq3a hq3b hq3q hz0 hzC (acc := acc7)
      have heq : acc8 = phi1Pair slo shi Cmax HALF HALF 65536 Cmax Cmax q3 acc7 := by
        simp [acc8, has2, has3, h2, k3]
      rw [← heq] at h0; exact h0.trans (toR_le_toR (by omega))
    · rw [hsym]
      have h0 := phi1Pair_sound hC1 hs1 hs2 (by rw [toR_zero]) (by rw [toR_zero]) hq_0
        hp3a hp3b hp3q (by linarith) (by linarith) (acc := acc2)
      have heq : acc3 = phi1Pair slo shi Cmax 0 0 0 Cmax Cmax q3 acc2 := by simp [acc3, has3, h3]
      rw [← heq] at h0; exact h0.trans (toR_le_toR (by omega))
    · rw [hsym]
      have h0 := phi1Pair_sound hC1 hs1 hs2 hq1a hq1b hq1q hp3a hp3b hp3q
        (by linarith) (by linarith) (acc := acc5)
      have heq : acc6 = phi1Pair slo shi Cmax T3_LO b1Hi q1 Cmax Cmax q3 acc5 := by
        simp [acc6, has1, has3, k1, h3]
      rw [← heq] at h0; exact h0.trans (toR_le_toR (by omega))
    · rw [hsym]
      have h0 := phi1Pair_sound hC1 hs1 hs2 hq2a hq2b hq2q hp3a hp3b hp3q
        (by linarith) (by linarith) (acc := acc7)
      have heq : acc8 = phi1Pair slo shi Cmax HALF HALF 65536 Cmax Cmax q3 acc7 := by
        simp [acc8, has2, has3, k2, h3]
      rw [← heq] at h0; exact h0.trans (toR_le_toR (by omega))
    · have h0 := phi1Pair_sound hC1 hs1 hs2 hp3a hp3b hp3q hq3a hq3b hq3q hz0 hzC (acc := acc8)
      have heq : acc9 = phi1Pair slo shi Cmax Cmax Cmax q3 Cmax Cmax q3 acc8 := by
        simp [acc9, has3, h3]
      rw [← heq] at h0; exact h0
  have hle := hsum.trans hstep
  have hqnn : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ q2 r := fun r hr0 hr1 => by
    unfold q2; split_ifs <;> nlinarith
  have hnonneg : 0 ≤ toR (phi1RangeHi slo shi Cmax) := by
    linarith [hqnn x0 hx0a (hx0b.trans hCmR1), hqnn x1 hx1a (hx1b.trans hCmR1),
      hqnn x2 hx2a (hx2b.trans hCmR1)]
  refine ⟨?_, hle⟩
  by_contra hneg; push Not at hneg
  have := toR_lt_toR hneg; rw [toR_zero] at this; linarith

/-! ## Section 5: `FeasibleIn`, `tighten1_sound`, `checkLeaf_sound`, and `checkTree_sound` -/

def FeasibleIn (B : Box4) (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  let Z := walshBlock A * (walshBlock A)ᵀ
  let a := Z 0 0; let b := Z 1 1; let c := Z 2 2
  let K := 2 * ((Z 0 1) ^ 2 + (Z 0 2) ^ 2 + (Z 1 2) ^ 2)
  IsDoublyStochastic A ∧
  c ≤ b ∧ b ≤ a ∧ 1 / 4 ≤ a + b + c ∧
  toR B.aLo ≤ a ∧ a ≤ toR B.aHi ∧
  toR B.bLo ≤ b ∧ b ≤ toR B.bHi ∧
  toR B.cLo ≤ c ∧ c ≤ toR B.cHi ∧
  toR B.kLo ≤ K ∧ K ≤ toR B.kHi

lemma feasible_basic {B : Box4} {A : Matrix (Fin 4) (Fin 4) ℝ} (hF : FeasibleIn B A) :
    let Z := walshBlock A * (walshBlock A)ᵀ
    let a := Z 0 0; let b := Z 1 1; let c := Z 2 2
    let d := Z 0 1; let e := Z 0 2; let f := Z 1 2
    let s := a + b + c; let D := a ^ 2 + b ^ 2 + c ^ 2
    let K := 2 * (d ^ 2 + e ^ 2 + f ^ 2); let u := D + K
    0 ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ 1 ∧ 0 ≤ K ∧
    s = frobNormSq (walshBlock A) ∧ u = frobNormSq Z ∧
    d ^ 2 ≤ a * b ∧ d ^ 2 ≤ (1 - a) * (1 - b) ∧
    e ^ 2 ≤ a * c ∧ e ^ 2 ≤ (1 - a) * (1 - c) ∧
    f ^ 2 ≤ b * c ∧ f ^ 2 ≤ (1 - b) * (1 - c) ∧
    s ^ 2 / 3 ≤ u ∧ u ≤ uMax s ∧ K ≤ 2 * (a * b + a * c + b * c) ∧
    0 ≤ Z.det ∧ Z.det ≤ a * b * c ∧ Z.det ≤ 1 - s + (s ^ 2 - u) / 2 ∧
    (∀ d0 : ℝ, 0 ≤ d0 → 2 * d0 ^ 2 ≤ 3 * u - s ^ 2 →
      Z.det ≤ if s ≤ d0 then 0 else (s - d0) ^ 2 * (s + 2 * d0) / 27) := by
  intro Z a b c d e f s D K u
  rcases hF with ⟨hA, hcb, hba, _, _, _, _, _, _, _, _, _⟩
  have hY_sq : ∀ i : Fin 3, Z i i = (walshBlock A i 0)^2 + (walshBlock A i 1)^2 + (walshBlock A i 2)^2 := by
    intro i; simp [Z, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
  have hc0 : 0 ≤ c := by dsimp only [c]; rw [hY_sq 2]; positivity
  have ha1 : a ≤ 1 := by
    have hl1 := walsh_l1_row hA 0
    have hsq : a = |walshBlock A 0 0|^2 + |walshBlock A 0 1|^2 + |walshBlock A 0 2|^2 := by
      dsimp only [a]; rw [hY_sq 0]; simp [sq_abs]
    rw [hsq]; nlinarith [abs_nonneg (walshBlock A 0 0), abs_nonneg (walshBlock A 0 1),
      abs_nonneg (walshBlock A 0 2)]
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  have hs_eq : s = frobNormSq (walshBlock A) := by
    simp only [s, a, b, c, hY_sq, frobNormSq, Fin.sum_univ_three]
  have hu_eq : u = frobNormSq Z := by
    have h10 : Z 1 0 = d := by simp [Z, d, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have h20 : Z 2 0 = e := by simp [Z, e, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have h21 : Z 2 1 = f := by simp [Z, f, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    simp only [u, D, K, a, b, c, d, e, f, frobNormSq, Fin.sum_univ_three, h10, h20, h21]; ring
  have hd := walshZ_minor_bounds hA 0 1 (by decide)
  have he := walshZ_minor_bounds hA 0 2 (by decide)
  have hf := walshZ_minor_bounds hA 1 2 (by decide)
  obtain ⟨l0, l1, l2, h00, h01, h10, h11, h20, h21, htr, hfu, hdet⟩ := walshZ_exists_eigs hA
  have htr_s : Z.trace = s := by
    simp [s, a, b, c, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  have heig := eig3_bounds h00 h01 h10 h11 h20 h21
  rw [← htr, htr_s, ← hfu, ← hu_eq, ← hdet] at heig
  have hK_e2 : K ≤ 2 * (a * b + a * c + b * c) := by
    have : K = 2 * (d ^ 2 + e ^ 2 + f ^ 2) := rfl
    linarith [hd.1, he.1, hf.1]
  exact ⟨hc0, hcb, hba, ha1, hK0, hs_eq, hu_eq,
    hd.1, hd.2, he.1, he.2, hf.1, hf.2,
    heig.1, heig.2.1, hK_e2,
    heig.2.2.1, walshZ_det_le_abc hA, heig.2.2.2.1, heig.2.2.2.2⟩

lemma tighten1_sound {B : Box4} {A : Matrix (Fin 4) (Fin 4) ℝ} (hF : FeasibleIn B A) :
    FeasibleIn (tighten1 B) A := by
  have hb := feasible_basic hF
  rcases hF with ⟨hA, hcb, hba, hs14, haLo, haHi, hbLo, hbHi, hcLo, hcHi, hkLo, hkHi⟩
  set Z := walshBlock A * (walshBlock A)ᵀ
  set a := Z 0 0; set b := Z 1 1; set c := Z 2 2
  set d := Z 0 1; set e := Z 0 2; set f := Z 1 2
  set K := 2 * (d ^ 2 + e ^ 2 + f ^ 2)
  rcases hb with ⟨hc0, _, _, ha1, hK0, _, _, hd1, hd2, he1, he2, hf1, hf2, _, huMax, hKe2, _⟩
  unfold tighten1
  set aLo0 := max 0 B.aLo; set aHi0 := min SCALE B.aHi
  set bLo0 := max 0 B.bLo; set bHi0 := min SCALE B.bHi
  set cLo0 := max 0 B.cLo; set cHi0 := min SCALE B.cHi
  set kLo0 := max 0 B.kLo
  set aLo1 := max aLo0 bLo0; set bHi1 := min bHi0 aHi0
  set bLo1 := max bLo0 cLo0; set cHi1 := min cHi0 bHi1
  set aLo2 := max aLo1 bLo1; set cHi2 := min cHi1 bHi1
  set aLo3 := max aLo2 (S0_LO - bHi1 - cHi2)
  set bLo3 := max bLo1 (S0_LO - aHi0 - cHi2)
  set cLo3 := max cLo0 (S0_LO - aHi0 - bHi1)
  have haLo0 : toR aLo0 ≤ a := by rw [toR_max, toR_zero]; exact max_le (by linarith) haLo
  have haHi0 : a ≤ toR aHi0 := by rw [toR_min, toR_scale]; exact le_min ha1 haHi
  have hbLo0 : toR bLo0 ≤ b := by rw [toR_max, toR_zero]; exact max_le (by linarith) hbLo
  have hbHi0 : b ≤ toR bHi0 := by rw [toR_min, toR_scale]; exact le_min (by linarith) hbHi
  have hcLo0 : toR cLo0 ≤ c := by rw [toR_max, toR_zero]; exact max_le hc0 hcLo
  have hcHi0 : c ≤ toR cHi0 := by rw [toR_min, toR_scale]; exact le_min (by linarith) hcHi
  have hkLo0 : toR kLo0 ≤ K := by rw [toR_max, toR_zero]; exact max_le hK0 hkLo
  have haLo1 : toR aLo1 ≤ a := by rw [toR_max]; exact max_le haLo0 (hbLo0.trans hba)
  have hbHi1 : b ≤ toR bHi1 := by rw [toR_min]; exact le_min hbHi0 (hba.trans haHi0)
  have hbLo1 : toR bLo1 ≤ b := by rw [toR_max]; exact max_le hbLo0 (hcLo0.trans hcb)
  have hcHi1 : c ≤ toR cHi1 := by rw [toR_min]; exact le_min hcHi0 (hcb.trans hbHi1)
  have haLo2 : toR aLo2 ≤ a := by rw [toR_max]; exact max_le haLo1 (hbLo1.trans hba)
  have hcHi2 : c ≤ toR cHi2 := by rw [toR_min]; exact le_min hcHi1 (hcb.trans hbHi1)
  have haLo3 : toR aLo3 ≤ a := by
    rw [toR_max, toR_sub, toR_sub, toR_S0]; exact max_le haLo2 (by linarith)
  have hbLo3 : toR bLo3 ≤ b := by
    rw [toR_max, toR_sub, toR_sub, toR_S0]; exact max_le hbLo1 (by linarith)
  have hcLo3 : toR cLo3 ≤ c := by
    rw [toR_max, toR_sub, toR_sub, toR_S0]; exact max_le hcLo0 (by linarith)
  have haLo3_nn : 0 ≤ toR aLo3 := by
    rw [← toR_zero]; exact toR_le_toR ((le_max_left 0 B.aLo).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans (le_max_left _ _))))
  have hbLo3_nn : 0 ≤ toR bLo3 := by
    rw [← toR_zero]; exact toR_le_toR ((le_max_left 0 B.bLo).trans ((le_max_left _ _).trans
      (le_max_left _ _)))
  have hcLo3_nn : 0 ≤ toR cLo3 := by
    rw [← toR_zero]; exact toR_le_toR ((le_max_left 0 B.cLo).trans (le_max_left _ _))
  dsimp only
  split_ifs with hempty
  · exact ⟨hA, hcb, hba, hs14, haLo3, haHi0, hbLo3, hbHi1, hcLo3, hcHi2, hkLo0, hkHi⟩
  · have hmul_hi_nn : ∀ {x y : ℝ} {X Y : Int}, 0 ≤ x → x ≤ toR X → 0 ≤ y → y ≤ toR Y →
        x * y ≤ toR (mulHi X Y) := fun hx1 hx2 hy1 hy2 =>
      (mul_le_mul hx2 hy2 hy1 (hx1.trans hx2)).trans (toR_le_mulHi _ _)
    have h1a : 0 ≤ 1 - a := by linarith
    have h1b : 0 ≤ 1 - b := by linarith
    have h1c : 0 ≤ 1 - c := by linarith
    have hUd : d ^ 2 ≤ toR (min (mulHi aHi0 bHi1) (mulHi (SCALE - aLo3) (SCALE - bLo3))) := by
      rw [toR_min]; apply le_min
      · exact hd1.trans (hmul_hi_nn (by linarith) haHi0 (by linarith) hbHi1)
      · exact hd2.trans (hmul_hi_nn h1a (by rw [toR_sub, toR_scale]; linarith)
          h1b (by rw [toR_sub, toR_scale]; linarith))
    have hUe : e ^ 2 ≤ toR (min (mulHi aHi0 cHi2) (mulHi (SCALE - aLo3) (SCALE - cLo3))) := by
      rw [toR_min]; apply le_min
      · exact he1.trans (hmul_hi_nn (by linarith) haHi0 hc0 hcHi2)
      · exact he2.trans (hmul_hi_nn h1a (by rw [toR_sub, toR_scale]; linarith)
          h1c (by rw [toR_sub, toR_scale]; linarith))
    have hUf : f ^ 2 ≤ toR (min (mulHi bHi1 cHi2) (mulHi (SCALE - bLo3) (SCALE - cLo3))) := by
      rw [toR_min]; apply le_min
      · exact hf1.trans (hmul_hi_nn (by linarith) hbHi1 hc0 hcHi2)
      · exact hf2.trans (hmul_hi_nn h1b (by rw [toR_sub, toR_scale]; linarith)
          h1c (by rw [toR_sub, toR_scale]; linarith))
    have hK_U : K ≤ toR (2 * (min (mulHi aHi0 bHi1) (mulHi (SCALE - aLo3) (SCALE - bLo3)) +
        min (mulHi aHi0 cHi2) (mulHi (SCALE - aLo3) (SCALE - cLo3)) +
        min (mulHi bHi1 cHi2) (mulHi (SCALE - bLo3) (SCALE - cLo3)))) := by
      rw [toR_mul_int, toR_add, toR_add]; norm_num; dsimp only [K]; linarith
    have hDlo : toR (mulLo aLo3 aLo3 + mulLo bLo3 bLo3 + mulLo cLo3 cLo3) ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
      rw [toR_add, toR_add]
      have h1 : toR (mulLo aLo3 aLo3) ≤ a ^ 2 := by nlinarith only [haLo3_nn, haLo3, toR_mulLo_le aLo3 aLo3]
      have h2 : toR (mulLo bLo3 bLo3) ≤ b ^ 2 := by nlinarith only [hbLo3_nn, hbLo3, toR_mulLo_le bLo3 bLo3]
      have h3 : toR (mulLo cLo3 cLo3) ≤ c ^ 2 := by nlinarith only [hcLo3_nn, hcLo3, toR_mulLo_le cLo3 cLo3]
      linarith only [h1, h2, h3]
    have hK_um : K ≤ toR (uMaxHi (aHi0 + bHi1 + cHi2) - (mulLo aLo3 aLo3 + mulLo bLo3 bLo3 + mulLo cLo3 cLo3)) := by
      rw [toR_sub]
      have hum := uMaxHi_sound (s := aHi0 + bHi1 + cHi2) (sv := a + b + c)
        (by linarith only [hc0, hcb, hba]) (by rw [toR_add, toR_add]; linarith only [haHi0, hbHi1, hcHi2])
      change a ^ 2 + b ^ 2 + c ^ 2 + K ≤ uMax (a + b + c) at huMax
      linarith only [huMax, hum, hDlo]
    have hK_e2 : K ≤ toR (2 * (mulHi aHi0 bHi1 + mulHi aHi0 cHi2 + mulHi bHi1 cHi2)) := by
      rw [toR_mul_int, toR_add, toR_add]; push_cast
      have h1 := hmul_hi_nn (by linarith only [hc0, hcb, hba]) haHi0 (by linarith only [hc0, hcb]) hbHi1
      have h2 := hmul_hi_nn (by linarith only [hc0, hcb, hba]) haHi0 hc0 hcHi2
      have h3 := hmul_hi_nn (by linarith only [hc0, hcb]) hbHi1 hc0 hcHi2
      change K ≤ 2 * (a * b + a * c + b * c) at hKe2
      linarith only [hKe2, h1, h2, h3]
    refine ⟨hA, hcb, hba, hs14, haLo3, haHi0, hbLo3, hbHi1, hcLo3, hcHi2, hkLo0, ?_⟩
    simp only [toR_min]
    exact le_min hkHi (le_min hK_U (le_min hK_um hK_e2))

lemma not_feasible_of_isEmptyBox {B : Box4} {A : Matrix (Fin 4) (Fin 4) ℝ}
    (he : isEmptyBox B = true) (hF : FeasibleIn B A) : False := by
  rcases hF with ⟨_, _, _, _, ha1, ha2, hb1, hb2, hc1, hc2, hk1, hk2⟩
  unfold isEmptyBox at he
  simp only [Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with ((h | h) | h) | h
  · linarith [toR_lt_toR h]
  · linarith [toR_lt_toR h]
  · linarith [toR_lt_toR h]
  · linarith [toR_lt_toR h]

/-- Shared box-derived real bounds for a non-empty valid box `B` containing feasible `A`. -/
lemma box_derived_bounds {B : Box4} {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hF : FeasibleIn B A)
    (ha0 : 0 ≤ B.aLo) (_haS : B.aHi ≤ SCALE)
    (hb0 : 0 ≤ B.bLo) (_hbS : B.bHi ≤ SCALE)
    (hc0 : 0 ≤ B.cLo) (_hcS : B.cHi ≤ SCALE)
    (_hk0 : 0 ≤ B.kLo) :
    let Z := walshBlock A * (walshBlock A)ᵀ
    let a := Z 0 0; let b := Z 1 1; let c := Z 2 2
    let d := Z 0 1; let e := Z 0 2; let f := Z 1 2
    let s := a + b + c; let D := a ^ 2 + b ^ 2 + c ^ 2
    let K := 2 * (d ^ 2 + e ^ 2 + f ^ 2); let u := D + K
    let sLo := B.aLo + B.bLo + B.cLo; let sHi := B.aHi + B.bHi + B.cHi
    let Dlo := mulLo B.aLo B.aLo + mulLo B.bLo B.bLo + mulLo B.cLo B.cLo
    let Dhi := mulHi B.aHi B.aHi + mulHi B.bHi B.bHi + mulHi B.cHi B.cHi
    let uLo := max (Dlo + B.kLo) (divFloor (sLo * sLo) (3 * SCALE))
    let uHi := min (Dhi + B.kHi) (uMaxHi sHi)
    toR sLo ≤ s ∧ s ≤ toR sHi ∧
    toR Dlo ≤ D ∧ D ≤ toR Dhi ∧
    toR uLo ≤ u ∧ u ≤ toR uHi ∧
    toR (mulLo sLo sLo) ≤ s ^ 2 ∧ s ^ 2 ≤ toR (mulHi sHi sHi) ∧
    a * b * c ≤ toR (mulHi (mulHi B.aHi B.bHi) B.cHi) ∧
    6 * u - 2 * s ^ 2 ≤ toR (min (max 0 (6 * uHi - 2 * mulLo sLo sLo)) (2 * maxSpreadHi B + 6 * B.kHi)) := by
  intro Z a b c d e f s D K u sLo sHi Dlo Dhi uLo uHi
  have hbas := feasible_basic hF
  rcases hF with ⟨_, hcb, hba, _, ha1, ha2, hb1, hb2, hc1, hc2, hk1, hk2⟩
  rcases hbas with ⟨hcn, _, _, han, hKn, _, _, _, _, _, _, _, _, hus3, humax, _, _, _, _, _⟩
  have haLoR : 0 ≤ toR B.aLo := by rw [← toR_zero]; exact toR_le_toR ha0
  have hbLoR : 0 ≤ toR B.bLo := by rw [← toR_zero]; exact toR_le_toR hb0
  have hcLoR : 0 ≤ toR B.cLo := by rw [← toR_zero]; exact toR_le_toR hc0
  have hs1 : toR sLo ≤ s := by dsimp only [sLo, s]; rw [toR_add, toR_add]; linarith
  have hs2 : s ≤ toR sHi := by dsimp only [sHi, s]; rw [toR_add, toR_add]; linarith
  have hD1 : toR Dlo ≤ D := by
    dsimp only [Dlo, D]; rw [toR_add, toR_add]
    have h1 : toR (mulLo B.aLo B.aLo) ≤ a ^ 2 := by
      nlinarith only [haLoR, ha1, toR_mulLo_le B.aLo B.aLo]
    have h2 : toR (mulLo B.bLo B.bLo) ≤ b ^ 2 := by
      nlinarith only [hbLoR, hb1, toR_mulLo_le B.bLo B.bLo]
    have h3 : toR (mulLo B.cLo B.cLo) ≤ c ^ 2 := by
      nlinarith only [hcLoR, hc1, toR_mulLo_le B.cLo B.cLo]
    linarith only [h1, h2, h3]
  have hD2 : D ≤ toR Dhi := by
    dsimp only [Dhi, D]; rw [toR_add, toR_add]
    have h1 : a ^ 2 ≤ toR (mulHi B.aHi B.aHi) := by
      nlinarith only [hcn, hcb, hba, ha2, toR_le_mulHi B.aHi B.aHi]
    have h2 : b ^ 2 ≤ toR (mulHi B.bHi B.bHi) := by
      nlinarith only [hcn, hcb, hb2, toR_le_mulHi B.bHi B.bHi]
    have h3 : c ^ 2 ≤ toR (mulHi B.cHi B.cHi) := by
      nlinarith only [hcn, hc2, toR_le_mulHi B.cHi B.cHi]
    linarith only [h1, h2, h3]
  have hsLo0 : 0 ≤ toR sLo := by dsimp only [sLo]; rw [toR_add, toR_add]; linarith only [haLoR, hbLoR, hcLoR]
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith only [hcn, hcb, hba]
  have hu1 : toR uLo ≤ u := by
    dsimp only [uLo]; rw [toR_max, toR_add]; apply max_le
    · dsimp only [u]; linarith only [hD1, hk1]
    · have h := toR_divFloor_mul_le (a := sLo) (b := sLo) (d := 3) (by decide)
      simp only [Int.cast_ofNat] at h
      have hs_sq : toR sLo * toR sLo ≤ s ^ 2 := by nlinarith only [hsLo0, hs1]
      change s ^ 2 / 3 ≤ u at hus3
      exact h.trans ((div_le_div_of_nonneg_right hs_sq (by norm_num : (0 : ℝ) ≤ 3)).trans hus3)
  have hu2 : u ≤ toR uHi := by
    dsimp only [uHi]; rw [toR_min, toR_add]; apply le_min
    · dsimp only [u]; linarith only [hD2, hk2]
    · exact humax.trans (uMaxHi_sound hs0 hs2)
  have hs2l : toR (mulLo sLo sLo) ≤ s ^ 2 := by
    nlinarith only [hsLo0, hs1, toR_mulLo_le sLo sLo]
  have hs2h : s ^ 2 ≤ toR (mulHi sHi sHi) := by
    nlinarith only [hs0, hs2, toR_le_mulHi sHi sHi]
  have habc : a * b * c ≤ toR (mulHi (mulHi B.aHi B.bHi) B.cHi) := by
    have ha0' : 0 ≤ a := by linarith only [hcn, hcb, hba]
    have hb0' : 0 ≤ b := by linarith only [hcn, hcb]
    have hab : a * b ≤ toR (mulHi B.aHi B.bHi) :=
      (mul_le_mul ha2 hb2 hb0' (ha0'.trans ha2)).trans (toR_le_mulHi _ _)
    have h1 : a * b * c ≤ toR (mulHi B.aHi B.bHi) * toR B.cHi :=
      mul_le_mul hab hc2 hcn (le_trans (mul_nonneg ha0' hb0') hab)
    exact h1.trans (toR_le_mulHi _ _)
  have hdiscC : 6 * u - 2 * s ^ 2 ≤
      toR (min (max 0 (6 * uHi - 2 * mulLo sLo sLo)) (2 * maxSpreadHi B + 6 * B.kHi)) := by
    rw [toR_min, toR_max, toR_zero, toR_sub, toR_mul_int, toR_mul_int, toR_add, toR_mul_int, toR_mul_int]
    push_cast
    apply le_min
    · exact le_trans (by linarith only [hu2, hs2l]) (le_max_right _ _)
    · have hid : 6 * u - 2 * s ^ 2 = 2 * ((a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2) + 6 * K := by
        dsimp only [u, D, s]; ring
      have hsp := maxSpreadHi_sound ha1 ha2 hb1 hb2 hc1 hc2
      linarith only [hid, hsp, hk2]
  exact ⟨hs1, hs2, hD1, hD2, hu1, hu2, hs2l, hs2h, habc, hdiscC⟩

set_option maxHeartbeats 1200000 in
lemma checkLeaf_sound {B : Box4} {lMode detMode : Nat} {kLin : Bool} {toffPerm : Nat}
    {dlWit rcWit : Int} {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hck : checkLeaf B lMode detMode kLin toffPerm dlWit rcWit = true)
    (hF : FeasibleIn B A) :
    3 * (A * Aᵀ).permanent < 32 * A.permanent ^ 2 := by
  -- Unpack guards from checkLeaf
  unfold checkLeaf at hck
  have hne : isEmptyBox B = false := by
    by_cases h : isEmptyBox B = true
    · rw [h] at hck; simp at hck
    · exact Bool.eq_false_iff.mpr h
  rw [hne] at hck; simp only [Bool.false_eq_true, ↓reduceIte] at hck
  have hbounds : ¬(B.aLo < 0 || B.aHi > SCALE || B.bLo < 0 || B.bHi > SCALE ||
      B.cLo < 0 || B.cHi > SCALE || B.kLo < 0) = true := by
    intro h; rw [h] at hck; simp at hck
  rw [Bool.eq_false_iff.mpr hbounds] at hck; simp only [Bool.false_eq_true, ↓reduceIte] at hck
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbounds
  rcases hbounds with ⟨⟨⟨⟨⟨⟨ha0, haS⟩, hb0⟩, hbS⟩, hc0⟩, hcS⟩, hk0⟩
  -- Unpack box_derived_bounds and feasible_basic
  have hdb := box_derived_bounds hF ha0 haS hb0 hbS hc0 hcS hk0
  have hbas := feasible_basic hF
  dsimp only at hbas hdb
  rcases hF with ⟨hA, hcb, hba, _, ha1, ha2, hb1, hb2, hc1, hc2, hk1, hk2⟩
  rcases hbas with ⟨hcn, _, _, han, hKn, hs_frob, hu_frob, hd1, hd2, he1, he2, hf1, hf2,
    hus3, humax, hKe2, hdet_nn, hdet_abc, hdet_1s, hdet_d0⟩
  rcases hdb with ⟨hs1, hs2, hD1, hD2, hu1, hu2, hs2l, hs2h, habc_hi, hdiscC_hi⟩
  set Z := walshBlock A * (walshBlock A)ᵀ
  set a := Z 0 0; set b := Z 1 1; set c := Z 2 2
  set d := Z 0 1; set e := Z 0 2; set f := Z 1 2
  set s := a + b + c; set D := a ^ 2 + b ^ 2 + c ^ 2
  set K := 2 * (d ^ 2 + e ^ 2 + f ^ 2); set u := D + K
  set sLo := B.aLo + B.bLo + B.cLo
  set sHi := B.aHi + B.bHi + B.cHi
  set Dlo := mulLo B.aLo B.aLo + mulLo B.bLo B.bLo + mulLo B.cLo B.cLo
  set Dhi := mulHi B.aHi B.aHi + mulHi B.bHi B.bHi + mulHi B.cHi B.cHi
  set umHi := uMaxHi sHi
  set uLo := max (Dlo + B.kLo) (divFloor (sLo * sLo) (3 * SCALE))
  set uHi := min (Dhi + B.kHi) umHi
  have hu_le : ¬(uLo > uHi) := by
    intro h; rw [if_pos h] at hck; simp at hck
  rw [if_neg hu_le] at hck
  set abch := mulHi (mulHi B.aHi B.bHi) B.cHi
  set s2l := mulLo sLo sLo
  set s2h := mulHi sHi sHi
  -- 1. Extract detHi soundness: Z.det ≤ toR detHi
  let detPair := match detMode with
    | 0 => (true, abch)
    | 1 =>
      let sm1 := max (Int.natAbs (sLo - SCALE) : Int) (Int.natAbs (sHi - SCALE) : Int)
      (true, divCeil (mulHi sm1 sm1 + SCALE - uLo) 2)
    | 2 =>
      (true, mulHi (mulHi (SCALE - B.aLo) (SCALE - B.bLo)) (SCALE - B.cLo) +
        abch - divFloor B.kLo 2)
    | _ =>
      let dab := max 0 (B.aLo - B.bHi)
      let dac := max 0 (B.aLo - B.cHi)
      let dbc := max 0 (B.bLo - B.cHi)
      let spreadLo := mulLo dab dab + mulLo dac dac + mulLo dbc dbc + 3 * B.kLo
      let d2Lo := max 0 (max (divFloor (3 * uLo - s2h) 2) (divFloor spreadLo 2))
      if dlWit < 0 || dlWit * dlWit > d2Lo * SCALE then (false, 0)
      else
        let d3 := if dlWit ≥ sHi then 0
                  else divCeil (mulHi (sHi - dlWit) (sHi - dlWit) * (sHi + 2 * dlWit)) (27 * SCALE)
        (true, d3)
  have hdetOk : detPair.1 = true := by
    by_contra h
    have hf : detPair.1 = false := Bool.eq_false_iff.mpr h
    change (if !detPair.1 then false else _) = true at hck
    rw [hf] at hck; simp at hck
  have hdet_bound : Z.det ≤ toR detPair.2 := by
    rcases detMode with _ | _ | _ | m
    · -- detMode = 0: abc
      exact hdet_abc.trans habc_hi
    · -- detMode = 1: det2a = ((s - 1)^2 + 1 - u)/2
      change Z.det ≤ toR (divCeil (mulHi (max (Int.natAbs (sLo - SCALE) : Int)
        (Int.natAbs (sHi - SCALE) : Int)) _ + SCALE - uLo) 2)
      set sm1 := max (Int.natAbs (sLo - SCALE) : Int) (Int.natAbs (sHi - SCALE) : Int)
      have hsm1_ge : |s - 1| ≤ toR sm1 := by
        have hlo_abs : -(toR sm1) ≤ toR sLo - 1 := by
          have h1 : (Int.natAbs (sLo - SCALE) : Int) ≤ sm1 := le_max_left _ _
          have h2 : -(sm1 : Int) ≤ sLo - SCALE := by omega
          have h3 := toR_le_toR h2; rw [toR_neg, toR_sub, toR_scale] at h3; exact h3
        have hhi_abs : toR sHi - 1 ≤ toR sm1 := by
          have h1 : (Int.natAbs (sHi - SCALE) : Int) ≤ sm1 := le_max_right _ _
          have h2 : sHi - SCALE ≤ sm1 := by omega
          have h3 := toR_le_toR h2; rw [toR_sub, toR_scale] at h3; exact h3
        rw [abs_le]; constructor <;> linarith only [hs1, hs2, hlo_abs, hhi_abs]
      have hsm1_sq : (s - 1) ^ 2 ≤ toR (mulHi sm1 sm1) := by
        have h1 : (s - 1) ^ 2 = |s - 1| ^ 2 := (sq_abs _).symm
        rw [h1]
        have h2 : |s - 1| ^ 2 ≤ (toR sm1) ^ 2 := by nlinarith only [hsm1_ge, abs_nonneg (s - 1)]
        nlinarith only [h2, toR_le_mulHi sm1 sm1]
      have hceil := toR_le_divCeil (n := mulHi sm1 sm1 + SCALE - uLo) (d := 2) (by decide)
      rw [toR_sub, toR_add, toR_scale] at hceil; norm_num at hceil
      have hid : 1 - s + (s ^ 2 - u) / 2 = ((s - 1) ^ 2 + 1 - u) / 2 := by ring
      linarith only [hdet_1s, hid, hsm1_sq, hceil, hu1]
    · -- detMode = 2: det2b = (1-a)(1-b)(1-c) + abc - K/2
      change Z.det ≤ toR (mulHi (mulHi (SCALE - B.aLo) (SCALE - B.bLo)) (SCALE - B.cLo) +
        abch - divFloor B.kLo 2)
      rw [toR_sub, toR_add]
      have h1a : 0 ≤ 1 - a := by linarith only [han]
      have h1b : 0 ≤ 1 - b := by linarith only [han, hba]
      have h1c : 0 ≤ 1 - c := by linarith only [han, hba, hcb]
      have hp12 : (1 - a) * (1 - b) ≤ toR (mulHi (SCALE - B.aLo) (SCALE - B.bLo)) := by
        have h1 : 1 - a ≤ toR (SCALE - B.aLo) := by rw [toR_sub, toR_scale]; linarith only [ha1]
        have h2 : 1 - b ≤ toR (SCALE - B.bLo) := by rw [toR_sub, toR_scale]; linarith only [hb1]
        exact (mul_le_mul h1 h2 h1b (h1a.trans h1)).trans (toR_le_mulHi _ _)
      have hp123 : (1 - a) * (1 - b) * (1 - c) ≤
          toR (mulHi (mulHi (SCALE - B.aLo) (SCALE - B.bLo)) (SCALE - B.cLo)) := by
        have h3 : 1 - c ≤ toR (SCALE - B.cLo) := by rw [toR_sub, toR_scale]; linarith only [hc1]
        exact (mul_le_mul hp12 h3 h1c (le_trans (mul_nonneg h1a h1b) hp12)).trans (toR_le_mulHi _ _)
      have hfl := toR_divFloor_le (n := B.kLo) (d := 2) (by decide); norm_num at hfl
      have hid : 1 - s + (s ^ 2 - u) / 2 = (1 - a) * (1 - b) * (1 - c) + a * b * c - K / 2 := by
        dsimp only [s, u, D]; ring
      linarith only [hdet_1s, hid, hp123, habc_hi, hfl, hk1]
    · -- detMode ≥ 3: det3 with witness dlWit
      dsimp only [detPair] at hdetOk ⊢
      set dab := max 0 (B.aLo - B.bHi)
      set dac := max 0 (B.aLo - B.cHi)
      set dbc := max 0 (B.bLo - B.cHi)
      set spreadLo := mulLo dab dab + mulLo dac dac + mulLo dbc dbc + 3 * B.kLo
      set d2Lo := max 0 (max (divFloor (3 * uLo - s2h) 2) (divFloor spreadLo 2))
      have hdl_ok : ¬(dlWit < 0 || dlWit * dlWit > d2Lo * SCALE) = true := by
        intro h; rw [h] at hdetOk; simp at hdetOk
      rw [Bool.eq_false_iff.mpr hdl_ok] at hdetOk ⊢
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hdl_ok
      rcases hdl_ok with ⟨hdl_nn, hdl_sq⟩
      have hd0_nn : 0 ≤ toR dlWit := by rw [← toR_zero]; exact toR_le_toR hdl_nn
      have hd2_le : toR d2Lo ≤ (3 * u - s ^ 2) / 2 := by
        dsimp only [d2Lo]; rw [toR_max, toR_max, toR_zero]
        apply max_le
        · have hid : 3 * u - s ^ 2 = (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2 + 3 * K := by
            dsimp only [u, D, s]; ring
          have hnn : 0 ≤ (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2 + 3 * K := by
            linarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c), hKn]
          linarith only [hid, hnn]
        · apply max_le
          · have h := toR_divFloor_le (n := 3 * uLo - s2h) (d := 2) (by decide)
            rw [toR_sub, toR_mul_int] at h; norm_num at h; linarith only [h, hu1, hs2h]
          · have h := toR_divFloor_le (n := spreadLo) (d := 2) (by decide)
            have hsp_le : toR spreadLo ≤ (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2 + 3 * K := by
              dsimp only [spreadLo]; rw [toR_add, toR_add, toR_add, toR_mul_int]; push_cast
              have h1 : toR dab ≤ a - b := by
                dsimp only [dab]; rw [toR_max, toR_zero, toR_sub]
                exact max_le (by linarith only [hba]) (by linarith only [ha1, hb2])
              have h2 : toR dac ≤ a - c := by
                dsimp only [dac]; rw [toR_max, toR_zero, toR_sub]
                exact max_le (by linarith only [hba, hcb]) (by linarith only [ha1, hc2])
              have h3 : toR dbc ≤ b - c := by
                dsimp only [dbc]; rw [toR_max, toR_zero, toR_sub]
                exact max_le (by linarith only [hcb]) (by linarith only [hb1, hc2])
              have hdab0 : 0 ≤ toR dab := by rw [← toR_zero]; exact toR_le_toR (le_max_left _ _)
              have hdac0 : 0 ≤ toR dac := by rw [← toR_zero]; exact toR_le_toR (le_max_left _ _)
              have hdbc0 : 0 ≤ toR dbc := by rw [← toR_zero]; exact toR_le_toR (le_max_left _ _)
              nlinarith only [h1, h2, h3, hdab0, hdac0, hdbc0, hk1,
                toR_mulLo_le dab dab, toR_mulLo_le dac dac, toR_mulLo_le dbc dbc]
            have hid : 3 * u - s ^ 2 = (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2 + 3 * K := by
              dsimp only [u, D, s]; ring
            norm_num at h; linarith only [h, hsp_le, hid]
      have hdl_sqR : (toR dlWit) ^ 2 ≤ toR d2Lo := by
        unfold toR
        have hcast : ((dlWit * dlWit : Int) : ℝ) ≤ ((d2Lo * SCALE : Int) : ℝ) := by exact_mod_cast hdl_sq
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos scale_pos_R) scale_pos_R]
        push_cast at hcast ⊢
        rw [sq, sq]
        linarith only [mul_le_mul_of_nonneg_right hcast (by norm_num : (0 : ℝ) ≤ 1048576)]
      have hdet3 := hdet_d0 (toR dlWit) hd0_nn (by linarith only [hdl_sqR, hd2_le])
      split_ifs with hge
      · have hs_le_d : s ≤ toR dlWit := hs2.trans (toR_le_toR hge)
        rw [if_pos hs_le_d] at hdet3
        rw [toR_zero]; exact hdet3
      · -- dlWit < sHi: monotonicity in s: φ(s, d) ≤ φ(sHi, d)
        have hlt_sHi : toR dlWit < toR sHi := toR_lt_toR (by omega)
        have hphi_le : (if s ≤ toR dlWit then 0 else (s - toR dlWit) ^ 2 * (s + 2 * toR dlWit) / 27) ≤
            (toR sHi - toR dlWit) ^ 2 * (toR sHi + 2 * toR dlWit) / 27 := by
          split_ifs with hsd
          · have : 0 ≤ toR sHi + 2 * toR dlWit := by linarith only [hlt_sHi, hd0_nn]
            exact div_nonneg (mul_nonneg (sq_nonneg _) this) (by norm_num)
          · push Not at hsd
            have hdiff : (toR sHi - toR dlWit) ^ 2 * (toR sHi + 2 * toR dlWit) -
                (s - toR dlWit) ^ 2 * (s + 2 * toR dlWit) =
                (toR sHi - s) * ((toR sHi) ^ 2 + toR sHi * s + s ^ 2 - 3 * (toR dlWit) ^ 2) := by ring
            have h2a : (toR dlWit) ^ 2 ≤ (toR sHi) ^ 2 := by nlinarith only [hd0_nn, hlt_sHi]
            have h2b : (toR dlWit) ^ 2 ≤ toR sHi * s := by nlinarith only [hd0_nn, hlt_sHi, hsd]
            have h2c : (toR dlWit) ^ 2 ≤ s ^ 2 := by nlinarith only [hd0_nn, hsd]
            have hnn : 0 ≤ (toR sHi - s) * ((toR sHi) ^ 2 + toR sHi * s + s ^ 2 - 3 * (toR dlWit) ^ 2) :=
              mul_nonneg (sub_nonneg.mpr hs2) (by linarith only [h2a, h2b, h2c])
            linarith only [hdiff, hnn]
        have hsq_hi : (toR sHi - toR dlWit) ^ 2 ≤ toR (mulHi (sHi - dlWit) (sHi - dlWit)) := by
          have := toR_le_mulHi (sHi - dlWit) (sHi - dlWit)
          rw [toR_sub] at this; rw [sq]; exact this
        have hceil := toR_le_divCeil_mul (a := mulHi (sHi - dlWit) (sHi - dlWit))
          (b := sHi + 2 * dlWit) (d := 27) (by decide)
        rw [toR_add, toR_mul_int] at hceil; simp only [Int.cast_ofNat] at hceil
        have hpos_f : 0 ≤ toR sHi + 2 * toR dlWit := by linarith only [hlt_sHi, hd0_nn]
        have hmul : (toR sHi - toR dlWit) ^ 2 * (toR sHi + 2 * toR dlWit) ≤
            toR (mulHi (sHi - dlWit) (sHi - dlWit)) * (toR sHi + 2 * toR dlWit) :=
          mul_le_mul_of_nonneg_right hsq_hi hpos_f
        exact hdet3.trans (hphi_le.trans ((div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 27)).trans hceil))
  -- Continue unpacking hck after detOk
  change (if !detPair.1 then false else _) = true at hck
  rw [hdetOk] at hck; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hck
  set detHi := detPair.2
  -- 2. Toff weights & permutation soundness
  set Ud := min (mulHi B.aHi B.bHi) (mulHi (SCALE - B.aLo) (SCALE - B.bLo))
  set Ue := min (mulHi B.aHi B.cHi) (mulHi (SCALE - B.aLo) (SCALE - B.cLo))
  set Uf := min (mulHi B.bHi B.cHi) (mulHi (SCALE - B.bLo) (SCALE - B.cLo))
  set Wd := divCeil B.cHi 2 - divFloor (3 * (B.aLo * B.aLo + B.bLo * B.bLo)) (4 * SCALE)
  set We := divCeil B.bHi 2 - divFloor (3 * (B.aLo * B.aLo + B.cLo * B.cLo)) (4 * SCALE)
  set Wf := divCeil B.aHi 2 - divFloor (3 * (B.bLo * B.bLo + B.cLo * B.cLo)) (4 * SCALE)
  set pt := permTriple toffPerm Wd We Wf Ud Ue Uf
  set W1 := pt.1; set W2 := pt.2.1; set W3 := pt.2.2.1; set U1 := pt.2.2.2.1; set U2 := pt.2.2.2.2
  have hW_ord : W1 ≥ W2 ∧ W2 ≥ W3 := by
    by_contra h
    have hf : (!(W1 ≥ W2 && W2 ≥ W3)) = true := by
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact not_and_or.mp h
    change (if !(W1 ≥ W2 && W2 ≥ W3) then false else _) = true at hck
    rw [hf] at hck; simp at hck
  change (if !(W1 ≥ W2 && W2 ≥ W3) then false else _) = true at hck
  have hW_ord_b : (!(W1 ≥ W2 && W2 ≥ W3)) = false := by simp [hW_ord.1, hW_ord.2]
  rw [hW_ord_b] at hck; simp only [Bool.false_eq_true, ↓reduceIte] at hck
  have hhaLo0 : 0 ≤ toR B.aLo := by rw [← toR_zero]; exact toR_le_toR ha0
  have hhbLo0 : 0 ≤ toR B.bLo := by rw [← toR_zero]; exact toR_le_toR hb0
  have hhcLo0 : 0 ≤ toR B.cLo := by rw [← toR_zero]; exact toR_le_toR hc0
  have hWd_ge : c / 2 - 3 / 4 * (a ^ 2 + b ^ 2) ≤ toR Wd := by
    dsimp only [Wd]; rw [toR_sub]
    have h1 := toR_le_divCeil (n := B.cHi) (d := 2) (by decide)
    have h2 := toR_divFloor_lin_sq_le (a := B.aLo) (b := B.bLo) (d := 4) (by decide)
    norm_num at h1 h2
    have ha2' : toR B.aLo * toR B.aLo ≤ a ^ 2 := by nlinarith only [hhaLo0, ha1]
    have hb2' : toR B.bLo * toR B.bLo ≤ b ^ 2 := by nlinarith only [hhbLo0, hb1]
    linarith only [h1, h2, hc2, ha2', hb2']
  have hWe_ge : b / 2 - 3 / 4 * (a ^ 2 + c ^ 2) ≤ toR We := by
    dsimp only [We]; rw [toR_sub]
    have h1 := toR_le_divCeil (n := B.bHi) (d := 2) (by decide)
    have h2 := toR_divFloor_lin_sq_le (a := B.aLo) (b := B.cLo) (d := 4) (by decide)
    norm_num at h1 h2
    have ha2' : toR B.aLo * toR B.aLo ≤ a ^ 2 := by nlinarith only [hhaLo0, ha1]
    have hc2' : toR B.cLo * toR B.cLo ≤ c ^ 2 := by nlinarith only [hhcLo0, hc1]
    linarith only [h1, h2, hb2, ha2', hc2']
  have hWf_ge : a / 2 - 3 / 4 * (b ^ 2 + c ^ 2) ≤ toR Wf := by
    dsimp only [Wf]; rw [toR_sub]
    have h1 := toR_le_divCeil (n := B.aHi) (d := 2) (by decide)
    have h2 := toR_divFloor_lin_sq_le (a := B.bLo) (b := B.cLo) (d := 4) (by decide)
    norm_num at h1 h2
    have hb2' : toR B.bLo * toR B.bLo ≤ b ^ 2 := by nlinarith only [hhbLo0, hb1]
    have hc2' : toR B.cLo * toR B.cLo ≤ c ^ 2 := by nlinarith only [hhcLo0, hc1]
    linarith only [h1, h2, ha2, hb2', hc2']
  have hmul_hi_nn : ∀ {x y : ℝ} {X Y : Int}, 0 ≤ x → x ≤ toR X → 0 ≤ y → y ≤ toR Y →
      x * y ≤ toR (mulHi X Y) := fun hx1 hx2 hy1 hy2 =>
    (mul_le_mul hx2 hy2 hy1 (hx1.trans hx2)).trans (toR_le_mulHi _ _)
  have hUd_ge : d ^ 2 ≤ toR Ud := by
    dsimp only [Ud]; rw [toR_min]; apply le_min
    · exact hd1.trans (hmul_hi_nn (by linarith only [hcn, hcb, hba]) ha2 (by linarith only [hcn, hcb]) hb2)
    · exact hd2.trans (hmul_hi_nn (by linarith only [han]) (by rw [toR_sub, toR_scale]; linarith only [ha1])
        (by linarith only [han, hba]) (by rw [toR_sub, toR_scale]; linarith only [hb1]))
  have hUe_ge : e ^ 2 ≤ toR Ue := by
    dsimp only [Ue]; rw [toR_min]; apply le_min
    · exact he1.trans (hmul_hi_nn (by linarith only [hcn, hcb, hba]) ha2 hcn hc2)
    · exact he2.trans (hmul_hi_nn (by linarith only [han]) (by rw [toR_sub, toR_scale]; linarith only [ha1])
        (by linarith only [han, hba, hcb]) (by rw [toR_sub, toR_scale]; linarith only [hc1]))
  have hUf_ge : f ^ 2 ≤ toR Uf := by
    dsimp only [Uf]; rw [toR_min]; apply le_min
    · exact hf1.trans (hmul_hi_nn (by linarith only [hcn, hcb]) hb2 hcn hc2)
    · exact hf2.trans (hmul_hi_nn (by linarith only [han, hba]) (by rw [toR_sub, toR_scale]; linarith only [hb1])
        (by linarith only [han, hba, hcb]) (by rw [toR_sub, toR_scale]; linarith only [hc1]))
  -- Permuted variables (x1, x2, x3) corresponding to permTriple toffPerm
  have hToff_perm : ∃ x1 x2 x3 : ℝ,
      0 ≤ x1 ∧ x1 ≤ toR U1 ∧ 0 ≤ x2 ∧ x2 ≤ toR U2 ∧ 0 ≤ x3 ∧
      x1 + x2 + x3 = K / 2 ∧
      (c / 2 - 3 / 4 * (a ^ 2 + b ^ 2)) * d ^ 2 +
      (b / 2 - 3 / 4 * (a ^ 2 + c ^ 2)) * e ^ 2 +
      (a / 2 - 3 / 4 * (b ^ 2 + c ^ 2)) * f ^ 2 ≤
        toR W1 * x1 + toR W2 * x2 + toR W3 * x3 := by
    have hlin : (c / 2 - 3 / 4 * (a ^ 2 + b ^ 2)) * d ^ 2 +
        (b / 2 - 3 / 4 * (a ^ 2 + c ^ 2)) * e ^ 2 +
        (a / 2 - 3 / 4 * (b ^ 2 + c ^ 2)) * f ^ 2 ≤
        toR Wd * d ^ 2 + toR We * e ^ 2 + toR Wf * f ^ 2 := by
      nlinarith only [hWd_ge, hWe_ge, hWf_ge, sq_nonneg d, sq_nonneg e, sq_nonneg f]
    rcases toffPerm with _ | _ | _ | _ | _ | m
    · exact ⟨d ^ 2, e ^ 2, f ^ 2, sq_nonneg d, hUd_ge, sq_nonneg e, hUe_ge, sq_nonneg f,
        by dsimp only [K]; ring, by simpa [pt, W1, W2, W3, permTriple] using hlin⟩
    · exact ⟨d ^ 2, f ^ 2, e ^ 2, sq_nonneg d, hUd_ge, sq_nonneg f, hUf_ge, sq_nonneg e,
        by dsimp only [K]; ring, by simp only [pt, W1, W2, W3, permTriple]; linarith⟩
    · exact ⟨e ^ 2, d ^ 2, f ^ 2, sq_nonneg e, hUe_ge, sq_nonneg d, hUd_ge, sq_nonneg f,
        by dsimp only [K]; ring, by simp only [pt, W1, W2, W3, permTriple]; linarith⟩
    · exact ⟨e ^ 2, f ^ 2, d ^ 2, sq_nonneg e, hUe_ge, sq_nonneg f, hUf_ge, sq_nonneg d,
        by dsimp only [K]; ring, by simp only [pt, W1, W2, W3, permTriple]; linarith⟩
    · exact ⟨f ^ 2, d ^ 2, e ^ 2, sq_nonneg f, hUf_ge, sq_nonneg d, hUd_ge, sq_nonneg e,
        by dsimp only [K]; ring, by simp only [pt, W1, W2, W3, permTriple]; linarith⟩
    · exact ⟨f ^ 2, e ^ 2, d ^ 2, sq_nonneg f, hUf_ge, sq_nonneg e, hUe_ge, sq_nonneg d,
        by dsimp only [K]; ring, by simp only [pt, W1, W2, W3, permTriple]; linarith⟩
  -- 3. Extract lower bound L and K-slope alpha: A.permanent ≥ toR L + toR alpha * (K - toR B.kLo)
  let lTriple := match lMode with
    | 0 =>
      let v := ratLo 3 32 + min (f_s48 sLo) (f_s48 sHi) +
        psi0Lo B.aLo + psi0Lo B.bLo + psi0Lo B.cLo + divFloor (5 * B.kLo) 96
      (true, v, ratLo 5 96)
    | 1 =>
      let v := ratLo 3 32 + divFloor sLo 48 + divFloor (7 * s2l) 96 +
        psi1IvLo B.aLo B.aHi + psi1IvLo B.bLo B.bHi + psi1IvLo B.cLo B.cHi +
        divFloor B.kLo 48
      (true, v, ratLo 1 48)
    | _ =>
      let discC := min (max 0 (6 * uHi - 2 * s2l)) (2 * maxSpreadHi B + 6 * B.kHi)
      if rcWit < 0 || rcWit * rcWit < discC * SCALE then (false, 0, 0)
      else
        let Cmax := min SCALE (divCeil (sHi + rcWit) 3)
        let qcol0 := phi1RangeHi sLo sHi Cmax
        if qcol0 < 0 then (false, 0, 0)
        else
          let v := ratLo 3 32 + divFloor sLo 48 + divFloor (7 * s2l) 96 +
            psi3IvLo B.aLo B.aHi + psi3IvLo B.bLo B.bHi + psi3IvLo B.cLo B.cHi +
            divFloor (7 * B.kLo) 48 - divCeil (3 * qcol0) 8
          (true, v, ratLo 7 48)
  have hlOk : lTriple.1 = true ∧ 0 < lTriple.2.1 := by
    by_contra h
    have hf : (!lTriple.1 || lTriple.2.1 ≤ 0) = true := by
      rcases not_and_or.mp h with h1 | h2
      · simp [Bool.eq_false_iff.mpr h1]
      · simp [show lTriple.2.1 ≤ 0 by omega]
    change (if !lTriple.1 || lTriple.2.1 ≤ 0 then false else _) = true at hck
    rw [hf] at hck; simp at hck
  set L := lTriple.2.1
  set alpha := lTriple.2.2
  have hL_pos : 0 < toR L := by rw [← toR_zero]; exact toR_lt_toR hlOk.2
  have hL_bound : 0 ≤ toR alpha ∧ toR L + toR alpha * (K - toR B.kLo) ≤ A.permanent := by
    have hKdiff : 0 ≤ K - toR B.kLo := by linarith
    rcases lMode with _ | _ | m
    · -- lMode = 0: L0
      have hL0 := perA_ge_L0 hA
      change 3 / 32 + (s - s ^ 2) / 48 + psi0 a + psi0 b + psi0 c + (5 / 96) * K ≤ A.permanent at hL0
      have hal : toR (ratLo 5 96) ≤ 5 / 96 := by
        have := toR_ratLo_le (p := 5) (q := 96) (by decide); norm_num at this; exact this
      have hal0 : 0 ≤ toR (ratLo 5 96) := by
        rw [← toR_zero]; exact toR_le_toR (by decide)
      refine ⟨hal0, ?_⟩
      change toR (ratLo 3 32 + min (f_s48 sLo) (f_s48 sHi) +
        psi0Lo B.aLo + psi0Lo B.bLo + psi0Lo B.cLo + divFloor (5 * B.kLo) 96) +
        toR (ratLo 5 96) * (K - toR B.kLo) ≤ A.permanent
      simp only [toR_add, toR_min]
      have hr3 := toR_ratLo_le (p := 3) (q := 32) (by decide); norm_num at hr3
      have hconc : min (toR (f_s48 sLo)) (toR (f_s48 sHi)) ≤ (s - s ^ 2) / 48 := by
        have hf : ∀ x : Int, toR (f_s48 x) ≤ (toR x - (toR x) ^ 2) / 48 := fun x => by
          unfold f_s48; rw [toR_sub]
          have h1 := toR_divFloor_le (n := x) (d := 48) (by decide)
          have h2 := toR_le_divCeil (n := mulHi x x) (d := 48) (by decide)
          have h3 := toR_le_mulHi x x
          norm_num at h1 h2; nlinarith only [h1, h2, h3]
        have hseg : min ((toR sLo - (toR sLo) ^ 2) / 48) ((toR sHi - (toR sHi) ^ 2) / 48) ≤
            (s - s ^ 2) / 48 := by
          by_cases heq : toR sLo = toR sHi
          · have hss : s = toR sLo := by linarith only [hs1, hs2, heq]
            rw [hss, heq, min_self]
          · have hlt : toR sLo < toR sHi := lt_of_le_of_ne (hs1.trans hs2) heq
            have h1 : 0 ≤ (toR sHi - s) * (s - toR sLo) :=
              mul_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr hs1)
            rcases le_total (toR sLo - (toR sLo) ^ 2) (toR sHi - (toR sHi) ^ 2) with h | h
            · rw [min_eq_left (by linarith only [h])]
              have h2 : 0 ≤ (s - toR sLo) * ((toR sHi - (toR sHi) ^ 2) - (toR sLo - (toR sLo) ^ 2)) :=
                mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr h)
              have hid : (toR sHi - toR sLo) * ((s - s ^ 2) - (toR sLo - (toR sLo) ^ 2)) =
                  (toR sHi - toR sLo) * ((toR sHi - s) * (s - toR sLo)) +
                  (s - toR sLo) * ((toR sHi - (toR sHi) ^ 2) - (toR sLo - (toR sLo) ^ 2)) := by ring
              have h3 : 0 ≤ (toR sHi - toR sLo) * ((s - s ^ 2) - (toR sLo - (toR sLo) ^ 2)) := by
                nlinarith only [hlt, h1, h2, hid]
              nlinarith only [hlt, h3]
            · rw [min_eq_right (by linarith only [h])]
              have h2 : 0 ≤ (toR sHi - s) * ((toR sLo - (toR sLo) ^ 2) - (toR sHi - (toR sHi) ^ 2)) :=
                mul_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr h)
              have hid : (toR sHi - toR sLo) * ((s - s ^ 2) - (toR sHi - (toR sHi) ^ 2)) =
                  (toR sHi - toR sLo) * ((toR sHi - s) * (s - toR sLo)) +
                  (toR sHi - s) * ((toR sLo - (toR sLo) ^ 2) - (toR sHi - (toR sHi) ^ 2)) := by ring
              have h3 : 0 ≤ (toR sHi - toR sLo) * ((s - s ^ 2) - (toR sHi - (toR sHi) ^ 2)) := by
                nlinarith only [hlt, h1, h2, hid]
              nlinarith only [hlt, h3]
        exact (min_le_min (hf sLo) (hf sHi)).trans hseg
      have haLoS : B.aLo ≤ SCALE := by
        have : B.aLo ≤ B.aHi := by by_contra h; push Not at h; linarith only [ha1, ha2, toR_lt_toR h]
        omega
      have hbLoS : B.bLo ≤ SCALE := by
        have : B.bLo ≤ B.bHi := by by_contra h; push Not at h; linarith only [hb1, hb2, toR_lt_toR h]
        omega
      have hcLoS : B.cLo ≤ SCALE := by
        have : B.cLo ≤ B.cHi := by by_contra h; push Not at h; linarith only [hc1, hc2, toR_lt_toR h]
        omega
      have hp0a := (psi0Lo_sound ha0 haLoS).trans (psi0_mono hhaLo0 ha1 han)
      have hp0b := (psi0Lo_sound hb0 hbLoS).trans (psi0_mono hhbLo0 hb1 (by linarith only [hba, han]))
      have hp0c := (psi0Lo_sound hc0 hcLoS).trans (psi0_mono hhcLo0 hc1 (by linarith only [hcb, hba, han]))
      have hkfl := toR_divFloor_le (n := 5 * B.kLo) (d := 96) (by decide)
      rw [toR_mul_int] at hkfl; norm_num at hkfl
      have hmul := mul_le_mul_of_nonneg_right hal hKdiff
      linarith only [hL0, hr3, hconc, hp0a, hp0b, hp0c, hkfl, hmul]
    · -- lMode = 1: L1
      have hL1 := perA_ge_L1 hA
      change 3 / 32 + s / 48 + (7 / 96) * s ^ 2 + psi1 a + psi1 b + psi1 c + (1 / 48) * K ≤ A.permanent at hL1
      have hal : toR (ratLo 1 48) ≤ 1 / 48 := by
        have := toR_ratLo_le (p := 1) (q := 48) (by decide); norm_num at this; exact this
      have hal0 : 0 ≤ toR (ratLo 1 48) := by
        rw [← toR_zero]; exact toR_le_toR (by decide)
      refine ⟨hal0, ?_⟩
      change toR (ratLo 3 32 + divFloor sLo 48 + divFloor (7 * s2l) 96 +
        psi1IvLo B.aLo B.aHi + psi1IvLo B.bLo B.bHi + psi1IvLo B.cLo B.cHi +
        divFloor B.kLo 48) + toR (ratLo 1 48) * (K - toR B.kLo) ≤ A.permanent
      simp only [toR_add]
      have hr3 := toR_ratLo_le (p := 3) (q := 32) (by decide); norm_num at hr3
      have hsfl := toR_divFloor_le (n := sLo) (d := 48) (by decide); norm_num at hsfl
      have hs2fl := toR_divFloor_le (n := 7 * s2l) (d := 96) (by decide)
      rw [toR_mul_int] at hs2fl; norm_num at hs2fl
      have hp1a := psi1IvLo_sound ha0 haS ha1 ha2
      have hp1b := psi1IvLo_sound hb0 hbS hb1 hb2
      have hp1c := psi1IvLo_sound hc0 hcS hc1 hc2
      have hkfl := toR_divFloor_le (n := B.kLo) (d := 48) (by decide); norm_num at hkfl
      have hmul := mul_le_mul_of_nonneg_right hal hKdiff
      linarith only [hL1, hr3, hsfl, hs1, hs2fl, hs2l, hp1a, hp1b, hp1c, hkfl, hmul]
    · -- lMode ≥ 2: L3 with witness rcWit
      have hlo_ok := hlOk.1
      dsimp only [lTriple] at hlo_ok
      set discC := min (max 0 (6 * uHi - 2 * s2l)) (2 * maxSpreadHi B + 6 * B.kHi)
      have hrc_ok : ¬(rcWit < 0 || rcWit * rcWit < discC * SCALE) = true := by
        intro h; rw [h] at hlo_ok; simp at hlo_ok
      have hrc_false : (rcWit < 0 || rcWit * rcWit < discC * SCALE) = false :=
        Bool.eq_false_iff.mpr hrc_ok
      rw [hrc_false] at hlo_ok
      simp only [Bool.false_eq_true, ↓reduceIte] at hlo_ok
      set Cmax := min SCALE (divCeil (sHi + rcWit) 3)
      set qcol0 := phi1RangeHi sLo sHi Cmax
      have hqc_ok : ¬(qcol0 < 0) := by
        intro h; rw [if_pos h] at hlo_ok; simp at hlo_ok
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hrc_ok
      rcases hrc_ok with ⟨hrc_nn, hrc_sq⟩
      have hrcR_nn : 0 ≤ toR rcWit := by rw [← toR_zero]; exact toR_le_toR hrc_nn
      have hrc_sqR : toR discC ≤ (toR rcWit) ^ 2 := by
        unfold toR
        have hcast : ((discC * SCALE : Int) : ℝ) ≤ ((rcWit * rcWit : Int) : ℝ) := by exact_mod_cast hrc_sq
        rw [div_pow, div_le_div_iff₀ scale_pos_R (sq_pos_of_pos scale_pos_R)]
        push_cast at hcast ⊢
        rw [sq, sq]
        linarith only [mul_le_mul_of_nonneg_right hcast (by norm_num : (0 : ℝ) ≤ 1048576)]
      have hCmax_ge : ∀ j : Fin 3, (∑ i : Fin 3, (walshBlock A i j) ^ 2) ≤ toR Cmax := by
        intro j
        have hle1 : (∑ i : Fin 3, (walshBlock A i j) ^ 2) ≤ 1 := by
          have hl1 := walsh_l1_col hA j
          have hsq : (∑ i : Fin 3, (walshBlock A i j) ^ 2) =
              |walshBlock A 0 j|^2 + |walshBlock A 1 j|^2 + |walshBlock A 2 j|^2 := by
            simp [Fin.sum_univ_three, sq_abs]
          rw [hsq]; nlinarith only [hl1, abs_nonneg (walshBlock A 0 j), abs_nonneg (walshBlock A 1 j),
            abs_nonneg (walshBlock A 2 j)]
        have hle2 : (∑ i : Fin 3, (walshBlock A i j) ^ 2) ≤ (s + toR rcWit) / 3 := by
          have hc := col_sq_norm_le_Cmax (walshBlock A) (toR rcWit) hrcR_nn
            (by rw [← hu_frob, ← hs_frob]; exact hdiscC_hi.trans hrc_sqR) j
          rwa [← hs_frob] at hc
        dsimp only [Cmax]; rw [toR_min, toR_scale]
        apply le_min hle1
        have hceil := toR_le_divCeil (n := sHi + rcWit) (d := 3) (by decide)
        rw [toR_add] at hceil; norm_num at hceil; linarith only [hle2, hs2, hceil]
      have hcol_nn : ∀ j : Fin 3, 0 ≤ ∑ i : Fin 3, (walshBlock A i j) ^ 2 := fun j =>
        Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have hCmax0 : 0 ≤ Cmax := by
        by_contra hlt; push Not at hlt
        have hltR := lt_of_le_of_lt (hCmax_ge 0) (toR_lt_toR hlt)
        rw [toR_zero] at hltR; linarith only [hcol_nn 0, hltR]
      have hCmax1 : Cmax ≤ SCALE := min_le_left _ _
      have hCsum : (∑ i : Fin 3, (walshBlock A i 0) ^ 2) +
          (∑ i : Fin 3, (walshBlock A i 1) ^ 2) +
          (∑ i : Fin 3, (walshBlock A i 2) ^ 2) = s := by
        rw [hs_frob]; simp only [frobNormSq, Fin.sum_univ_three]; ring
      have hphi := (phi1RangeHi_sound hCmax0 hCmax1 (by rw [hCsum]; exact hs1)
        (by rw [hCsum]; exact hs2) (hcol_nn 0) (hCmax_ge 0) (hcol_nn 1) (hCmax_ge 1)
        (hcol_nn 2) (hCmax_ge 2)).2
      have hL3 := perA_ge_L3 hA hphi
      change 3 / 32 + s / 48 + (7 / 96) * s ^ 2 + psi3 a + psi3 b + psi3 c + (7 / 48) * K -
        (3 / 8) * toR qcol0 ≤ A.permanent at hL3
      have hal : toR (ratLo 7 48) ≤ 7 / 48 := by
        have := toR_ratLo_le (p := 7) (q := 48) (by decide); norm_num at this; exact this
      have hal0 : 0 ≤ toR (ratLo 7 48) := by
        rw [← toR_zero]; exact toR_le_toR (by decide)
      have hL_eq : L = ratLo 3 32 + divFloor sLo 48 + divFloor (7 * s2l) 96 +
          psi3IvLo B.aLo B.aHi + psi3IvLo B.bLo B.bHi + psi3IvLo B.cLo B.cHi +
          divFloor (7 * B.kLo) 48 - divCeil (3 * qcol0) 8 := by
        dsimp only [L, lTriple]
        rw [hrc_false]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (if qcol0 < 0 then (false, 0, 0) else (true, _, ratLo 7 48)).2.1 = _
        rw [if_neg hqc_ok]
      have hA_eq : alpha = ratLo 7 48 := by
        dsimp only [alpha, lTriple]
        rw [hrc_false]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (if qcol0 < 0 then (false, 0, 0) else (true, _, ratLo 7 48)).2.2 = _
        rw [if_neg hqc_ok]
      rw [hL_eq, hA_eq]
      refine ⟨hal0, ?_⟩
      rw [toR_sub]; simp only [toR_add]
      have hr3 := toR_ratLo_le (p := 3) (q := 32) (by decide); norm_num at hr3
      have hsfl := toR_divFloor_le (n := sLo) (d := 48) (by decide); norm_num at hsfl
      have hs2fl := toR_divFloor_le (n := 7 * s2l) (d := 96) (by decide)
      rw [toR_mul_int] at hs2fl; norm_num at hs2fl
      have hp3a := psi3IvLo_sound ha0 haS ha1 ha2
      have hp3b := psi3IvLo_sound hb0 hbS hb1 hb2
      have hp3c := psi3IvLo_sound hc0 hcS hc1 hc2
      have hkfl := toR_divFloor_le (n := 7 * B.kLo) (d := 48) (by decide)
      rw [toR_mul_int] at hkfl; norm_num at hkfl
      have hqcl := toR_le_divCeil (n := 3 * qcol0) (d := 8) (by decide)
      rw [toR_mul_int] at hqcl; norm_num at hqcl
      have hmul := mul_le_mul_of_nonneg_right hal hKdiff
      linarith only [hL3, hr3, hsfl, hs1, hs2fl, hs2l, hp3a, hp3b, hp3c, hkfl, hqcl, hmul]
  -- 4. Combine L and P(Z) (either plain !kLin or K-linearized kLin)!
  change (if !lTriple.1 || lTriple.2.1 ≤ 0 then false else _) = true at hck
  have hl_guard : (!lTriple.1 || lTriple.2.1 ≤ 0) = false := by
    simp [hlOk.1, show ¬(lTriple.2.1 ≤ 0) by omega]
  rw [hl_guard] at hck; simp only [Bool.false_eq_true, ↓reduceIte] at hck
  set detTerm := divCeil ((SCALE + sHi) * detHi) (4 * SCALE)
  set e2Lo := mulLo B.aLo B.bLo + mulLo B.aLo B.cLo + mulLo B.bLo B.cLo
  have hdetTerm_ge : (1 + s) / 4 * Z.det ≤ toR detTerm := by
    have h1 : (1 + s) * Z.det ≤ toR (SCALE + sHi) * toR detHi := by
      rw [toR_add, toR_scale]
      exact mul_le_mul (by linarith only [hs2]) hdet_bound hdet_nn (by linarith only [hs2, hcn, hcb, hba])
    have h2 := toR_le_divCeil_mul (a := SCALE + sHi) (b := detHi) (d := 4) (by decide)
    simp only [Int.cast_ofNat] at h2
    dsimp only [detTerm]; linarith only [h1, h2]
  have he2Lo_le : toR e2Lo ≤ a * b + a * c + b * c := by
    dsimp only [e2Lo]; rw [toR_add, toR_add]
    have h1 : toR (mulLo B.aLo B.bLo) ≤ a * b := by
      nlinarith only [hhaLo0, hhbLo0, ha1, hb1, toR_mulLo_le B.aLo B.bLo]
    have h2 : toR (mulLo B.aLo B.cLo) ≤ a * c := by
      nlinarith only [hhaLo0, hhcLo0, ha1, hc1, toR_mulLo_le B.aLo B.cLo]
    have h3 : toR (mulLo B.bLo B.cLo) ≤ b * c := by
      nlinarith only [hhbLo0, hhcLo0, hb1, hc1, toR_mulLo_le B.bLo B.cLo]
    linarith only [h1, h2, h3]
  have hPZ := per_AAT_le_newton hA
  change (A * Aᵀ).permanent ≤
      3 / 32 + frobNormSq Z / 16 + (3 * frobNormSq Z ^ 2 - (s ^ 2 - frobNormSq Z) ^ 2) / 32 +
      (1 + s) / 4 * Z.det +
      ((c / 2 - 3 / 4 * (a ^ 2 + b ^ 2)) * d ^ 2 +
       (b / 2 - 3 / 4 * (a ^ 2 + c ^ 2)) * e ^ 2 +
       (a / 2 - 3 / 4 * (b ^ 2 + c ^ 2)) * f ^ 2) at hPZ
  rw [← hu_frob] at hPZ
  rcases hToff_perm with ⟨x1, x2, x3, hx1a, hx1b, hx2a, hx2b, hx3a, hxsum, hToff_lin⟩
  have hW12R : toR W2 ≤ toR W1 := toR_le_toR hW_ord.1
  have hW23R : toR W3 ≤ toR W2 := toR_le_toR hW_ord.2
  cases kLin
  · -- kLin = false: plain 32 * mulLo L L > 3 * pZHi
    simp only [Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hck
    set smul := max 0 (max (s2l - uHi) (2 * e2Lo - B.kHi))
    set polyHi := 3 * mulHi uHi uHi - mulLo smul smul
    set Slo := divFloor B.kLo 2
    set Shi := divCeil B.kHi 2
    set toffHi := mulHi (W1 - W2) (min U1 Shi) + mulHi (W2 - W3) (min (U1 + U2) Shi) +
      mulHi W3 (if W3 ≥ 0 then Shi else Slo)
    set pZHi := ratHi 3 32 + divCeil uHi 16 + divCeil polyHi 32 + detTerm + toffHi
    have hsmul : 0 ≤ toR smul ∧ toR smul ≤ s ^ 2 - u := by
      dsimp only [smul]; rw [toR_max, toR_max, toR_zero, toR_sub, toR_sub, toR_mul_int]
      push_cast
      have hid : s ^ 2 - u = 2 * (a * b + a * c + b * c) - K := by dsimp only [s, u, D]; ring
      refine ⟨le_max_left _ _, max_le (by linarith only [hid, hKe2])
        (max_le (by linarith only [hs2l, hu2]) (by linarith only [hid, he2Lo_le, hk2]))⟩
    have hpoly : 3 * u ^ 2 - (s ^ 2 - u) ^ 2 ≤ toR polyHi := by
      dsimp only [polyHi]; rw [toR_sub, toR_mul_int]; push_cast
      have h1 : u ^ 2 ≤ toR (mulHi uHi uHi) := by
        have hu_nn : 0 ≤ u := by dsimp only [u, D]; linarith only [sq_nonneg a, sq_nonneg b, sq_nonneg c, hKn]
        nlinarith only [hu_nn, hu2, toR_le_mulHi uHi uHi]
      have h2 : toR (mulLo smul smul) ≤ (s ^ 2 - u) ^ 2 := by
        nlinarith only [toR_mulLo_le smul smul, hsmul.1, hsmul.2]
      linarith only [h1, h2]
    have hSlo : toR Slo ≤ x1 + x2 + x3 := by
      rw [hxsum]; have := toR_divFloor_le (n := B.kLo) (d := 2) (by decide); norm_num at this; linarith only [this, hk1]
    have hShi : x1 + x2 + x3 ≤ toR Shi := by
      rw [hxsum]; have := toR_le_divCeil (n := B.kHi) (d := 2) (by decide); norm_num at this; linarith only [this, hk2]
    have htoff : toR W1 * x1 + toR W2 * x2 + toR W3 * x3 ≤ toR toffHi := by
      have hab := abel_sum3_le hW12R hW23R hx1a hx1b hx2a hx2b hx3a hSlo hShi
      dsimp only [toffHi]; rw [toR_add, toR_add]
      have h1 := toR_le_mulHi (W1 - W2) (min U1 Shi)
      rw [toR_sub, toR_min] at h1
      have h2 := toR_le_mulHi (W2 - W3) (min (U1 + U2) Shi)
      rw [toR_sub, toR_min, toR_add] at h2
      have h3 : toR W3 * (if 0 ≤ toR W3 then toR Shi else toR Slo) ≤
          toR (mulHi W3 (if W3 ≥ 0 then Shi else Slo)) := by
        split_ifs with h1' h2' h3'
        · exact toR_le_mulHi W3 Shi
        · exfalso; have : 0 ≤ W3 := by
            by_contra hlt; push Not at hlt; have := toR_lt_toR hlt; rw [toR_zero] at this; linarith only [h1', this]
          omega
        · exfalso; have := toR_le_toR h3'; rw [toR_zero] at this; linarith only [h1', this]
        · exact toR_le_mulHi W3 Slo
      linarith only [hab, h1, h2, h3]
    have hpZ_le : (A * Aᵀ).permanent ≤ toR pZHi := by
      dsimp only [pZHi]; simp only [toR_add]
      have hr := toR_le_ratHi (p := 3) (q := 32) (by decide); norm_num at hr
      have hu16 := toR_le_divCeil (n := uHi) (d := 16) (by decide); norm_num at hu16
      have hp32 := toR_le_divCeil (n := polyHi) (d := 32) (by decide); norm_num at hp32
      linarith only [hPZ, hr, hu16, hu2, hp32, hpoly, hdetTerm_ge, hToff_lin, htoff]
    have hA_ge : toR L ≤ A.permanent := by
      have : 0 ≤ toR alpha * (K - toR B.kLo) := mul_nonneg hL_bound.1 (by linarith only [hk1])
      linarith only [hL_bound.2, this]
    have hgap : toR (3 * pZHi) < toR (32 * mulLo L L) := toR_lt_toR hck
    rw [toR_mul_int, toR_mul_int] at hgap; norm_num at hgap
    have hL2 : toR (mulLo L L) ≤ A.permanent ^ 2 := by
      nlinarith only [hL_pos, hA_ge, toR_mulLo_le L L]
    linarith only [hgap, hpZ_le, hL2]
  · -- kLin = true: K-linearized gap!
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hck
    set u0Hi := min (Dhi + B.kLo) umHi
    set smul0 := max 0 (max (s2l - u0Hi) (2 * e2Lo - B.kLo))
    set poly0Hi := 3 * mulHi u0Hi u0Hi - mulLo smul0 smul0
    set polySlope := divCeil (2 * (u0Hi + uHi) + 2 * s2h) 32
    set SloPt := divFloor B.kLo 2
    set ShiPt := divCeil B.kLo 2
    set toffKlo := mulHi (W1 - W2) (min U1 ShiPt) +
      mulHi (W2 - W3) (min (U1 + U2) ShiPt) +
      mulHi W3 (if W3 ≥ 0 then ShiPt else SloPt)
    set slopeS := if SloPt ≥ U1 + U2 then W3 else if SloPt ≥ U1 then W2 else W1
    set pZKlo := ratHi 3 32 + divCeil u0Hi 16 + divCeil poly0Hi 32 + detTerm + toffKlo
    set pZKslope := ratHi 1 16 + polySlope + divCeil slopeS 2
    set baseG := 32 * mulLo L L - 3 * pZKlo
    set slopeG := 64 * mulLo L alpha - 3 * pZKslope
    set δ := K - toR B.kLo
    have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith only [hk1]
    have hδ_le : δ ≤ toR (B.kHi - B.kLo) := by dsimp only [δ]; rw [toR_sub]; linarith only [hk2]
    set u0 := D + toR B.kLo
    have hu0_nn : 0 ≤ u0 := by
      have hkLoR : 0 ≤ toR B.kLo := by rw [← toR_zero]; exact toR_le_toR hk0
      dsimp only [u0, D]; linarith only [sq_nonneg a, sq_nonneg b, sq_nonneg c, hkLoR]
    have hu0_le : u0 ≤ toR u0Hi := by
      dsimp only [u0Hi]; rw [toR_min, toR_add]; apply le_min
      · dsimp only [u0]; linarith only [hD2]
      · have h1 : u0 ≤ u := by dsimp only [u0, u]; linarith only [hk1]
        exact h1.trans (humax.trans (uMaxHi_sound (by dsimp only [s]; linarith only [hcn, hcb, hba]) hs2))
    have hsmul0 : 0 ≤ toR smul0 ∧ toR smul0 ≤ s ^ 2 - u0 := by
      dsimp only [smul0]; rw [toR_max, toR_max, toR_zero, toR_sub, toR_sub, toR_mul_int]
      push_cast
      have hid : s ^ 2 - u0 = 2 * (a * b + a * c + b * c) - toR B.kLo := by
        dsimp only [s, u0, D]; ring
      have h0 : 0 ≤ s ^ 2 - u0 := by
        have hku : s ^ 2 - u0 = (s ^ 2 - u) + δ := by dsimp only [u, u0, δ]; ring
        have hsu : 0 ≤ s ^ 2 - u := by
          have : s ^ 2 - u = 2 * (a * b + a * c + b * c) - K := by dsimp only [s, u, D]; ring
          linarith only [this, hKe2]
        linarith only [hku, hsu, hδ0]
      exact ⟨le_max_left _ _, max_le h0 (max_le (by linarith only [hs2l, hu0_le])
        (by linarith only [hid, he2Lo_le]))⟩
    have hpoly_lin : 3 * u ^ 2 - (s ^ 2 - u) ^ 2 ≤
        toR poly0Hi + (2 * (toR u0Hi + toR uHi) + 2 * toR s2h) * δ := by
      have hdiff : (3 * u ^ 2 - (s ^ 2 - u) ^ 2) - (3 * u0 ^ 2 - (s ^ 2 - u0) ^ 2) =
          (2 * (u0 + u) + 2 * s ^ 2) * δ := by
        dsimp only [u, u0, δ]; ring
      have hp0 : 3 * u0 ^ 2 - (s ^ 2 - u0) ^ 2 ≤ toR poly0Hi := by
        dsimp only [poly0Hi]; rw [toR_sub, toR_mul_int]; push_cast
        have h1 : u0 ^ 2 ≤ toR (mulHi u0Hi u0Hi) := by nlinarith only [hu0_nn, hu0_le, toR_le_mulHi u0Hi u0Hi]
        have h2 : toR (mulLo smul0 smul0) ≤ (s ^ 2 - u0) ^ 2 := by
          nlinarith only [toR_mulLo_le smul0 smul0, hsmul0.1, hsmul0.2]
        linarith only [h1, h2]
      have hcoeff : 2 * (u0 + u) + 2 * s ^ 2 ≤ 2 * (toR u0Hi + toR uHi) + 2 * toR s2h := by
        linarith only [hu0_le, hu2, hs2h]
      have hmul := mul_le_mul_of_nonneg_right hcoeff hδ0
      linarith only [hdiff, hp0, hmul]
    -- Linearized Toff bound via abel_sum3_slope_le at S0 = toR B.kLo / 2
    set S0 := toR B.kLo / 2
    have hSloPt : toR SloPt ≤ S0 := by
      dsimp only [SloPt, S0]; have := toR_divFloor_le (n := B.kLo) (d := 2) (by decide); norm_num at this; exact this
    have hShiPt : S0 ≤ toR ShiPt := by
      dsimp only [ShiPt, S0]; have := toR_le_divCeil (n := B.kLo) (d := 2) (by decide); norm_num at this; exact this
    have hToff_lin2 : toR W1 * x1 + toR W2 * x2 + toR W3 * x3 ≤
        toR toffKlo + toR (divCeil slopeS 2) * δ := by
      have hab := abel_sum3_slope_le (S0 := S0) hW12R hW23R (le_trans hx1a hx1b) (le_trans hx2a hx2b)
        hx1a hx1b hx2a hx2b hx3a (by rw [hxsum]; dsimp only [S0]; linarith only [hk1])
      have hbase_le : (toR W1 - toR W2) * min (toR U1) S0 +
          (toR W2 - toR W3) * min (toR U1 + toR U2) S0 + toR W3 * S0 ≤ toR toffKlo := by
        dsimp only [toffKlo]; rw [toR_add, toR_add]
        have h1 : (toR W1 - toR W2) * min (toR U1) S0 ≤ toR (mulHi (W1 - W2) (min U1 ShiPt)) := by
          have ha := mul_le_mul_of_nonneg_left (min_le_min_left (toR U1) hShiPt) (sub_nonneg.mpr hW12R)
          have hb := toR_le_mulHi (W1 - W2) (min U1 ShiPt)
          rw [toR_sub, toR_min] at hb; linarith only [ha, hb]
        have h2 : (toR W2 - toR W3) * min (toR U1 + toR U2) S0 ≤
            toR (mulHi (W2 - W3) (min (U1 + U2) ShiPt)) := by
          have ha := mul_le_mul_of_nonneg_left (min_le_min_left (toR U1 + toR U2) hShiPt)
            (sub_nonneg.mpr hW23R)
          have hb := toR_le_mulHi (W2 - W3) (min (U1 + U2) ShiPt)
          rw [toR_sub, toR_min, toR_add] at hb; linarith only [ha, hb]
        have h3 : toR W3 * S0 ≤ toR (mulHi W3 (if W3 ≥ 0 then ShiPt else SloPt)) := by
          split_ifs with hw3
          · have hw3R : 0 ≤ toR W3 := by rw [← toR_zero]; exact toR_le_toR hw3
            exact (mul_le_mul_of_nonneg_left hShiPt hw3R).trans (toR_le_mulHi W3 ShiPt)
          · have hw3R : toR W3 ≤ 0 := by
              rw [← toR_zero]; exact toR_le_toR (by omega)
            exact (mul_le_mul_of_nonpos_left hSloPt hw3R).trans (toR_le_mulHi W3 SloPt)
        linarith only [h1, h2, h3]
      have hslope_le : (if toR U1 + toR U2 ≤ S0 then toR W3
          else if toR U1 ≤ S0 then toR W2 else toR W1) ≤ toR slopeS := by
        dsimp only [slopeS]
        by_cases hA1 : toR U1 + toR U2 ≤ S0
        · rw [if_pos hA1]
          split_ifs
          · exact le_rfl
          · exact hW23R
          · exact hW23R.trans hW12R
        · rw [if_neg hA1]
          by_cases hA2 : toR U1 ≤ S0
          · rw [if_pos hA2]
            split_ifs with hs1 _
            · exfalso
              have := toR_le_toR hs1; rw [toR_add] at this; linarith only [this, hSloPt, hA1]
            · exact le_rfl
            · exact hW12R
          · rw [if_neg hA2]
            split_ifs with hs1 hs2
            · exfalso
              have := toR_le_toR hs1; rw [toR_add] at this
              have hU2nn : 0 ≤ toR U2 := le_trans hx2a hx2b
              linarith only [this, hSloPt, hA2, hU2nn]
            · exfalso
              have := toR_le_toR hs2; linarith only [this, hSloPt, hA2]
            · exact le_rfl
      have hSdiff : x1 + x2 + x3 - S0 = δ / 2 := by rw [hxsum]; dsimp only [S0, δ]; ring
      have hceil_s := toR_le_divCeil (n := slopeS) (d := 2) (by decide); simp only [Int.cast_ofNat] at hceil_s
      rw [hSdiff] at hab
      have hmul1 := mul_le_mul_of_nonneg_right hslope_le (by linarith only [hδ0] : 0 ≤ δ / 2)
      have hmul2 := mul_le_mul_of_nonneg_right hceil_s hδ0
      linarith only [hab, hbase_le, hmul1, hmul2]
    have hpZ_lin : (A * Aᵀ).permanent ≤ toR pZKlo + toR pZKslope * δ := by
      dsimp only [pZKlo, pZKslope]; simp only [toR_add]
      have hr3 := toR_le_ratHi (p := 3) (q := 32) (by decide); norm_num at hr3
      have hr1 := toR_le_ratHi (p := 1) (q := 16) (by decide); norm_num at hr1
      have hu0c := toR_le_divCeil (n := u0Hi) (d := 16) (by decide); simp only [Int.cast_ofNat] at hu0c
      have hp0c := toR_le_divCeil (n := poly0Hi) (d := 32) (by decide); simp only [Int.cast_ofNat] at hp0c
      have hpsc := toR_le_divCeil (n := 2 * (u0Hi + uHi) + 2 * s2h) (d := 32) (by decide)
      rw [toR_add, toR_mul_int, toR_add, toR_mul_int] at hpsc; simp only [Int.cast_ofNat] at hpsc
      have hu_eq : u = u0 + δ := by dsimp only [u, u0, δ]; ring
      have hpoly_div : (3 * u ^ 2 - (s ^ 2 - u) ^ 2) / 32 ≤
          toR (divCeil poly0Hi 32) + toR polySlope * δ := by
        dsimp only [polySlope]
        have hmul := mul_le_mul_of_nonneg_right hpsc hδ0
        linarith only [hpoly_lin, hp0c, hmul]
      have hmul1 := mul_le_mul_of_nonneg_right hr1 hδ0
      linarith only [hPZ, hr3, hu0c, hu0_le, hu_eq, hmul1, hpoly_div, hdetTerm_ge, hToff_lin, hToff_lin2]
    have hL2_lin : 32 * toR (mulLo L L) + 64 * toR (mulLo L alpha) * δ ≤ 32 * A.permanent ^ 2 := by
      have hLb2 : toR L + toR alpha * δ ≤ A.permanent := hL_bound.2
      have h1 : (toR L + toR alpha * δ) ^ 2 ≤ A.permanent ^ 2 := by
        have hpos : 0 ≤ toR L + toR alpha * δ := by nlinarith only [hL_pos, hL_bound.1, hδ0]
        nlinarith only [hpos, hLb2]
      have hexp : (toR L + toR alpha * δ) ^ 2 =
          toR L * toR L + 2 * (toR L * toR alpha * δ) + (toR alpha * δ) ^ 2 := by ring
      have h2 := toR_mulLo_le L L
      have h3 := toR_mulLo_le L alpha
      have hmul3 := mul_le_mul_of_nonneg_right h3 hδ0
      linarith only [h1, hexp, h2, hmul3, sq_nonneg (toR alpha * δ)]
    have hgap_R : toR baseG + toR slopeG * δ ≤ 32 * A.permanent ^ 2 - 3 * (A * Aᵀ).permanent := by
      dsimp only [baseG, slopeG]; rw [toR_sub, toR_sub, toR_mul_int, toR_mul_int, toR_mul_int, toR_mul_int]
      push_cast; linarith only [hL2_lin, hpZ_lin]
    have hg_pos : 0 < toR (if slopeG ≥ 0 then baseG else baseG + mulLo slopeG (B.kHi - B.kLo)) := by
      rw [← toR_zero]; exact toR_lt_toR hck
    split_ifs at hg_pos with hsl
    · have hslR : 0 ≤ toR slopeG := by rw [← toR_zero]; exact toR_le_toR hsl
      have hmul := mul_le_mul_of_nonneg_right hslR hδ0
      linarith only [hg_pos, hgap_R, hmul]
    · have hslR : toR slopeG ≤ 0 := by rw [← toR_zero]; exact toR_le_toR (by omega)
      rw [toR_add] at hg_pos
      have hm := toR_mulLo_le slopeG (B.kHi - B.kLo)
      have hmul1 : toR slopeG * toR (B.kHi - B.kLo) ≤ toR slopeG * δ :=
        mul_le_mul_of_nonpos_left hδ_le hslR
      linarith only [hg_pos, hm, hmul1, hgap_R]

/-- **Main Soundness Theorem (`checkTree_sound`):**
If `checkTree t B = true`, then EVERY matrix `A` satisfying `FeasibleIn B A`
satisfies strictly `3 * (A * Aᵀ).permanent < 32 * A.permanent ^ 2`. -/
theorem checkTree_sound (t : CertTree) :
    ∀ (B : Box4) (A : Matrix (Fin 4) (Fin 4) ℝ),
      checkTree t B = true → FeasibleIn B A →
      3 * (A * Aᵀ).permanent < 32 * A.permanent ^ 2 := by
  induction t with
  | pruneEmpty =>
    intro B A hck hF
    exact False.elim (not_feasible_of_isEmptyBox hck (tighten1_sound hF))
  | pruneU =>
    intro B A hck hF
    have hF' := tighten1_sound hF
    unfold checkTree at hck; dsimp only at hck
    set B' := tighten1 B
    have hok : ¬(isEmptyBox B' || B'.aLo < 0 || B'.aHi > SCALE || B'.bLo < 0 || B'.bHi > SCALE ||
        B'.cLo < 0 || B'.cHi > SCALE || B'.kLo < 0) = true := by
      intro h; rw [h] at hck; simp at hck
    rw [Bool.eq_false_iff.mpr hok] at hck; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hck
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨_, ha0⟩, haS⟩, hb0⟩, hbS⟩, hc0⟩, hcS⟩, hk0⟩
    have hdb := box_derived_bounds hF' ha0 haS hb0 hbS hc0 hcS hk0
    have hlt := toR_lt_toR hck
    linarith [hdb.2.2.2.2.1, hdb.2.2.2.2.2.1]
  | pruneDet2 alt =>
    intro B A hck hF
    have hF' := tighten1_sound hF
    unfold checkTree at hck; dsimp only at hck
    set B' := tighten1 B
    have hok : ¬(isEmptyBox B' || B'.aLo < 0 || B'.aHi > SCALE || B'.bLo < 0 || B'.bHi > SCALE ||
        B'.cLo < 0 || B'.cHi > SCALE || B'.kLo < 0) = true := by
      intro h; rw [h] at hck; simp at hck
    rw [Bool.eq_false_iff.mpr hok] at hck; simp only [Bool.false_eq_true, ↓reduceIte] at hck
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨_, ha0⟩, haS⟩, hb0⟩, hbS⟩, hc0⟩, hcS⟩, hk0⟩
    have hdb := box_derived_bounds hF' ha0 haS hb0 hbS hc0 hcS hk0
    have hbas := feasible_basic hF'
    dsimp only at hbas hdb
    rcases hF' with ⟨_, _, _, _, ha1, ha2, hb1, hb2, hc1, hc2, hk1, _⟩
    rcases hbas with ⟨hcn, hcb, hba, han, _, _, _, _, _, _, _, _, _, _, _, _, hdet_nn, _, hdet_1s, _⟩
    rcases hdb with ⟨hs1, hs2, _, _, hu1, _, _, _, habc_hi, _⟩
    set Z := walshBlock A * (walshBlock A)ᵀ
    set a := Z 0 0; set b := Z 1 1; set c := Z 2 2
    set s := a + b + c; set D := a ^ 2 + b ^ 2 + c ^ 2
    set K := 2 * ((Z 0 1) ^ 2 + (Z 0 2) ^ 2 + (Z 1 2) ^ 2); set u := D + K
    cases alt
    · simp only [Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hck
      set sLo := B'.aLo + B'.bLo + B'.cLo; set sHi := B'.aHi + B'.bHi + B'.cHi
      set Dlo := mulLo B'.aLo B'.aLo + mulLo B'.bLo B'.bLo + mulLo B'.cLo B'.cLo
      set uLo := max (Dlo + B'.kLo) (divFloor (sLo * sLo) (3 * SCALE))
      set sm1 := max (Int.natAbs (sLo - SCALE) : Int) (Int.natAbs (sHi - SCALE) : Int)
      have hsm1_ge : |s - 1| ≤ toR sm1 := by
        have hlo_abs : -(toR sm1) ≤ toR sLo - 1 := by
          have h1 : (Int.natAbs (sLo - SCALE) : Int) ≤ sm1 := le_max_left _ _
          have h2 : -(sm1 : Int) ≤ sLo - SCALE := by omega
          have h3 := toR_le_toR h2; rw [toR_neg, toR_sub, toR_scale] at h3; exact h3
        have hhi_abs : toR sHi - 1 ≤ toR sm1 := by
          have h1 : (Int.natAbs (sHi - SCALE) : Int) ≤ sm1 := le_max_right _ _
          have h2 : sHi - SCALE ≤ sm1 := by omega
          have h3 := toR_le_toR h2; rw [toR_sub, toR_scale] at h3; exact h3
        rw [abs_le]; constructor <;> linarith only [hs1, hs2, hlo_abs, hhi_abs]
      have hsm1_sq : (s - 1) ^ 2 ≤ toR (mulHi sm1 sm1) := by
        have h1 : (s - 1) ^ 2 = |s - 1| ^ 2 := (sq_abs _).symm
        rw [h1]
        have h2 : |s - 1| ^ 2 ≤ (toR sm1) ^ 2 := by nlinarith only [hsm1_ge, abs_nonneg (s - 1)]
        nlinarith only [h2, toR_le_mulHi sm1 sm1]
      have hceil := toR_le_divCeil (n := mulHi sm1 sm1 + SCALE - uLo) (d := 2) (by decide)
      rw [toR_sub, toR_add, toR_scale] at hceil; norm_num at hceil
      have hlt := toR_lt_toR hck; rw [toR_zero] at hlt
      have hid : 1 - s + (s ^ 2 - u) / 2 = ((s - 1) ^ 2 + 1 - u) / 2 := by ring
      linarith only [hdet_nn, hdet_1s, hid, hsm1_sq, hceil, hu1, hlt]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hck
      have h1a : 0 ≤ 1 - a := by linarith only [han]
      have h1b : 0 ≤ 1 - b := by linarith only [han, hba]
      have h1c : 0 ≤ 1 - c := by linarith only [han, hba, hcb]
      have hp12 : (1 - a) * (1 - b) ≤ toR (mulHi (SCALE - B'.aLo) (SCALE - B'.bLo)) := by
        have h1 : 1 - a ≤ toR (SCALE - B'.aLo) := by rw [toR_sub, toR_scale]; linarith only [ha1]
        have h2 : 1 - b ≤ toR (SCALE - B'.bLo) := by rw [toR_sub, toR_scale]; linarith only [hb1]
        exact (mul_le_mul h1 h2 h1b (h1a.trans h1)).trans (toR_le_mulHi _ _)
      have hp123 : (1 - a) * (1 - b) * (1 - c) ≤
          toR (mulHi (mulHi (SCALE - B'.aLo) (SCALE - B'.bLo)) (SCALE - B'.cLo)) := by
        have h3 : 1 - c ≤ toR (SCALE - B'.cLo) := by rw [toR_sub, toR_scale]; linarith only [hc1]
        exact (mul_le_mul hp12 h3 h1c (le_trans (mul_nonneg h1a h1b) hp12)).trans (toR_le_mulHi _ _)
      have hfl := toR_divFloor_le (n := B'.kLo) (d := 2) (by decide); norm_num at hfl
      have hlt := toR_lt_toR hck
      rw [toR_sub, toR_add, toR_zero] at hlt
      have hid : 1 - s + (s ^ 2 - u) / 2 = (1 - a) * (1 - b) * (1 - c) + a * b * c - K / 2 := by
        dsimp only [s, u, D]; ring
      linarith only [hdet_nn, hdet_1s, hid, hp123, habc_hi, hfl, hk1, hlt]
  | prunePhi1 rcWit =>
    intro B A hck hF
    have hF' := tighten1_sound hF
    unfold checkTree at hck; dsimp only at hck
    set B' := tighten1 B
    have hok : ¬(isEmptyBox B' || B'.aLo < 0 || B'.aHi > SCALE || B'.bLo < 0 || B'.bHi > SCALE ||
        B'.cLo < 0 || B'.cHi > SCALE || B'.kLo < 0) = true := by
      intro h; rw [h] at hck; simp at hck
    rw [Bool.eq_false_iff.mpr hok] at hck; simp only [Bool.false_eq_true, ↓reduceIte] at hck
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨_, ha0⟩, haS⟩, hb0⟩, hbS⟩, hc0⟩, hcS⟩, hk0⟩
    have hdb := box_derived_bounds hF' ha0 haS hb0 hbS hc0 hcS hk0
    have hbas := feasible_basic hF'
    dsimp only at hbas hdb
    set sLo := B'.aLo + B'.bLo + B'.cLo; set sHi := B'.aHi + B'.bHi + B'.cHi
    set Dhi := mulHi B'.aHi B'.aHi + mulHi B'.bHi B'.bHi + mulHi B'.cHi B'.cHi
    set uHi := min (Dhi + B'.kHi) (uMaxHi sHi)
    set s2l := mulLo sLo sLo
    set discC := min (max 0 (6 * uHi - 2 * s2l)) (2 * maxSpreadHi B' + 6 * B'.kHi)
    have hrc_ok : ¬(rcWit < 0 || rcWit * rcWit < discC * SCALE) = true := by
      intro h; rw [h] at hck; simp at hck
    rw [Bool.eq_false_iff.mpr hrc_ok] at hck
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hck
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hrc_ok
    rcases hrc_ok with ⟨hrc_nn, hrc_sq⟩
    have hrcR_nn : 0 ≤ toR rcWit := by rw [← toR_zero]; exact toR_le_toR hrc_nn
    have hrc_sqR : toR discC ≤ (toR rcWit) ^ 2 := by
      unfold toR
      have hcast : ((discC * SCALE : Int) : ℝ) ≤ ((rcWit * rcWit : Int) : ℝ) := by exact_mod_cast hrc_sq
      rw [div_pow, div_le_div_iff₀ scale_pos_R (sq_pos_of_pos scale_pos_R)]
      push_cast at hcast ⊢
      rw [sq, sq]
      linarith only [mul_le_mul_of_nonneg_right hcast (by norm_num : (0 : ℝ) ≤ 1048576)]
    rcases hbas with ⟨_, _, _, _, _, hs_frob, hu_frob, _⟩
    rcases hdb with ⟨hs1, hs2, _, _, _, _, _, _, _, hdiscC_hi⟩
    set Cmax := min SCALE (divCeil (sHi + rcWit) 3)
    have hCmax_ge : ∀ j : Fin 3, (∑ i : Fin 3, (walshBlock A i j) ^ 2) ≤ toR Cmax := by
      intro j
      have hA := hF'.1
      have hle1 : (∑ i : Fin 3, (walshBlock A i j) ^ 2) ≤ 1 := by
        have hl1 := walsh_l1_col hA j
        have hsq : (∑ i : Fin 3, (walshBlock A i j) ^ 2) =
            |walshBlock A 0 j|^2 + |walshBlock A 1 j|^2 + |walshBlock A 2 j|^2 := by
          simp [Fin.sum_univ_three, sq_abs]
        rw [hsq]; nlinarith only [hl1, abs_nonneg (walshBlock A 0 j), abs_nonneg (walshBlock A 1 j),
          abs_nonneg (walshBlock A 2 j)]
      have hle2 : (∑ i : Fin 3, (walshBlock A i j) ^ 2) ≤
          (frobNormSq (walshBlock A) + toR rcWit) / 3 :=
        col_sq_norm_le_Cmax (walshBlock A) (toR rcWit) hrcR_nn
          (by rw [← hu_frob, ← hs_frob]; exact hdiscC_hi.trans hrc_sqR) j
      dsimp only [Cmax]; rw [toR_min, toR_scale]
      apply le_min hle1
      have hceil := toR_le_divCeil (n := sHi + rcWit) (d := 3) (by decide)
      rw [toR_add] at hceil; norm_num at hceil; linarith only [hle2, hs_frob, hs2, hceil]
    have hsumC : (∑ i : Fin 3, (walshBlock A i 0) ^ 2) +
        (∑ i : Fin 3, (walshBlock A i 1) ^ 2) +
        (∑ i : Fin 3, (walshBlock A i 2) ^ 2) = frobNormSq (walshBlock A) := by
      simp only [frobNormSq, Fin.sum_univ_three]; ring
    have hlt := toR_lt_toR hck
    rw [toR_mul_int] at hlt; norm_num at hlt
    linarith only [hCmax_ge 0, hCmax_ge 1, hCmax_ge 2, hsumC, hs_frob, hs1, hlt]
  | leaf lMode detMode kLin toffPerm dlWit rcWit =>
    intro B A hck hF
    exact checkLeaf_sound hck (tighten1_sound hF)
  | split dim mid l r ihl ihr =>
    intro B A hck hF
    have hF' := tighten1_sound hF
    unfold checkTree at hck
    simp only [Bool.and_eq_true] at hck
    set B' := tighten1 B
    set Z := walshBlock A * (walshBlock A)ᵀ
    set a := Z 0 0; set b := Z 1 1; set c := Z 2 2
    set K := 2 * ((Z 0 1) ^ 2 + (Z 0 2) ^ 2 + (Z 1 2) ^ 2)
    rcases dim with _ | _ | _ | d
    · rcases le_total a (toR mid) with h | h
      · exact ihl (splitLeft B' 0 mid) A hck.1
          ⟨hF'.1, hF'.2.1, hF'.2.2.1, hF'.2.2.2.1, hF'.2.2.2.2.1, h, hF'.2.2.2.2.2.2⟩
      · exact ihr (splitRight B' 0 mid) A hck.2
          ⟨hF'.1, hF'.2.1, hF'.2.2.1, hF'.2.2.2.1, h, hF'.2.2.2.2.2.1, hF'.2.2.2.2.2.2⟩
    · rcases le_total b (toR mid) with h | h
      · exact ihl (splitLeft B' 1 mid) A hck.1
          ⟨hF'.1, hF'.2.1, hF'.2.2.1, hF'.2.2.2.1, hF'.2.2.2.2.1, hF'.2.2.2.2.2.1,
            hF'.2.2.2.2.2.2.1, h, hF'.2.2.2.2.2.2.2.2⟩
      · exact ihr (splitRight B' 1 mid) A hck.2
          ⟨hF'.1, hF'.2.1, hF'.2.2.1, hF'.2.2.2.1, hF'.2.2.2.2.1, hF'.2.2.2.2.2.1,
            h, hF'.2.2.2.2.2.2.2.1, hF'.2.2.2.2.2.2.2.2⟩
    · rcases le_total c (toR mid) with h | h
      · exact ihl (splitLeft B' 2 mid) A hck.1
          ⟨hF'.1, hF'.2.1, hF'.2.2.1, hF'.2.2.2.1, hF'.2.2.2.2.1, hF'.2.2.2.2.2.1,
            hF'.2.2.2.2.2.2.1, hF'.2.2.2.2.2.2.2.1, hF'.2.2.2.2.2.2.2.2.1, h,
            hF'.2.2.2.2.2.2.2.2.2.2⟩
      · exact ihr (splitRight B' 2 mid) A hck.2
          ⟨hF'.1, hF'.2.1, hF'.2.2.1, hF'.2.2.2.1, hF'.2.2.2.2.1, hF'.2.2.2.2.2.1,
            hF'.2.2.2.2.2.2.1, hF'.2.2.2.2.2.2.2.1, h, hF'.2.2.2.2.2.2.2.2.2.1,
            hF'.2.2.2.2.2.2.2.2.2.2⟩
    · rcases le_total K (toR mid) with h | h
      · exact ihl (splitLeft B' (d + 3) mid) A hck.1
          ⟨hF'.1, hF'.2.1, hF'.2.2.1, hF'.2.2.2.1, hF'.2.2.2.2.1, hF'.2.2.2.2.2.1,
            hF'.2.2.2.2.2.2.1, hF'.2.2.2.2.2.2.2.1, hF'.2.2.2.2.2.2.2.2.1, hF'.2.2.2.2.2.2.2.2.2.1,
            hF'.2.2.2.2.2.2.2.2.2.2.1, h⟩
      · exact ihr (splitRight B' (d + 3) mid) A hck.2
          ⟨hF'.1, hF'.2.1, hF'.2.2.1, hF'.2.2.2.1, hF'.2.2.2.2.1, hF'.2.2.2.2.2.1,
            hF'.2.2.2.2.2.2.1, hF'.2.2.2.2.2.2.2.1, hF'.2.2.2.2.2.2.2.2.1, hF'.2.2.2.2.2.2.2.2.2.1,
            h, hF'.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Every doubly stochastic matrix `A ∈ Ω_4` with `‖A - J_4‖_F^2 ≥ 1/4` has a row-permuted
matrix `A'` satisfying `FeasibleIn rootBox A'` with identical permanents. -/
lemma exists_feasibleIn_rootBox {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (hs : 1 / 4 ≤ frobNormSq (A - J_mat 4)) :
    ∃ A' : Matrix (Fin 4) (Fin 4) ℝ,
      FeasibleIn rootBox A' ∧
      A'.permanent = A.permanent ∧
      (A' * A'ᵀ).permanent = (A * Aᵀ).permanent := by
  obtain ⟨A', hA', hper, hperAAT, hfrob, hcb, hba⟩ := walsh_exists_sorted hA
  set Z := walshBlock A' * (walshBlock A')ᵀ
  have hY_sq : ∀ i : Fin 3, Z i i =
      (walshBlock A' i 0)^2 + (walshBlock A' i 1)^2 + (walshBlock A' i 2)^2 := fun i => by
    simp [Z, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
  have hc0 : 0 ≤ Z 2 2 := by rw [hY_sq 2]; positivity
  have ha1 : Z 0 0 ≤ 1 := by
    have hl1 := walsh_l1_row hA' 0
    have hsq : Z 0 0 = |walshBlock A' 0 0|^2 + |walshBlock A' 0 1|^2 + |walshBlock A' 0 2|^2 := by
      rw [hY_sq 0]; simp [sq_abs]
    rw [hsq]; nlinarith [abs_nonneg (walshBlock A' 0 0), abs_nonneg (walshBlock A' 0 1),
      abs_nonneg (walshBlock A' 0 2)]
  have hs_eq : Z 0 0 + Z 1 1 + Z 2 2 = frobNormSq (A - J_mat 4) := by
    rw [← hfrob, frobNormSq_sub_J4_eq_walsh hA']
    simp only [hY_sq, frobNormSq, Fin.sum_univ_three]
  have hK3 : 2 * ((Z 0 1) ^ 2 + (Z 0 2) ^ 2 + (Z 1 2) ^ 2) ≤ 3 := by
    obtain ⟨l0, l1, l2, h00, h01, h10, h11, h20, h21, _, hfu, _⟩ := walshZ_exists_eigs hA'
    have hu_eq : (Z 0 0)^2 + (Z 1 1)^2 + (Z 2 2)^2 +
        2 * ((Z 0 1) ^ 2 + (Z 0 2) ^ 2 + (Z 1 2) ^ 2) = frobNormSq Z := by
      have h10' : Z 1 0 = Z 0 1 := by simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
      have h20' : Z 2 0 = Z 0 2 := by simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
      have h21' : Z 2 1 = Z 1 2 := by simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
      simp only [frobNormSq, Fin.sum_univ_three, h10', h20', h21']; ring
    have hu3 : frobNormSq Z ≤ 3 := by
      rw [hfu]
      nlinarith only [h00, h01, h10, h11, h20, h21]
    linarith only [hu_eq, hu3, sq_nonneg (Z 0 0), sq_nonneg (Z 1 1), sq_nonneg (Z 2 2)]
  refine ⟨A', ?_, hper, hperAAT⟩
  refine ⟨hA', hcb, hba, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [rootBox, toR_zero]; linarith
  · simp [rootBox, toR_scale]; exact ha1
  · simp [rootBox, toR_zero]; linarith
  · simp [rootBox, toR_scale]; linarith
  · simp [rootBox, toR_zero]; exact hc0
  · simp [rootBox, toR_scale]; linarith
  · simp [rootBox, toR_zero]; positivity
  · simp only [rootBox, toR_mul_int, toR_scale]; norm_num; exact hK3

end Order4
end GyiresConjecture20
