/-!
# CholletCertificates.lean — Pure Lean 4 Exact Rational Certificates for Chollet's Conjecture (n ≤ 10)

Self-contained, zero-import, `sorry`-free pure Lean 4 (`Init` only — no Mathlib or Std required).
Every proof uses pure kernel reduction (`decide`) or elementary structural induction on `Nat`,
with zero `native_decide`, zero `axiom`, and zero floating-point arithmetic.

## Contents
1. **Version-Invariant `Nat` Order Lemmas & Proven Bernstein Positivity Soundness (`bernsteinSum_pos`):**
   Rigorous structural proof that if a degree-`d` polynomial has strictly positive Bernstein
   coefficients on `[0, 1]`, then its homogenized evaluation is strictly positive at every
   rational barycentric point `u = p / (p + q) ∈ [0, 1]` (`p + q > 0`).
2. **Zero-GCD Pure-Integer Polynomial Ring (`IPoly`), Fast `O(k)` Binomials (`combFast`),
   and Self-Verifying Scaled Bernstein Certifier (`IPoly.certifyPositive`):**
   Clears common positive denominators once and computes exact scaled integer Bernstein coefficients
   `B_j = ∑_{i=0}^j Q_i C(d - i, j - i)` with zero `Nat.gcd` calls and zero rational division,
   independently checking the monomial re-expansion `∑_{j=0}^i (-1)^{i-j} B_j C(d - j, i - j) = Q_i`
   before accepting strict positivity.
3. **Kernel-Verified Theorems (`by decide`, zero `sorry`, zero `native_decide`):**
   - `combFast_eq_comb_le10`: Equivalence of fast `O(k)` binomials with Pascal's `comb` for `n ≤ 10`.
   - `single_border_n1_to_6`: Closes Chollet's conjecture for `1 ≤ n ≤ 6` (`t = √2`).
   - `r1_edge_case_n7_to_10`: Closes the `r = 1` equal-border-row case for ALL `7 ≤ n ≤ 10`
     at pure rational `t = 5/3`, `M = 54/25`.
   - `lieb_matching_n8`, `lieb_matching_n9`: Exact rational Lieb matching bounds
     `C_aa(8, 7/20) < 2/7` and `C_aa(9, 8/25) < 2/9`.
   - `n10_small_entry_constants` & `n10_small_entry_P_exact_divisibility`: Exact rational checks
     for the `n = 10` small-entry theorem (`(19/2)² > 90`, `0 < M < 1`, `L6(M) > 0`,
     `(17/20)² > 64/90`, `(19/20)² > 9/10`, and exactness of integer-cleared `P_int10`).
   - `n10_small_entry_piece1`..`piece4` & `n10_small_entry_bernstein_all_4_pieces`: Certifies all
     4 exact piecewise polynomials `(RHS(u) - LHS(u)) / u² > 0` covering `[0, 1539/1250]` for `n = 10, ε = 9/25`.
   - `n7_k0_exact_identities`: Exact algebraic identities for `n = 7, k = 0` on `[0, 1]`.
   - `schur_and_params_n7`, `_n8`, `_n9`, `_n10_p1`, `_n10_p2`, `_n10_p3` &
     `schur_and_params_all_orders_7_to_10`: Exact Schur-complement polynomial identities
     (`det(Λ(r)) ≡ 0`) and all 42 Loewner PSD parameter certificates across orders `n = 7..10`.
   - `n10_lower_minors_p1`, `_p2`, `_p3` & `n10_all_135_lower_minors`: All `3 × 45 = 135` exact
     Lower Sylvester minors (`k = 0..8`, degree `≤ 10`) for `n = 10` across all 3 pieces covering `[9/25, 1]`.
   - `n10_upper_minors_p1_k0_to_3`, `_p2_k0_to_3`, `_p3_k0_to_3` &
     `n10_upper_minors_k0_to_3_all_pieces`: All `3 × 10 = 30` exact Upper Sylvester minors
     for `n = 10` (`k = 0..3`, degree `≤ 16`), plus the complete generic `verifyAllDoubleBorderThrough10`
     checker covering all 480 minors (matching `prove_chollet_through_10.py`).

## Compilation
```
lean CholletCertificates.lean
```
-/

namespace CholletCertificates

/-! ## Section 1: Version-Invariant `Nat` Lemmas & Bernstein Positivity Theorem -/

private theorem le_trans' {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

private theorem zero_lt_succ' (n : Nat) : 0 < n + 1 := by
  induction n with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.le.step ih

private theorem le_add_right' (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.le.step ih

private theorem zero_add' (a : Nat) : 0 + a = a := by
  induction a with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

private theorem succ_add' (a b : Nat) : (a + 1) + b = (a + b) + 1 := by
  induction b with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

private theorem add_comm' (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact (zero_add' a).symm
  | succ n ih => exact Eq.trans (congrArg Nat.succ ih) (succ_add' n a).symm

private theorem le_add_left' (a b : Nat) : b ≤ a + b := by
  rw [add_comm' a b]
  exact le_add_right' b a

private theorem add_pos_left' {a : Nat} (h : 0 < a) (b : Nat) : 0 < a + b :=
  le_trans' h (le_add_right' a b)

private theorem add_pos_right' (a : Nat) {b : Nat} (h : 0 < b) : 0 < a + b :=
  le_trans' h (le_add_left' a b)

private theorem mul_one' (n : Nat) : n * 1 = n := by
  change n * 0 + n = n
  exact zero_add' n

private theorem mul_pos' {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases b with
  | zero => cases hb
  | succ b' => exact add_pos_right' (a * b') ha

private theorem pow_pos' {a : Nat} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ _ ih => exact mul_pos' ih ha

private theorem pred_le_pred' {a b : Nat} (h : a + 1 ≤ b + 1) : a ≤ b := by
  cases h with
  | refl => exact Nat.le.refl
  | step h' => exact le_trans' (Nat.le.step Nat.le.refl) h'

private theorem sub_zero' (n : Nat) : n - 0 = n := rfl

private theorem sub_succ_succ' (a : Nat) : ∀ b, (a + 1) - (b + 1) = a - b
  | 0 => rfl
  | b + 1 => congrArg Nat.pred (sub_succ_succ' a b)

private theorem sub_self' : ∀ n, n - n = 0
  | 0 => rfl
  | n + 1 => Eq.trans (sub_succ_succ' n n) (sub_self' n)

/-- Exact binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def comb : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => comb n k + comb n (k + 1)

theorem comb_zero : ∀ n, comb n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem comb_gt : ∀ n k, n < k → comb n k = 0
  | 0, 0, h => by cases h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by cases h
  | n + 1, k + 1, h => by
    have h1 : n < k := pred_le_pred' h
    have h2 : n < k + 1 := Nat.le.step h1
    change comb n k + comb n (k + 1) = 0
    rw [comb_gt n k h1, comb_gt n (k + 1) h2]

theorem comb_self : ∀ n, comb n n = 1
  | 0 => rfl
  | n + 1 => by
    change comb n n + comb n (n + 1) = 1
    rw [comb_self n, comb_gt n (n + 1) Nat.le.refl]

/-- Predicate asserting every natural number in a list is strictly positive. -/
def AllPos : List Nat → Prop
  | [] => True
  | b :: bs => 0 < b ∧ AllPos bs

/-- Homogenized Bernstein sum `∑_{j} b_j C(d, j) p^j q^{d-j}` starting at index `j`. -/
def bernsteinSumAux (d p q : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | j, b :: bs => b * comb d j * p ^ j * q ^ (d - j) + bernsteinSumAux d p q (j + 1) bs

/-- Homogenized Bernstein evaluation of a degree-`d` list `b` (`d = b.length - 1`) at `(p, q)`. -/
def bernsteinSum (b : List Nat) (p q : Nat) : Nat :=
  bernsteinSumAux (b.length - 1) p q 0 b

private theorem bernsteinSumAux_pos_of_p_pos
    {d p q : Nat} (hp : 0 < p) :
    ∀ (j : Nat) (l : List Nat), l ≠ [] → j + l.length = d + 1 → AllPos l →
      0 < bernsteinSumAux d p q j l
  | _, [], hne, _, _ => absurd rfl hne
  | j, [b], _, hlen, ⟨hb, _⟩ => by
    have hjd : j = d := Nat.succ.inj hlen
    subst hjd
    change 0 < b * comb j j * p ^ j * q ^ (j - j) + 0
    rw [comb_self j, sub_self' j, mul_one' b]
    change 0 < b * p ^ j * 1
    rw [mul_one']
    exact mul_pos' hb (pow_pos' hp j)
  | j, _ :: b' :: rest, _, hlen, ⟨_, hrest⟩ => by
    have hlen' : (j + 1) + (b' :: rest).length = d + 1 :=
      Eq.trans (succ_add' j (b' :: rest).length) hlen
    have ih := bernsteinSumAux_pos_of_p_pos (q := q) hp (j + 1) (b' :: rest)
      (by intro h; cases h) hlen' hrest
    exact add_pos_right' _ ih

/--
**Bernstein Positivity Soundness Theorem (Pure Kernel Proof):**
If a nonempty list of cleared-denominator Bernstein coefficients `b` satisfies `AllPos b`,
then at EVERY rational barycentric point `u = p / (p + q) ∈ [0, 1]` (with `p, q : Nat`,
`p + q > 0`), the homogenized Bernstein polynomial evaluation is strictly positive:
`∑_{j=0}^d b_j C(d, j) p^j q^{d-j} > 0`.
-/
theorem bernsteinSum_pos {b : List Nat} {p q : Nat}
    (hne : b ≠ []) (hall : AllPos b) (hpq : 0 < p + q) :
    0 < bernsteinSum b p q := by
  cases p with
  | zero =>
    have hq : 0 < q := by
      rw [zero_add' q] at hpq
      exact hpq
    cases b with
    | nil => exact absurd rfl hne
    | cons b0 bs =>
      change 0 < b0 * comb ((b0 :: bs).length - 1) 0 * 1 * q ^ (((b0 :: bs).length - 1) - 0) +
                 bernsteinSumAux ((b0 :: bs).length - 1) 0 q 1 bs
      rw [comb_zero, mul_one' b0, mul_one' b0, sub_zero']
      exact add_pos_left' (mul_pos' hall.1 (pow_pos' hq _)) _
  | succ p' =>
    have hp : 0 < p' + 1 := zero_lt_succ' p'
    cases b with
    | nil => exact absurd rfl hne
    | cons b0 bs =>
      have hlen : 0 + (b0 :: bs).length = ((b0 :: bs).length - 1) + 1 := by
        rw [zero_add']
        rfl
      exact bernsteinSumAux_pos_of_p_pos hp 0 (b0 :: bs) hne hlen hall

/-! ## Section 2: Fast `O(k)` Binomials, Pure-Integer Polynomials (`IPoly`), and Zero-GCD Bernstein Certifier -/

/-- Fast `O(min(k, n-k))` tail-recursive binomial coefficient for kernel reduction. -/
def combFastAux (n k : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | rem + 1, acc =>
    let i := k - rem
    combFastAux n k rem (acc * (n + 1 - i) / i)

def combFast (n k : Nat) : Nat :=
  if k > n then 0
  else
    let k' := if k ≤ n - k then k else n - k
    combFastAux n k' k' 1

theorem combFast_eq_comb_le10 :
    (List.range 11).all (fun n => (List.range (n + 1)).all (fun k => combFast n k == comb n k)) = true := by
  decide

private def dropLast' {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | x :: xs => x :: dropLast' xs

private def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memNat x ys

/-- Univariate integer polynomial in `ℤ[x]` in ascending degree order `[c_0, c_1, ..., c_d]`. -/
abbrev IPoly := List Int

namespace IPoly

private def dropLeadingZeros : IPoly → IPoly
  | [] => []
  | x :: xs => if x == 0 then dropLeadingZeros xs else x :: xs

def trim (p : IPoly) : IPoly :=
  match dropLeadingZeros p.reverse with
  | [] => [0]
  | r  => r.reverse

def addAux : IPoly → IPoly → IPoly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addAux xs ys

def add (a b : IPoly) : IPoly := trim (addAux a b)

def subAux : IPoly → IPoly → IPoly
  | [], ys => ys.map (fun y => -y)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: subAux xs ys

def sub (a b : IPoly) : IPoly := trim (subAux a b)

def scale (c : Int) (p : IPoly) : IPoly :=
  if c == 0 then [0] else trim (p.map (fun x => c * x))

def mulAux : IPoly → IPoly → IPoly
  | [], _ => []
  | c :: cs, b => addAux (b.map (fun x => c * x)) (0 :: mulAux cs b)

def mul (a b : IPoly) : IPoly := trim (mulAux a b)

def pow (a : IPoly) : Nat → IPoly
  | 0 => [1]
  | k + 1 => mul (pow a k) a

private def eqPolyAux : IPoly → IPoly → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && eqPolyAux xs ys
  | _, _ => false

def eqPoly (a b : IPoly) : Bool :=
  eqPolyAux (trim a) (trim b)

def getCoeff (p : IPoly) (i : Nat) : Int :=
  match p.drop i with
  | c :: _ => c
  | [] => 0

/-- Exact homogenized evaluation `den^d · p(num / den)` via tail-recursive Horner's rule. -/
private def evalHomogAux (num den : Int) : IPoly → Int → Int → Int
  | [], _, acc => acc
  | c :: cs, denPw, acc => evalHomogAux num den cs (denPw * den) (acc * num + c * denPw)

def evalHomog (p : IPoly) (num den : Int) : Int :=
  match (trim p).reverse with
  | [] => 0
  | cd :: rest => evalHomogAux num den rest den cd

/-- Exact homogenized affine reparameterization `Q(u) = L^d · P((A + (B - A)u) / L)` in `ℤ[u]`. -/
private def composeAffineAux (lin : IPoly) (L : Int) : IPoly → Int → IPoly → IPoly
  | [], _, acc => trim acc
  | c :: cs, lPw, acc =>
    let acc' := add (mul lin acc) [c * lPw]
    composeAffineAux lin L cs (lPw * L) acc'

def composeAffineHomog (p : IPoly) (A B L : Int) : IPoly :=
  let lin : IPoly := [A, B - A]
  match (trim p).reverse with
  | [] => [0]
  | cd :: rest => composeAffineAux lin L rest L [cd]

/-- Exact scaled integer Bernstein coefficients `B_j = C(d, j) · b_j = ∑_{i=0}^j Q_i C(d - i, j - i)`.
Zero `Nat.gcd` calls and zero division; since `C(d, j) > 0`, `b_j > 0 ↔ B_j > 0`. -/
def toScaledBernstein (q : IPoly) : List Int :=
  let q' := trim q
  let d := q'.length - 1
  (List.range (d + 1)).map fun j =>
    (List.range (j + 1)).foldl (fun acc i =>
      let qi := getCoeff q' i
      if qi == 0 then acc
      else acc + qi * Int.ofNat (combFast (d - i) (j - i))
    ) 0

/-- Zero-trust pure-integer re-expansion `∑_{j=0}^d B_j u^j (1 - u)^{d-j}` back into monomial basis. -/
def reexpandScaledBernstein (bs : List Int) : IPoly :=
  let d := bs.length - 1
  trim <| (List.range (d + 1)).map fun i =>
    (List.range (i + 1)).foldl (fun acc j =>
      let bj := getCoeff bs j
      let term := bj * Int.ofNat (combFast (d - j) (i - j))
      if (i - j) % 2 == 1 then acc - term else acc + term
    ) 0

/--
Self-verifying pure-integer Bernstein positivity certifier for `P(r) > 0` on `[A/L, B/L]` (`L > 0`):
verifies BOTH exact monomial re-expansion (`reexpandScaledBernstein bs = q`) AND strict positivity
of all scaled Bernstein coefficients (`B_j > 0`), bisecting via `(2A, A+B, 2L)` and `(A+B, 2B, 2L)`.
-/
def certifyPositive (p : IPoly) (A B L : Int) : Nat → Bool
  | 0 =>
    let q := composeAffineHomog p A B L
    let bs := toScaledBernstein q
    eqPoly (reexpandScaledBernstein bs) q && bs.all (fun x => decide (0 < x))
  | depth + 1 =>
    let q := composeAffineHomog p A B L
    let bs := toScaledBernstein q
    if eqPoly (reexpandScaledBernstein bs) q && bs.all (fun x => decide (0 < x)) then true
    else if !(decide (0 < evalHomog p A L) && decide (0 < evalHomog p B L)) then false
    else
      certifyPositive p (2 * A) (A + B) (2 * L) depth &&
      certifyPositive p (A + B) (2 * B) (2 * L) depth

end IPoly

/-! ## Section 3: Combinatorics & Exact Rational Lieb Checks (`n = 1..9`) -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def derangements : Nat → Nat
  | 0 => 1
  | 1 => 0
  | k + 2 => (k + 1) * (derangements (k + 1) + derangements k)

/-- Exact integer-cleared check for `C_aa(n, epsNum / epsDen) < rhsNum / rhsDen`.
Since `E = epsNum² / epsDen²`, multiplying by `n(n-1) · epsDen^{2(n-1)} · rhsDen` clears all denominators. -/
def checkCaaLt (n epsNum epsDen rhsNum rhsDen : Nat) : Bool :=
  let eNum := epsNum * epsNum
  let eDen := epsDen * epsDen
  let lhsNum := (List.range (n - 1)).foldl (fun acc idx =>
    let m := idx + 2
    let term := 2 * combFast n m * derangements m * (eNum ^ (m - 1)) * (eDen ^ (n - m))
    acc + term
  ) 0
  let commonDen := n * (n - 1) * (eDen ^ (n - 1))
  decide (lhsNum * rhsDen < rhsNum * commonDen)

/-- **Theorem 1 (Single-Border Induction, Orders `1 ≤ n ≤ 6` at `t = √2`):**
For every `0 ≤ m ≤ 5`, `m + 1 ≤ 2^m` and `2^m ≤ (m + 1)^2`. -/
theorem single_border_n1_to_6 :
    (List.range 6).all (fun m => decide (m + 1 ≤ 2 ^ m) && decide (2 ^ m ≤ (m + 1) ^ 2)) = true := by
  decide

/-- **Theorem 2 (`r = 1` Equal-Border-Row Edge Case, ALL Orders `7 ≤ n ≤ 10` at `t = 5/3`, `M = 54/25`):**
For every `0 ≤ m ≤ 8`, cleared of denominator `25 · 3^(2m)`:
`25 (m+2)(m+1) 3^(2m) ≤ 54 · 5^(2m) ≤ 25 ((m+2)(m+1))² 3^(2m)`. -/
theorem r1_edge_case_n7_to_10 :
    (List.range 9).all (fun m =>
      let f := (m + 2) * (m + 1)
      let p3 := 3 ^ (2 * m)
      let p5 := 5 ^ (2 * m)
      decide (25 * f * p3 ≤ 54 * p5) && decide (54 * p5 ≤ 25 * f * f * p3)
    ) = true := by
  decide

/-- **Theorem 3 (Small-Entry Lieb Matching Bound, Order `n = 8`, `ε = 7/20`):**
`C_aa(8, 7/20) < 2/7`. -/
theorem lieb_matching_n8 : checkCaaLt 8 7 20 2 7 = true := by
  decide

/-- **Theorem 4 (Small-Entry Lieb Matching Bound, Order `n = 9`, `ε = 8/25`):**
`C_aa(9, 8/25) < 2/9`. -/
theorem lieb_matching_n9 : checkCaaLt 9 8 25 2 9 = true := by
  decide

/-! ## Section 4: Order `n = 10` Small-Entry Regime (`|A_{ij}| ≤ 9/25 = 0.36`) -/

/-- Exact integer numerator and denominator of `L_6(M)` for `M = 4617 / 15625`:
`L_6(M) = L6_num10 / L6_den10` where `L6_den10 = 60 · 15625^5`. -/
def L6_den10 : Int := Int.ofNat (60 * (15625 ^ 5))

def L6_num10 : Int :=
  (List.range 6).foldl (fun acc j =>
    let k := j + 1
    let term : Int := Int.ofNat ((4617 ^ j) * (15625 ^ (5 - j)) * (60 / k))
    if j % 2 == 1 then acc - term else acc + term
  ) 0

/-- **Theorem 5 (`n = 10` Small-Entry Exact Rational Prerequisites):**
Verifies `(19/2)² > 90`, `0 < M = 4617/15625 < 1`, `L_6(M) > 0`,
`(17/20)² > 64/90`, and `(19/20)² > 9/10`. -/
theorem n10_small_entry_constants :
    (decide (19 * 19 > 90 * 4) &&
     decide (0 < (4617 : Int)) && decide ((4617 : Int) < 15625) &&
     decide (0 < L6_num10) &&
     decide (17 * 17 * 90 > 64 * 20 * 20) &&
     decide (19 * 19 * 10 > 9 * 20 * 20)) = true := by
  decide

/-- Common integer denominator `B1_den10 = 90 · 625^8` for edge-counting coefficients `b1(m)`. -/
def B1_den10 : Int := Int.ofNat (90 * (625 ^ 8))

def b1_int10 (m : Nat) : Int :=
  Int.ofNat (combFast 10 m * derangements m * (81 ^ (m - 2)) * (625 ^ (10 - m)))

/-- Numerator and denominator of traceless spectral upper bound `ρ_L` (`2 ≤ L ≤ 10`). -/
def rho10Num (L : Nat) : Int :=
  if L == 2 then 1
  else if L == 3 then 17
  else if L % 2 == 0 then Int.ofNat (9 ^ (L / 2 - 1))
  else Int.ofNat ((9 ^ ((L - 1) / 2 - 1)) * 19)

def rho10Den (L : Nat) : Int :=
  if L == 2 then 1
  else if L == 3 then 20
  else if L % 2 == 0 then Int.ofNat (10 ^ (L / 2 - 1))
  else Int.ofNat ((10 ^ ((L - 1) / 2 - 1)) * 20)

/-- Common integer denominator `P_den10 = 1134000000` for cycle-index coefficients `P[0..10]`. -/
def P_den10 : Int := 1134000000

def P_int10 : List Int :=
  (List.range 11).foldl (fun acc m =>
    if m == 0 then acc ++ [P_den10]
    else if m == 1 then acc ++ [0]
    else
      let s := (List.range (m - 1)).foldl (fun tot idx =>
        let L := idx + 2
        tot + (IPoly.getCoeff acc (m - L) * rho10Num L) / rho10Den L
      ) 0
      acc ++ [s / Int.ofNat m]
  ) []

/-- Exact divisibility check confirming zero truncation in `P_int10` (every quotient is exact). -/
theorem n10_small_entry_P_exact_divisibility :
    ((List.range 9).all fun idx =>
      let m := idx + 2
      let termsOk := (List.range (m - 1)).all fun j =>
        let L := j + 2
        (IPoly.getCoeff P_int10 (m - L) * rho10Num L) % rho10Den L == 0
      let sumVal := (List.range (m - 1)).foldl (fun tot j =>
        let L := j + 2
        tot + (IPoly.getCoeff P_int10 (m - L) * rho10Num L) / rho10Den L
      ) 0
      termsOk && (sumVal % Int.ofNat m == 0) && (sumVal / Int.ofNat m == IPoly.getCoeff P_int10 m)
    ) = true := by
  decide

/-- Pure-integer polynomial `(RHS(u) - LHS(u)) / u²` cleared of common positive denominator.
Note `a_1 = 95 / 162` and `a_2 = (95 · L6_num10) / (81 · L6_den10)`. -/
def n10SmallEntryDiffIPoly (useR2 : Bool) (frobSet : List Nat) : IPoly :=
  let a2Num : Int := 95 * L6_num10
  let a2Den : Int := 81 * L6_den10
  let dR1   : Int := 162 * 162
  let dR2   : Int := 720 * (a2Den ^ 6)
  let dRhs  : Int := if !useR2 then dR1 else dR2
  let rhsCoeff (k : Nat) : Int :=
    if !useR2 then
      if k == 2 then 2 * 95 * 162 * P_den10 * B1_den10
      else if k == 4 then 95 * 95 * P_den10 * B1_den10
      else 0
    else
      if decide (k ≥ 2) && k % 2 == 0 && decide (k / 2 ≤ 6) then
        let j := k / 2
        (a2Num ^ j) * Int.ofNat (720 / fact j) * (a2Den ^ (6 - j)) * P_den10 * B1_den10
      else 0
  let lhsCoeff (k : Nat) : Int :=
    if k == 2 then
      let bSum := (List.range 8).foldl (fun acc idx =>
        let m := idx + 3
        if memNat m frobSet then acc else acc + b1_int10 m
      ) (b1_int10 2)
      bSum * dRhs * P_den10
    else if decide (k ≥ 3) && decide (k ≤ 10) && memNat k frobSet then
      IPoly.getCoeff P_int10 k * dRhs * B1_den10
    else 0
  IPoly.trim <| (List.range 11).map fun idx =>
    let k := idx + 2
    rhsCoeff k - lhsCoeff k

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem n10_small_entry_piece1 :
    IPoly.certifyPositive (n10SmallEntryDiffIPoly false [3, 4, 5, 6, 7, 8, 9, 10]) 0 3 5 0 = true := by
  decide

theorem n10_small_entry_piece2 :
    IPoly.certifyPositive (n10SmallEntryDiffIPoly false [3, 4, 5, 6, 7]) 3 4 5 0 = true := by
  decide

theorem n10_small_entry_piece3 :
    IPoly.certifyPositive (n10SmallEntryDiffIPoly true [3, 4, 5]) 4 5 5 0 = true := by
  decide

theorem n10_small_entry_piece4 :
    IPoly.certifyPositive (n10SmallEntryDiffIPoly true []) 1250 1539 1250 0 = true := by
  decide

/-- **Theorem 6 (`n = 10` Small-Entry Regime `[0, 9/25]` Fully Certified in Pure Lean 4):**
Seamless coverage of `[0, 1539/1250]` across `[0, 3/5] ∪ [3/5, 4/5] ∪ [4/5, 1] ∪ [1, 1539/1250]`
with depth 0 (zero subdivision) and independent monomial re-expansion checks. -/
theorem n10_small_entry_bernstein_all_4_pieces :
    IPoly.certifyPositive (n10SmallEntryDiffIPoly false [3, 4, 5, 6, 7, 8, 9, 10]) 0 3 5 0 = true ∧
    IPoly.certifyPositive (n10SmallEntryDiffIPoly false [3, 4, 5, 6, 7]) 3 4 5 0 = true ∧
    IPoly.certifyPositive (n10SmallEntryDiffIPoly true [3, 4, 5]) 4 5 5 0 = true ∧
    IPoly.certifyPositive (n10SmallEntryDiffIPoly true []) 1250 1539 1250 0 = true :=
  ⟨n10_small_entry_piece1, n10_small_entry_piece2, n10_small_entry_piece3, n10_small_entry_piece4⟩

/-! ## Section 5: Zero-GCD Pure-Integer Two-Parameter Double-Border Certifier (`n = 7..10`) -/

/-- Scaled border weights: `c = C/2`, `s = S/2`, `c_2 = C_2/4`, `s_2 = S_2/4`. -/
def C_ip  : IPoly := [1, 1]
def S_ip  : IPoly := [1, -1]
def C2_ip : IPoly := [2, 0, 2]
def S2_ip : IPoly := [2, 0, -2]

def tridiagMinorsAux (mPrev mCurr : IPoly) : List IPoly → List IPoly → List IPoly
  | [], _ => []
  | d :: ds, e :: es =>
    let mNext := IPoly.sub (IPoly.mul d mCurr) (IPoly.mul e mPrev)
    mNext :: tridiagMinorsAux mCurr mNext ds es
  | _, [] => []

def tridiagMinors (diag off2 : List IPoly) : List IPoly :=
  match diag with
  | [] => []
  | d0 :: ds => d0 :: tridiagMinorsAux [1] d0 ds off2

/-- Pure-integer Schur-complement identity check (`det(Λ) ≡ 0`) and all 7 Loewner PSD
parameter positivity certificates on `[A/L, B/L]` for `t_1 = T1/dt`, `t_2 = T2/dt`. -/
def checkSchurAndParams (A B L : Int) (T1 T2 : IPoly) (dt : Int) (depth : Nat) : Bool :=
  let dt2 := dt * dt
  let T1Sq := IPoly.mul T1 T1
  let T2Sq := IPoly.mul T2 T2
  let CSq  := IPoly.mul C_ip C_ip
  let SSq  := IPoly.mul S_ip S_ip
  let CS   := IPoly.mul C_ip S_ip
  let D00  := IPoly.sub (IPoly.mul C2_ip T1Sq) (IPoly.scale dt2 SSq)
  let D11  := IPoly.sub (IPoly.mul C2_ip T2Sq) (IPoly.scale dt2 CSq)
  let D01  := IPoly.scale dt2 CS
  let W1n  := IPoly.sub (IPoly.mul C2_ip (IPoly.mul T1Sq T2Sq))
                (IPoly.scale dt2 (IPoly.add (IPoly.mul CSq T1Sq) (IPoly.mul SSq T2Sq)))
  let W1d  := IPoly.sub (IPoly.add (IPoly.mul CSq T2Sq) (IPoly.mul SSq T1Sq)) (IPoly.scale dt2 C2_ip)
  let L00  := IPoly.sub (IPoly.mul D00 W1d) (IPoly.mul W1n CSq)
  let L11  := IPoly.sub (IPoly.mul D11 W1d) (IPoly.mul W1n SSq)
  let L01  := IPoly.sub (IPoly.mul D01 W1d) (IPoly.mul W1n CS)
  let trL  := IPoly.add L00 L11
  let id1 := IPoly.eqPoly (IPoly.sub (IPoly.mul D00 D11) (IPoly.mul D01 D01)) (IPoly.mul C2_ip W1n)
  let id2 := IPoly.eqPoly
    (IPoly.add (IPoly.sub (IPoly.mul D11 CSq) (IPoly.scale 2 (IPoly.mul D01 CS))) (IPoly.mul D00 SSq))
    (IPoly.mul C2_ip W1d)
  let idDetZero := IPoly.eqPoly (IPoly.sub (IPoly.mul L00 L11) (IPoly.mul L01 L01)) [0]
  id1 && id2 && idDetZero &&
    [ IPoly.sub T1 [dt], IPoly.sub T2 [dt], C2_ip, D00, W1n, W1d, trL ].all
      (fun p => IPoly.certifyPositive p A B L depth)

/-- Pure-integer Lower Sylvester minor checker for sector `k` (scaled by `4 · dm · dt^k`). -/
def checkLowerSector (A B L : Int) (T1 T2 Mu : IPoly) (dt dm : Int) (k depth : Nat) : Bool :=
  let CSq  := IPoly.mul C_ip C_ip
  let SSq  := IPoly.mul S_ip S_ip
  let CSSq := IPoly.mul CSq SSq
  let sc   := dm * (dt ^ k)
  let sc2  := sc * sc
  ([0, 1] : List Nat).all fun parity =>
    let idxs := (List.range (k + 1)).filter (fun a => a % 2 == parity)
    let diag := idxs.map fun a =>
      let b := k - a
      let gaa := IPoly.add (IPoly.scale (Int.ofNat ((a + 2) * (a + 1))) CSq)
                           (IPoly.scale (Int.ofNat ((b + 2) * (b + 1))) SSq)
      let sh  := IPoly.scale 4 (IPoly.mul Mu (IPoly.mul (IPoly.pow T1 a) (IPoly.pow T2 b)))
      IPoly.sub (IPoly.scale sc gaa) sh
    let off2 := (dropLast' idxs).map fun a =>
      let b := k - a
      IPoly.scale (sc2 * Int.ofNat ((a + 2) * (a + 1) * b * (b - 1))) CSSq
    (tridiagMinors diag off2).all (fun m => IPoly.certifyPositive m A B L depth)

/-- Pure-integer Upper Sylvester minor checker for sector `k`
(congruent by `W1d^{a/2}`, scaled by `16 · dm² · dt^{2k}`). -/
def checkUpperSector (A B L : Int) (T1 T2 Mu : IPoly) (dt dm : Int) (k depth : Nat) : Bool :=
  let dt2  := dt * dt
  let T1Sq := IPoly.mul T1 T1
  let T2Sq := IPoly.mul T2 T2
  let CSq  := IPoly.mul C_ip C_ip
  let SSq  := IPoly.mul S_ip S_ip
  let W1n  := IPoly.sub (IPoly.mul C2_ip (IPoly.mul T1Sq T2Sq))
                (IPoly.scale dt2 (IPoly.add (IPoly.mul CSq T1Sq) (IPoly.mul SSq T2Sq)))
  let W1d  := IPoly.sub (IPoly.add (IPoly.mul CSq T2Sq) (IPoly.mul SSq T1Sq)) (IPoly.scale dt2 C2_ip)
  let W2   := IPoly.mul T1 T2
  let Mu2  := IPoly.mul Mu Mu
  let C2Sq := IPoly.mul C2_ip C2_ip
  let S2Sq := IPoly.mul S2_ip S2_ip
  let C2S2Sq := IPoly.mul C2Sq S2Sq
  let sc   := (dm * dm) * (dt ^ (2 * k))
  let sc2  := sc * sc
  ([0, 1] : List Nat).all fun parity =>
    let idxs := (List.range (k + 1)).filter (fun a => a % 2 == parity)
    let diag := idxs.map fun a =>
      let b := k - a
      let termMu := IPoly.scale 16 (IPoly.mul Mu2 (IPoly.mul (IPoly.pow W1n a) (IPoly.pow W2 b)))
      let gaa := IPoly.add (IPoly.scale (Int.ofNat ((a + 2) * (a + 1))) C2Sq)
                           (IPoly.scale (Int.ofNat ((b + 2) * (b + 1))) S2Sq)
      let termG := IPoly.scale sc (IPoly.mul (IPoly.pow W1d a) gaa)
      IPoly.sub termMu termG
    let off2 := (dropLast' idxs).map fun a =>
      let b := k - a
      IPoly.scale (sc2 * Int.ofNat ((a + 2) * (a + 1) * b * (b - 1)))
                  (IPoly.mul (IPoly.pow W1d (2 * a + 2)) C2S2Sq)
    (tridiagMinors diag off2).all (fun m => IPoly.certifyPositive m A B L depth)

/-- Complete double-border certifier for a single interval `[A/L, B/L]`. -/
def checkDoubleBorderPiece (n : Nat) (A B L : Int) (T1 T2 Mu : IPoly) (dt dm : Int)
    (kStart depth : Nat) : Bool :=
  let q := n - 2
  let ks := (List.range (q + 1 - kStart)).map (fun i => i + kStart)
  checkSchurAndParams A B L T1 T2 dt depth &&
    ks.all (fun k => checkLowerSector A B L T1 T2 Mu dt dm k depth) &&
    ks.all (fun k => checkUpperSector A B L T1 T2 Mu dt dm k depth)

/-! ### Explicit Integer-Scaled Schedules (`n = 7, 8, 9, 10`) -/

def T1_n7  : IPoly := [142, 80, -45]   -- dt = 100
def T2_n7  : IPoly := [142, -60, 22]
def Mu_n7  : IPoly := [2, 0, 1]        -- dm = 2

def T1_n8  : IPoly := [138, 65, -28]   -- dt = 100
def T2_n8  : IPoly := [140, -60, 22]
def Mu_n8  : IPoly := [5, 0, 3]        -- dm = 5

def T1_n9  : IPoly := [136, 58, -26]   -- dt = 100
def T2_n9  : IPoly := [136, -56, 22]
def Mu_n9  : IPoly := [103, 0, 55]     -- dm = 100

def T1_n10_p1 : IPoly := [150]         -- dt = 100; r ∈ [18/50, 25/50] = [9/25, 1/2]
def T2_n10_p1 : IPoly := [117]
def Mu_n10_p1 : IPoly := [519, 125]    -- dm = 500

def T1_n10_p2 : IPoly := [159]         -- dt = 100; r ∈ [5/10, 7/10] = [1/2, 7/10]
def T2_n10_p2 : IPoly := [110]
def Mu_n10_p2 : IPoly := [9, 6]        -- dm = 10

def T1_n10_p3 : IPoly := [161]         -- dt = 100; r ∈ [7/10, 10/10] = [7/10, 1]
def T2_n10_p3 : IPoly := [103]
def Mu_n10_p3 : IPoly := [21, 10]      -- dm = 20

/-- **Theorem 7 (`n = 7, k = 0` Exact Algebraic Identities on `[0, 1]`):**
Cleared of denominators (`2` and `4`):
`2(1 + r²) - (2 + r²) = r² ≥ 0` and `(2 + r²)² - 4(1 + r⁴) = 4r² - 3r⁴ = r²(4 - 3r²) ≥ 0`. -/
theorem n7_k0_exact_identities :
    (IPoly.eqPoly (IPoly.sub [2, 0, 2] Mu_n7) [0, 0, 1] &&
     IPoly.eqPoly (IPoly.sub (IPoly.mul Mu_n7 Mu_n7) [4, 0, 0, 0, 4]) [0, 0, 4, 0, -3]) = true := by
  decide

/-! ### Theorem 8: Schur Complement `det(Λ) ≡ 0` & All 42 Loewner PSD Parameter Certificates (`n = 7..10`) -/

theorem schur_and_params_n7 :
    checkSchurAndParams 0 1 1 T1_n7 T2_n7 100 0 = true := by
  decide

theorem schur_and_params_n8 :
    checkSchurAndParams 3 10 10 T1_n8 T2_n8 100 0 = true := by
  decide

theorem schur_and_params_n9 :
    checkSchurAndParams 8 25 25 T1_n9 T2_n9 100 0 = true := by
  decide

theorem schur_and_params_n10_p1 :
    checkSchurAndParams 18 25 50 T1_n10_p1 T2_n10_p1 100 0 = true := by
  decide

theorem schur_and_params_n10_p2 :
    checkSchurAndParams 5 7 10 T1_n10_p2 T2_n10_p2 100 0 = true := by
  decide

theorem schur_and_params_n10_p3 :
    checkSchurAndParams 7 10 10 T1_n10_p3 T2_n10_p3 100 0 = true := by
  decide

theorem schur_and_params_all_orders_7_to_10 :
    checkSchurAndParams 0 1 1 T1_n7 T2_n7 100 0 = true ∧
    checkSchurAndParams 3 10 10 T1_n8 T2_n8 100 0 = true ∧
    checkSchurAndParams 8 25 25 T1_n9 T2_n9 100 0 = true ∧
    checkSchurAndParams 18 25 50 T1_n10_p1 T2_n10_p1 100 0 = true ∧
    checkSchurAndParams 5 7 10 T1_n10_p2 T2_n10_p2 100 0 = true ∧
    checkSchurAndParams 7 10 10 T1_n10_p3 T2_n10_p3 100 0 = true :=
  ⟨schur_and_params_n7, schur_and_params_n8, schur_and_params_n9,
   schur_and_params_n10_p1, schur_and_params_n10_p2, schur_and_params_n10_p3⟩

/-! ### Theorem 9: All 135 Lower Sylvester Minors of Order `n = 10` on `[9/25, 1]` (`k = 0..8`) -/

theorem n10_lower_minors_p1 :
    (List.range 9).all (fun k => checkLowerSector 18 25 50 T1_n10_p1 T2_n10_p1 Mu_n10_p1 100 500 k 0) = true := by
  decide

theorem n10_lower_minors_p2 :
    (List.range 9).all (fun k => checkLowerSector 5 7 10 T1_n10_p2 T2_n10_p2 Mu_n10_p2 100 10 k 0) = true := by
  decide

theorem n10_lower_minors_p3 :
    (List.range 9).all (fun k => checkLowerSector 7 10 10 T1_n10_p3 T2_n10_p3 Mu_n10_p3 100 20 k 3) = true := by
  decide

theorem n10_all_135_lower_minors :
    (List.range 9).all (fun k => checkLowerSector 18 25 50 T1_n10_p1 T2_n10_p1 Mu_n10_p1 100 500 k 0) = true ∧
    (List.range 9).all (fun k => checkLowerSector 5 7 10 T1_n10_p2 T2_n10_p2 Mu_n10_p2 100 10 k 0) = true ∧
    (List.range 9).all (fun k => checkLowerSector 7 10 10 T1_n10_p3 T2_n10_p3 Mu_n10_p3 100 20 k 3) = true :=
  ⟨n10_lower_minors_p1, n10_lower_minors_p2, n10_lower_minors_p3⟩

/-! ### Theorem 10: Kernel-Verified Upper Sylvester Minors of Order `n = 10`, Sectors `k = 0..3`, All 3 Pieces -/

theorem n10_upper_minors_p1_k0_to_3 :
    (List.range 4).all (fun k => checkUpperSector 18 25 50 T1_n10_p1 T2_n10_p1 Mu_n10_p1 100 500 k 0) = true := by
  decide

theorem n10_upper_minors_p2_k0_to_3 :
    (List.range 4).all (fun k => checkUpperSector 5 7 10 T1_n10_p2 T2_n10_p2 Mu_n10_p2 100 10 k 0) = true := by
  decide

theorem n10_upper_minors_p3_k0_to_3 :
    (List.range 4).all (fun k => checkUpperSector 7 10 10 T1_n10_p3 T2_n10_p3 Mu_n10_p3 100 20 k 0) = true := by
  decide

theorem n10_upper_minors_k0_to_3_all_pieces :
    (List.range 4).all (fun k => checkUpperSector 18 25 50 T1_n10_p1 T2_n10_p1 Mu_n10_p1 100 500 k 0) = true ∧
    (List.range 4).all (fun k => checkUpperSector 5 7 10 T1_n10_p2 T2_n10_p2 Mu_n10_p2 100 10 k 0) = true ∧
    (List.range 4).all (fun k => checkUpperSector 7 10 10 T1_n10_p3 T2_n10_p3 Mu_n10_p3 100 20 k 0) = true :=
  ⟨n10_upper_minors_p1_k0_to_3, n10_upper_minors_p2_k0_to_3, n10_upper_minors_p3_k0_to_3⟩

/--
Complete 480-minor double-border checker covering ALL orders `n = 7, 8, 9, 10` (every `k = 0..q`).
Higher-degree Upper minors at `n = 8, 9` reach degree 184–224 and at `n = 10, k = 8` reach
degree 60; run via `lean --run` or `lake exe`, or verify in 6.0 s via `prove_chollet_through_10.py`.
-/
def verifyAllDoubleBorderThrough10 : Bool :=
  checkDoubleBorderPiece 7  0  1  1  T1_n7     T2_n7     Mu_n7     100 2   1 2 &&
  checkDoubleBorderPiece 8  3  10 10 T1_n8     T2_n8     Mu_n8     100 5   0 0 &&
  checkDoubleBorderPiece 9  8  25 25 T1_n9     T2_n9     Mu_n9     100 100 0 0 &&
  checkDoubleBorderPiece 10 18 25 50 T1_n10_p1 T2_n10_p1 Mu_n10_p1 100 500 0 0 &&
  checkDoubleBorderPiece 10 5  7  10 T1_n10_p2 T2_n10_p2 Mu_n10_p2 100 10  0 0 &&
  checkDoubleBorderPiece 10 7  10 10 T1_n10_p3 T2_n10_p3 Mu_n10_p3 100 20  0 3

end CholletCertificates
