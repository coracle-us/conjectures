/-
  PassSub.Defs
  Core definitions for 3-move reverse-mex, periodic subtraction cycles,
  Larsson-Manabe-Miyadera Condition (a), and modular index arithmetic.
-/

import AdditiveSub.Duality

namespace PassSub

open AdditiveSub

def mex3 (a b c : Nat) : Nat := mex [a, b, c]

def revMex3 (g : Nat → Nat) (s1 s2 s3 x : Nat) : Nat :=
  mex3 (g (x + s1)) (g (x + s2)) (g (x + s3))

/-- Modular backward step `(a - b) mod p` defined without `Nat` truncation. -/
def subMod (a b p : Nat) : Nat :=
  (a + p - b % p) % p

theorem subMod_lt {a b p : Nat} (hp : 0 < p) : subMod a b p < p :=
  Nat.mod_lt _ hp

theorem subMod_zero {a p : Nat} : subMod a 0 p = a % p := by
  unfold subMod
  rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]

theorem subMod_add_right {a b p : Nat} (hp : 0 < p) :
    (subMod a b p + b) % p = a % p := by
  unfold subMod
  have hb : b % p < p := Nat.mod_lt b hp
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hdm := Nat.div_add_mod b p
  have h1 : a + p - b % p + b = a + (b / p + 1) * p := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (b / p) p]
    omega
  rw [h1, Nat.add_mul_mod_self_right]

theorem add_subMod_eq {a b p : Nat} (hp : 0 < p) (hle : b ≤ a) :
    subMod a b p = (a - b) % p := by
  unfold subMod
  have hb : b % p < p := Nat.mod_lt b hp
  have hdm := Nat.div_add_mod b p
  have h1 : a + p - b % p = (a - b) + (b / p + 1) * p := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (b / p) p]
    omega
  rw [h1, Nat.add_mul_mod_self_right]

theorem subMod_subMod {a b c p : Nat} (hp : 0 < p) :
    subMod (subMod a b p) c p = subMod a (b + c) p := by
  unfold subMod
  have hb : b % p < p := Nat.mod_lt b hp
  have hc : c % p < p := Nat.mod_lt c hp
  rw [Nat.add_sub_assoc (Nat.le_of_lt hc)]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hbc_eq : (b + c) % p = (b % p + c % p) % p := Nat.add_mod b c p
  by_cases hsum : b % p + c % p < p
  · have hmod : (b + c) % p = b % p + c % p := by
      rw [hbc_eq, Nat.mod_eq_of_lt hsum]
    have hstep : a + p - b % p + (p - c % p) = (a + p - (b + c) % p) + 1 * p := by omega
    rw [hstep, Nat.add_mul_mod_self_right]
  · have hge : p ≤ b % p + c % p := by omega
    have hlt2 : b % p + c % p - p < p := by omega
    have hmod : (b + c) % p = b % p + c % p - p := by
      rw [hbc_eq, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    have hstep : a + p - b % p + (p - c % p) = a + p - (b + c) % p := by omega
    rw [hstep]

/-- Reverse-mex holds everywhere from `x = q` onward. -/
def RevMexFrom (g : Nat → Nat) (q s1 s2 s3 : Nat) : Prop :=
  ∀ x, q ≤ x → g x = revMex3 g s1 s2 s3 x

/-- Larsson-Manabe-Miyadera Condition (a) (`arXiv:2605.14321`, Section 7)
    on the eventual periodic block `[q, q + p)`. -/
def SatisfiesCondA (g : Nat → Nat) (q p s1 s3 : Nat) : Prop :=
  0 < p ∧
  ∀ w d : Nat,
    w < p →
    g (q + w) = 0 →
    4 ≤ d →
    d % 2 = 0 →
    g (q + subMod w (d * s1) p) = 0 →
    (∀ k : Nat, 1 ≤ k → k < d → g (q + subMod w (k * s1) p) ≠ 0) →
    g (q + subMod (w + s3) s1 p) ≠ 0 ∧ g (q + subMod (w + s3) (3 * s1) p) = 0

/-- Pointwise symmetrized Condition (a): at every zero `w < p` whose minimal backward gap
    `d` along `-s1 (mod p)` is even with `d ≥ 4`, the Condition (a) witness holds along
    either `s3` or `s2`. -/
def SatisfiesCondASym (g : Nat → Nat) (q p s1 s2 s3 : Nat) : Prop :=
  0 < p ∧
  ∀ w d : Nat,
    w < p →
    g (q + w) = 0 →
    4 ≤ d →
    d % 2 = 0 →
    g (q + subMod w (d * s1) p) = 0 →
    (∀ k : Nat, 1 ≤ k → k < d → g (q + subMod w (k * s1) p) ≠ 0) →
    ((g (q + subMod (w + s3) s1 p) ≠ 0 ∧ g (q + subMod (w + s3) (3 * s1) p) = 0) ∨
     (g (q + subMod (w + s2) s1 p) ≠ 0 ∧ g (q + subMod (w + s2) (3 * s1) p) = 0))

end PassSub
