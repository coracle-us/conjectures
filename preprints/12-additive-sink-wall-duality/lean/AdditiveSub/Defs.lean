/-
  AdditiveSub.Defs
  Exact definitions for 3-move additive subtraction games S(m, delta) = {m, m + delta, 2m + delta}
  under the classical Wall convention and the Sink convention (arXiv:2601.18715v3).
-/

namespace AdditiveSub

/-- Minimum excluded nonnegative integer among a list of values (at most 3 options). -/
def mex (xs : List Nat) : Nat :=
  if 0 ∉ xs then 0
  else if 1 ∉ xs then 1
  else if 2 ∉ xs then 2
  else 3

theorem mex_lt_four (xs : List Nat) : mex xs < 4 := by
  unfold mex
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem mex_eq_zero_iff (xs : List Nat) : mex xs = 0 ↔ 0 ∉ xs := by
  unfold mex
  by_cases h0 : 0 ∈ xs <;> simp [h0]
  by_cases h1 : 1 ∈ xs <;> simp [h1]
  split <;> omega

theorem mex_eq_one_iff (xs : List Nat) : mex xs = 1 ↔ 0 ∈ xs ∧ 1 ∉ xs := by
  unfold mex
  by_cases h0 : 0 ∈ xs <;> simp [h0]
  by_cases h1 : 1 ∈ xs <;> simp [h1]
  split <;> omega

theorem mex_eq_two_iff (xs : List Nat) : mex xs = 2 ↔ 0 ∈ xs ∧ 1 ∈ xs ∧ 2 ∉ xs := by
  unfold mex
  by_cases h0 : 0 ∈ xs <;> simp [h0]
  by_cases h1 : 1 ∈ xs <;> simp [h1]

theorem not_mem_three_of_len_le_three {xs : List Nat} (hlen : xs.length ≤ 3)
    (h0 : 0 ∈ xs) (h1 : 1 ∈ xs) (h2 : 2 ∈ xs) : 3 ∉ xs := by
  intro h3
  match xs with
  | [] => simp at h0
  | [_] =>
    simp at h0 h1
    omega
  | [a, b] =>
    simp at h0 h1 h2
    omega
  | [a, b, c] =>
    simp at h0 h1 h2 h3
    omega
  | _ :: _ :: _ :: _ :: _ => simp at hlen

theorem mex_ne_of_mem {xs : List Nat} (hlen : xs.length ≤ 3) {v : Nat} (hv : v ∈ xs) :
    mex xs ≠ v := by
  intro heq
  unfold mex at heq
  by_cases h0 : 0 ∈ xs
  · simp [h0] at heq
    by_cases h1 : 1 ∈ xs
    · simp [h1] at heq
      by_cases h2 : 2 ∈ xs
      · simp [h2] at heq
        rw [← heq] at hv
        exact not_mem_three_of_len_le_three hlen h0 h1 h2 hv
      · simp [h2] at heq; subst heq; exact h2 hv
    · simp [h1] at heq; subst heq; exact h1 hv
  · simp [h0] at heq; subst heq; exact h0 hv

theorem mex_eq_three_of_len_le_three {xs : List Nat} (hlen : xs.length ≤ 3) :
    mex xs = 3 ↔ 0 ∈ xs ∧ 1 ∈ xs ∧ 2 ∈ xs ∧ 3 ∉ xs := by
  constructor
  · intro h
    unfold mex at h
    by_cases h0 : 0 ∈ xs <;> simp [h0] at h
    by_cases h1 : 1 ∈ xs <;> simp [h1] at h
    by_cases h2 : 2 ∈ xs <;> simp [h2] at h
    exact ⟨h0, h1, h2, not_mem_three_of_len_le_three hlen h0 h1 h2⟩
  · rintro ⟨h0, h1, h2, _⟩
    unfold mex
    simp [h0, h1, h2]

/-- Wall subtraction nim-values for additive set S = {s1, s2, s1 + s2}, starting at x = 0. -/
def vWall (s1 s2 x : Nat) : Nat :=
  if _ : s1 = 0 ∨ s2 = 0 then 0
  else
    mex (
      (if s1 ≤ x then [vWall s1 s2 (x - s1)] else []) ++
      (if s2 ≤ x then [vWall s1 s2 (x - s2)] else []) ++
      (if s1 + s2 ≤ x then [vWall s1 s2 (x - (s1 + s2))] else [])
    )
termination_by x
decreasing_by all_goals omega

theorem vWall_eq (hs1 : 0 < s1) (hs2 : 0 < s2) (x : Nat) :
    vWall s1 s2 x = mex (
      (if s1 ≤ x then [vWall s1 s2 (x - s1)] else []) ++
      (if s2 ≤ x then [vWall s1 s2 (x - s2)] else []) ++
      (if s1 + s2 ≤ x then [vWall s1 s2 (x - (s1 + s2))] else [])
    ) := by
  rw [vWall]
  have h : ¬(s1 = 0 ∨ s2 = 0) := by omega
  simp [h]

def wallOpts (s1 s2 x : Nat) : List Nat :=
  (if s1 ≤ x then [vWall s1 s2 (x - s1)] else []) ++
  (if s2 ≤ x then [vWall s1 s2 (x - s2)] else []) ++
  (if s1 + s2 ≤ x then [vWall s1 s2 (x - (s1 + s2))] else [])

theorem wallOpts_length_le_three (s1 s2 x : Nat) : (wallOpts s1 s2 x).length ≤ 3 := by
  unfold wallOpts
  simp only [List.length_append]
  split <;> split <;> split <;> simp

theorem vWall_eq_mex_wallOpts (hs1 : 0 < s1) (hs2 : 0 < s2) (x : Nat) :
    vWall s1 s2 x = mex (wallOpts s1 s2 x) :=
  vWall_eq hs1 hs2 x

theorem vWall_lt_four (hs1 : 0 < s1) (hs2 : 0 < s2) (x : Nat) : vWall s1 s2 x < 4 := by
  rw [vWall_eq_mex_wallOpts hs1 hs2]
  exact mex_lt_four _

/-- Sink subtraction nim-values for additive set S = {s1, s2, s1 + s2}:
    x = 0 (and implicitly x <= 0 via Nat subtraction) is in the sink with value 0. -/
def vSink (s1 s2 y : Nat) : Nat :=
  if _ : y = 0 ∨ s1 = 0 ∨ s2 = 0 then 0
  else
    mex [vSink s1 s2 (y - s1), vSink s1 s2 (y - s2), vSink s1 s2 (y - (s1 + s2))]
termination_by y
decreasing_by all_goals omega

@[simp]
theorem vSink_zero (s1 s2 : Nat) : vSink s1 s2 0 = 0 := by
  rw [vSink]
  simp

def sinkOpts (s1 s2 y : Nat) : List Nat :=
  [vSink s1 s2 (y - s1), vSink s1 s2 (y - s2), vSink s1 s2 (y - (s1 + s2))]

theorem sinkOpts_length (s1 s2 y : Nat) : (sinkOpts s1 s2 y).length ≤ 3 := by
  simp [sinkOpts]

theorem vSink_eq (hs1 : 0 < s1) (hs2 : 0 < s2) (hy : 0 < y) :
    vSink s1 s2 y = mex (sinkOpts s1 s2 y) := by
  rw [vSink]
  have h : ¬(y = 0 ∨ s1 = 0 ∨ s2 = 0) := by omega
  simp [h, sinkOpts]

theorem vSink_lt_four (s1 s2 y : Nat) : vSink s1 s2 y < 4 := by
  by_cases h : y = 0 ∨ s1 = 0 ∨ s2 = 0
  · rw [vSink]; simp [h]
  · rw [vSink_eq (by omega) (by omega) (by omega)]
    exact mex_lt_four _

/-- The involution sigma = (0 <-> 2)(1)(3) from arXiv:2601.18715v3. -/
def sigma : Nat → Nat
  | 0 => 2
  | 1 => 1
  | 2 => 0
  | n => n

@[simp] theorem sigma_zero : sigma 0 = 2 := rfl
@[simp] theorem sigma_one : sigma 1 = 1 := rfl
@[simp] theorem sigma_two : sigma 2 = 0 := rfl
@[simp] theorem sigma_three : sigma 3 = 3 := rfl

theorem sigma_invol (n : Nat) : sigma (sigma n) = n := by
  rcases n with _ | _ | _ | n <;> rfl

/-- Remainder d = delta mod (2m) in [0, 2m - 1]. -/
def dRem (m delta : Nat) : Nat := delta % (2 * m)

/-- Period length p(m, delta) from Theorem 1 (thm:main) of arXiv:2601.18715v3. -/
def pPeriod (m delta : Nat) : Nat :=
  let d := delta % (2 * m)
  if d ≤ m then 3 * m + 2 * delta - d
  else m * (m + 2 * delta + d) / Nat.gcd m d

/-- Jump threshold D(m, delta) in Winning Ways / Flammenkamp's formula. -/
def dJump (m delta : Nat) : Nat :=
  let q := delta / (2 * m)
  let d := delta % (2 * m)
  if d ≤ m then (q + 1) * m else q * m + d

/-- Classical Winning Ways / Flammenkamp P-position sequence w_n for S(m, delta). -/
def wSeq (m delta n : Nat) : Nat :=
  n + m * (n / m) + (m + delta) * (n / dJump m delta)

/-- Index-period N(m, delta) such that w_{n + N} = w_n + p. -/
def nPeriod (m delta : Nat) : Nat :=
  let q := delta / (2 * m)
  let d := delta % (2 * m)
  if d ≤ m then (q + 1) * m
  else (m / Nat.gcd m d) * (q * m + d)

end AdditiveSub
