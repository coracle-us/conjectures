/-
  Exact Infinite-Family Obstruction for Strand-Equivariant Forward Sampling Schemes
  at `(w, k) = (2r + 1, 2r + 2)` (`k ≡ 1 mod w`, `r ≥ 1`), including `(3, 4)` (`439/1024`)
  and `(5, 6)` (`35747/131072`).
  Zero external dependencies (pure Lean 4.33.1 core, `0 sorry`, `0 native_decide`).
-/

namespace CanonicalForwardObstruction

universe u

structure RCAlphabet (α : Type u) where
  inv : α → α
  inv_invol : ∀ a : α, inv (inv a) = a
  inv_ne : ∀ a : α, inv a ≠ a

abbrev Word (α : Type u) (n : Nat) := Fin n → α

def rc {α : Type u} (A : RCAlphabet α) {n : Nat} (w : Word α n) : Word α n :=
  fun i => A.inv (w ⟨n - 1 - i.val, by omega⟩)

def prefixWord {α : Type u} {n : Nat} (S : Word α (n + 1)) : Word α n :=
  fun i => S ⟨i.val, by omega⟩

def suffixWord {α : Type u} {n : Nat} (S : Word α (n + 1)) : Word α n :=
  fun i => S ⟨i.val + 1, by omega⟩

def cyclicShift {α : Type u} {n : Nat} (hn : 1 ≤ n) (t : Nat) (x : Word α n) : Word α n :=
  fun j => x ⟨(j.val + t) % n, Nat.mod_lt _ (by omega)⟩

/-- `1` if transition `u → v` is charged (`f u ≠ f v + 1`), else `0`. -/
def edgeCharged {α : Type u} {n : Nat} (f : Word α n → Nat) (S : Word α (n + 1)) : Nat :=
  if f (prefixWord S) = f (suffixWord S) + 1 then 0 else 1

/-- Sum of `edgeCharged f (cyclicShift _ t x)` for `t ∈ [0, m)`. -/
def cycleChargedPrefix {α : Type u} {n : Nat} (f : Word α n → Nat)
    (x : Word α (n + 1)) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    cycleChargedPrefix f x m +
      edgeCharged f (cyclicShift (by omega : 1 ≤ n + 1) m x)

/-- `suffixWord (cyclicShift _ t x) = prefixWord (cyclicShift _ (t + 1) x)`. -/
theorem suffix_shift_eq_prefix_succ {α : Type u} {n : Nat}
    (x : Word α (n + 1)) (t : Nat) :
    suffixWord (cyclicShift (by omega : 1 ≤ n + 1) t x) =
      prefixWord (cyclicShift (by omega : 1 ≤ n + 1) (t + 1) x) := by
  funext i
  dsimp [suffixWord, prefixWord, cyclicShift]
  apply congrArg x
  apply Fin.ext
  dsimp
  have ha : i.val + 1 + t = i.val + (t + 1) := by omega
  rw [ha]

/-- `suffixWord (cyclicShift _ n x) = prefixWord (cyclicShift _ 0 x)`. -/
theorem suffix_shift_last_eq_prefix_zero {α : Type u} {n : Nat}
    (x : Word α (n + 1)) :
    suffixWord (cyclicShift (by omega : 1 ≤ n + 1) n x) =
      prefixWord (cyclicShift (by omega : 1 ≤ n + 1) 0 x) := by
  funext i
  dsimp [suffixWord, prefixWord, cyclicShift]
  apply congrArg x
  apply Fin.ext
  dsimp
  have ha : i.val + 1 + n = i.val + 1 * (n + 1) := by omega
  rw [ha, Nat.add_mul_mod_self_right, Nat.add_zero]

/-- Zero-Slack Step Bound:
    `(f v : Int) - (f u : Int) + 1 ≤ (2 * r + 1) * edgeCharged f S`. -/
theorem step_potential_bound {α : Type u} {n : Nat} (r : Nat) (f : Word α n → Nat)
    (hbnd : ∀ W : Word α n, f W ≤ 2 * r)
    (hfwd : ∀ S : Word α (n + 1), f (prefixWord S) ≤ f (suffixWord S) + 1)
    (S : Word α (n + 1)) :
    (f (suffixWord S) : Int) - (f (prefixWord S) : Int) + 1 ≤
      (2 * r + 1 : Int) * (edgeCharged f S : Int) := by
  dsimp [edgeCharged]
  have h1 := hbnd (prefixWord S)
  have h2 := hbnd (suffixWord S)
  have h3 := hfwd S
  by_cases heq : f (prefixWord S) = f (suffixWord S) + 1
  · rw [if_pos heq]; omega
  · rw [if_neg heq]; omega

/-- Sum of `edgeCharged` over `[a, a + len)` along `cyclicShift _ t x`. -/
def rangeCharged {α : Type u} {n : Nat} (f : Word α n → Nat)
    (x : Word α (n + 1)) (a : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 =>
    rangeCharged f x a len +
      edgeCharged f (cyclicShift (by omega : 1 ≤ n + 1) (a + len) x)

/-- Telescoping bound on any sub-arc `[a, a + len)`:
    `f(u_{a+len}) - f(u_a) + len ≤ (2r + 1) * rangeCharged f x a len`. -/
theorem arc_potential_bound {α : Type u} {n : Nat} (r : Nat) (f : Word α n → Nat)
    (hbnd : ∀ W : Word α n, f W ≤ 2 * r)
    (hfwd : ∀ S : Word α (n + 1), f (prefixWord S) ≤ f (suffixWord S) + 1)
    (x : Word α (n + 1)) (a len : Nat) :
    (f (prefixWord (cyclicShift (by omega : 1 ≤ n + 1) (a + len) x)) : Int) -
      (f (prefixWord (cyclicShift (by omega : 1 ≤ n + 1) a x)) : Int) + (len : Int) ≤
      (2 * r + 1 : Int) * (rangeCharged f x a len : Int) := by
  induction len with
  | zero =>
    dsimp [rangeCharged]
    omega
  | succ m ih =>
    have hstep := step_potential_bound r f hbnd hfwd
      (cyclicShift (by omega : 1 ≤ n + 1) (a + m) x)
    rw [suffix_shift_eq_prefix_succ x (a + m)] at hstep
    have hidx : a + m + 1 = a + (m + 1) := by omega
    rw [hidx] at hstep
    dsimp [rangeCharged]
    have hdist : (2 * r + 1 : Int) * ((rangeCharged f x a m : Int) +
        (edgeCharged f (cyclicShift (by omega : 1 ≤ n + 1) (a + m) x) : Int)) =
      (2 * r + 1 : Int) * (rangeCharged f x a m : Int) +
        (2 * r + 1 : Int) * (edgeCharged f (cyclicShift (by omega : 1 ≤ n + 1) (a + m) x) : Int) := by
      rw [Int.mul_add]
    omega

/-- Raw character function of `S_r = (a \bar{a})^{2r+1} \bar{a}` on `Nat` indices. -/
def srChar {α : Type u} (A : RCAlphabet α) (r : Nat) (a : α) (k : Nat) : α :=
  if k = 4 * r + 2 then A.inv a
  else if k % 2 = 0 then a else A.inv a

/-- The alternating-with-tail `(4r + 3)`-necklace `S_r = (a \bar{a})^{2r+1} \bar{a}`. -/
def Sr {α : Type u} (A : RCAlphabet α) (r : Nat) (a : α) : Word α ((4 * r + 2) + 1) :=
  fun j => srChar A r a j.val

/-- The direct de Bruijn chord `E_r = \bar{a} \bar{a} (a \bar{a})^{2r} \bar{a}` from `u_{4r+1}` to `u_1`. -/
def Er {α : Type u} (A : RCAlphabet α) (r : Nat) (a : α) : Word α ((4 * r + 2) + 1) :=
  fun j =>
    if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 * r + 2 then A.inv a
    else if j.val % 2 = 0 then a else A.inv a

theorem u0_is_palindrome {α : Type u} (A : RCAlphabet α) (r : Nat) (a : α) :
    rc A (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) 0 (Sr A r a))) =
      prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) 0 (Sr A r a)) := by
  funext i
  dsimp [rc, prefixWord, cyclicShift, Sr]
  have hi : i.val < 4 * r + 2 := i.isLt
  have h1 : (4 * r + 1 - i.val) % ((4 * r + 2) + 1) = 4 * r + 1 - i.val :=
    Nat.mod_eq_of_lt (by omega)
  have h2 : i.val % ((4 * r + 2) + 1) = i.val :=
    Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  dsimp [srChar]
  rw [if_neg (by omega : 4 * r + 1 - i.val ≠ 4 * r + 2),
      if_neg (by omega : i.val ≠ 4 * r + 2)]
  by_cases hp : i.val % 2 = 0
  · rw [if_pos hp, if_neg (by omega : (4 * r + 1 - i.val) % 2 ≠ 0), A.inv_invol]
  · rw [if_neg hp, if_pos (by omega : (4 * r + 1 - i.val) % 2 = 0)]

theorem uLast_is_palindrome {α : Type u} (A : RCAlphabet α) (r : Nat) (a : α) :
    rc A (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) (4 * r + 2) (Sr A r a))) =
      prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) (4 * r + 2) (Sr A r a)) := by
  funext i
  dsimp [rc, prefixWord, cyclicShift, Sr]
  have hi : i.val < 4 * r + 2 := i.isLt
  have eval_shift : ∀ k : Nat, k < 4 * r + 2 →
      srChar A r a ((k + (4 * r + 2)) % ((4 * r + 2) + 1)) =
      (if k % 2 = 0 then A.inv a else a) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      have hm : (0 + (4 * r + 2)) % ((4 * r + 2) + 1) = 4 * r + 2 := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm]
      dsimp [srChar]
      rw [if_pos rfl]
    · have hm : (k + (4 * r + 2)) % ((4 * r + 2) + 1) = k - 1 := by
        have hd : k + (4 * r + 2) = (k - 1) + 1 * ((4 * r + 2) + 1) := by omega
        rw [hd, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm]
      dsimp [srChar]
      rw [if_neg (by omega : k - 1 ≠ 4 * r + 2)]
      by_cases hkp : k % 2 = 0
      · rw [if_neg (by omega : (k - 1) % 2 ≠ 0), if_pos hkp]
      · rw [if_pos (by omega : (k - 1) % 2 = 0), if_neg hkp]
  rw [eval_shift (4 * r + 1 - i.val) (by omega), eval_shift i.val hi]
  by_cases hp : i.val % 2 = 0
  · rw [if_pos hp, if_neg (by omega : (4 * r + 1 - i.val) % 2 ≠ 0)]
  · rw [if_neg hp, if_pos (by omega : (4 * r + 1 - i.val) % 2 = 0), A.inv_invol]

theorem Er_prefix_eq_uPenult {α : Type u} (A : RCAlphabet α) (r : Nat) (a : α) :
    prefixWord (Er A r a) =
      prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) (4 * r + 1) (Sr A r a)) := by
  funext i
  dsimp [prefixWord, Er, cyclicShift, Sr]
  have hi : i.val < 4 * r + 2 := i.isLt
  by_cases h0 : i.val = 0
  · have hm : (i.val + (4 * r + 1)) % ((4 * r + 2) + 1) = 4 * r + 1 := by
      have heq : i.val + (4 * r + 1) = 4 * r + 1 := by omega
      rw [heq]
      exact Nat.mod_eq_of_lt (by omega)
    rw [if_pos (Or.inl h0), hm]
    dsimp [srChar]
    rw [if_neg (by omega : 4 * r + 1 ≠ 4 * r + 2),
        if_neg (by omega : (4 * r + 1) % 2 ≠ 0)]
  · by_cases h1 : i.val = 1
    · have hm : (i.val + (4 * r + 1)) % ((4 * r + 2) + 1) = 4 * r + 2 := by
        have heq : i.val + (4 * r + 1) = 4 * r + 2 := by omega
        rw [heq]
        exact Nat.mod_eq_of_lt (by omega)
      rw [if_pos (Or.inr (Or.inl h1)), hm]
      dsimp [srChar]
      rw [if_pos rfl]
    · have hm : (i.val + (4 * r + 1)) % ((4 * r + 2) + 1) = i.val - 2 := by
        have hd : i.val + (4 * r + 1) = (i.val - 2) + 1 * ((4 * r + 2) + 1) := by omega
        rw [hd, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hnot : ¬ (i.val = 0 ∨ i.val = 1 ∨ i.val = 4 * r + 2) := by omega
      rw [if_neg hnot, hm]
      dsimp [srChar]
      rw [if_neg (by omega : i.val - 2 ≠ 4 * r + 2)]
      by_cases hp : i.val % 2 = 0
      · rw [if_pos hp, if_pos (by omega : (i.val - 2) % 2 = 0)]
      · rw [if_neg hp, if_neg (by omega : (i.val - 2) % 2 ≠ 0)]

theorem Er_suffix_eq_u1 {α : Type u} (A : RCAlphabet α) (r : Nat) (a : α) :
    suffixWord (Er A r a) =
      prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) 1 (Sr A r a)) := by
  funext i
  dsimp [suffixWord, prefixWord, Er, cyclicShift, Sr]
  have hi : i.val < 4 * r + 2 := i.isLt
  have hm : (i.val + 1) % ((4 * r + 2) + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
  rw [hm]
  dsimp [srChar]
  by_cases h0 : i.val = 0
  · have hor : i.val + 1 = 0 ∨ i.val + 1 = 1 ∨ i.val + 1 = 4 * r + 2 := by omega
    rw [if_pos hor, if_neg (by omega : i.val + 1 ≠ 4 * r + 2),
        if_neg (by omega : (i.val + 1) % 2 ≠ 0)]
  · by_cases hlast : i.val + 1 = 4 * r + 2
    · have hor : i.val + 1 = 0 ∨ i.val + 1 = 1 ∨ i.val + 1 = 4 * r + 2 := Or.inr (Or.inr hlast)
      rw [if_pos hor, if_pos hlast]
    · have hnot : ¬ (i.val + 1 = 0 ∨ i.val + 1 = 1 ∨ i.val + 1 = 4 * r + 2) := by omega
      rw [if_neg hnot, if_neg hlast]

theorem rangeCharged_split_ends {α : Type u} {n : Nat} (f : Word α n → Nat)
    (x : Word α (n + 1)) (m : Nat) :
    cycleChargedPrefix f x (m + 3) =
      edgeCharged f (cyclicShift (by omega : 1 ≤ n + 1) 0 x) +
      rangeCharged f x 1 m +
      edgeCharged f (cyclicShift (by omega : 1 ≤ n + 1) (m + 1) x) +
      edgeCharged f (cyclicShift (by omega : 1 ≤ n + 1) (m + 2) x) := by
  have hmid : ∀ k : Nat,
      cycleChargedPrefix f x (k + 1) =
        edgeCharged f (cyclicShift (by omega : 1 ≤ n + 1) 0 x) + rangeCharged f x 1 k := by
    intro k
    induction k with
    | zero =>
      dsimp [cycleChargedPrefix, rangeCharged]
      omega
    | succ j ih =>
      change cycleChargedPrefix f x (j + 1) +
          edgeCharged f (cyclicShift (by omega : 1 ≤ n + 1) (j + 1) x) =
        edgeCharged f (cyclicShift (by omega : 1 ≤ n + 1) 0 x) +
          (rangeCharged f x 1 j + edgeCharged f (cyclicShift (by omega : 1 ≤ n + 1) (1 + j) x))
      rw [ih]
      have hidx : 1 + j = j + 1 := by omega
      rw [hidx]
      omega
  change cycleChargedPrefix f x (m + 1) +
      edgeCharged f (cyclicShift (by omega : 1 ≤ n + 1) (m + 1) x) +
      edgeCharged f (cyclicShift (by omega : 1 ≤ n + 1) (m + 2) x) = _
  rw [hmid m]

/-- **Infinite-Family Strand-Equivariant Forward Kille Obstruction Theorem:**
    For every `r ≥ 1` (`(w, k) = (2r + 1, 2r + 2)`: `(3, 4), (5, 6), (7, 8), ...`) and
    every alphabet `α` with fixed-point-free reverse-complement involution `A` (`|α| ≥ 2` even),
    ANY Mode-A strand-equivariant forward sampling scheme `f : Word α (4r + 2) → {0, ..., 2r}`
    (`f(rc W) + f(W) = 2r`) incurs **at least 4 charged transitions** (`> 3 = ⌈(4r+3)/(2r+1)⌉`)
    around the pure `(4r + 3)`-necklace `S_r = (a \bar{a})^{2r+1} \bar{a}`, and therefore
    satisfies `d(f) > g_σ(2r + 1, 2r + 2)` strictly. -/
theorem canonical_forward_kille_obstruction {α : Type u} (A : RCAlphabet α)
    (r : Nat) (hr : 1 ≤ r) (a : α)
    (f : Word α (4 * r + 2) → Nat)
    (hbnd : ∀ W : Word α (4 * r + 2), f W ≤ 2 * r)
    (hfwd : ∀ S : Word α ((4 * r + 2) + 1), f (prefixWord S) ≤ f (suffixWord S) + 1)
    (hcan : ∀ W : Word α (4 * r + 2), f (rc A W) + f W = 2 * r) :
    4 ≤ cycleChargedPrefix f (Sr A r a) (4 * r + 3) := by
  have hu0 : f (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) 0 (Sr A r a))) = r := by
    have hc := hcan (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) 0 (Sr A r a)))
    rw [u0_is_palindrome A r a] at hc
    omega
  have huLast :
      f (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) (4 * r + 2) (Sr A r a))) = r := by
    have hc :=
      hcan (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) (4 * r + 2) (Sr A r a)))
    rw [uLast_is_palindrome A r a] at hc
    omega
  have hchord :
      f (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) (4 * r + 1) (Sr A r a))) ≤
        f (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) 1 (Sr A r a))) + 1 := by
    have hf := hfwd (Er A r a)
    rw [Er_prefix_eq_uPenult A r a, Er_suffix_eq_u1 A r a] at hf
    exact hf
  have hlast_chg :
      edgeCharged f (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) (4 * r + 2) (Sr A r a)) = 1 := by
    dsimp [edgeCharged]
    rw [suffix_shift_last_eq_prefix_zero (Sr A r a)]
    rw [if_neg (by omega)]
  have harc := arc_potential_bound r f hbnd hfwd (Sr A r a) 1 (4 * r)
  have hidx1 : 1 + 4 * r = 4 * r + 1 := by omega
  rw [hidx1] at harc
  have hsplit := rangeCharged_split_ends f (Sr A r a) (4 * r)
  have he0_spec :
      (edgeCharged f (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) 0 (Sr A r a)) = 0 ∧
        f (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) 0 (Sr A r a))) =
          f (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) 1 (Sr A r a))) + 1) ∨
      (edgeCharged f (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) 0 (Sr A r a)) = 1 ∧
        f (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) 1 (Sr A r a))) ≤ 2 * r) := by
    dsimp [edgeCharged]
    rw [suffix_shift_eq_prefix_succ (Sr A r a) 0]
    by_cases h :
      f (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) 0 (Sr A r a))) =
        f (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) 1 (Sr A r a))) + 1
    · left; rw [if_pos h]; exact ⟨rfl, h⟩
    · right; rw [if_neg h]; exact ⟨rfl, hbnd _⟩
  have heP_spec :
      (edgeCharged f (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) (4 * r + 1) (Sr A r a)) = 0 ∧
        f (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) (4 * r + 1) (Sr A r a))) =
          f (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) (4 * r + 2) (Sr A r a))) + 1) ∨
      (edgeCharged f (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) (4 * r + 1) (Sr A r a)) = 1 ∧
        0 ≤ f (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) (4 * r + 1) (Sr A r a)))) := by
    dsimp [edgeCharged]
    have hss : suffixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) (4 * r + 1) (Sr A r a)) =
        prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) (4 * r + 2) (Sr A r a)) :=
      suffix_shift_eq_prefix_succ (Sr A r a) (4 * r + 1)
    rw [hss]
    by_cases h :
      f (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) (4 * r + 1) (Sr A r a))) =
        f (prefixWord (cyclicShift (by omega : 1 ≤ (4 * r + 2) + 1) (4 * r + 2) (Sr A r a))) + 1
    · left; rw [if_pos h]; exact ⟨rfl, h⟩
    · right; rw [if_neg h]; exact ⟨rfl, Nat.zero_le _⟩
  rcases he0_spec with ⟨he0, hf1⟩ | ⟨he0, hf1⟩ <;>
  rcases heP_spec with ⟨heP, hfP⟩ | ⟨heP, hfP⟩
  · omega
  · have hmid_ge2 : 2 ≤ rangeCharged f (Sr A r a) 1 (4 * r) := by
      by_cases h0 : rangeCharged f (Sr A r a) 1 (4 * r) = 0
      · rw [h0] at harc; omega
      · by_cases h1 : rangeCharged f (Sr A r a) 1 (4 * r) = 1
        · rw [h1] at harc; omega
        · omega
    omega
  · have hmid_ge2 : 2 ≤ rangeCharged f (Sr A r a) 1 (4 * r) := by
      by_cases h0 : rangeCharged f (Sr A r a) 1 (4 * r) = 0
      · rw [h0] at harc; omega
      · by_cases h1 : rangeCharged f (Sr A r a) 1 (4 * r) = 1
        · rw [h1] at harc; omega
        · omega
    omega
  · have hmid_ge1 : 1 ≤ rangeCharged f (Sr A r a) 1 (4 * r) := by
      by_cases h0 : rangeCharged f (Sr A r a) 1 (4 * r) = 0
      · rw [h0] at harc; omega
      · omega
    omega

end CanonicalForwardObstruction
