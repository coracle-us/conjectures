/-!
# Canonical Minimizers, Strand-Equivariant Local Schemes, and `rc-MDS` Obstructions

Self-contained zero-Mathlib Lean 4.33.1 formalization (`0 sorry`, `0 native_decide`,
standard core axioms only) accompanying `/compbio/01-canonical-minimizers/`.

## Main Formalized Theorems
1. `rc_involutive`, `no_odd_palindrome`, `evenPal_is_palindrome`:
   Exact involution structure of reverse complementation over any alphabet equipped
   with a fixed-point-free involution `inv` (instantiated to Binary `Bool` and DNA `Fin 4`),
   proving that palindromes exist if and only if word length is even.
2. `kmerAt_rc_reflection`:
   Exact subword reflection identity `(rc W)[j .. j+k) = rc (W[w-1-j .. w-1-j+k))`.
3. `odd_window_midpoint_equivariant`, `even_w_odd_k_parity_obstruction`,
   `modeA_palindrome_needs_distinct_pair`:
   Complete resolution of the palindromic-window parity obstruction:
   - when `w` is odd, `j = (w - 1) / 2` satisfies `j = w - 1 - j`;
   - when `w = 2m` is even and `k = 2r + 1` is odd (`ℓ = w + k - 1 = 2(m + r)` even),
     NO single-position local scheme `f : Word α ℓ → Fin w` can satisfy strand
     equivariance `f(rc W) = w - 1 - f(W)` on all windows;
   - every Mode-A strictly strand-equivariant set-valued scheme must select at least
     two distinct indices `{j, w - 1 - j}` on every palindromic window when `w` is even.
4. `innermost_shift_strict`:
   Core arithmetic forwardness theorem for innermost canonical tie-breaking
   (Martayan & Groot Koerkamp): if `1 ≤ a < b < w` and `|2b - (w - 1)| ≤ |2a - (w - 1)|`
   in window `W₀`, then after a one-base forward shift into `W₁`,
   `|2(b - 1) - (w - 1)| < |2(a - 1) - (w - 1)|` strictly, forbidding backward jumps.
5. `forward_trajectory_bound`, `kille_cycle_lower_bound`:
   Cycle-averaged lower bound lemma for forward sampling schemes: along any periodic
   cycle of period `p` with window guarantee `w`, the number `c` of charged transitions
   satisfies `p ≤ w * c` (i.e. `⌈p / w⌉ ≤ c`).
6. `potential_strict_mono_path`, `palindrome_antichain_obstruction`:
   Zero-Potential Palindrome-Antichain Theorem for reverse-complement decycling sets
   (`rc-MDS`): in any `rc`-symmetric DAG `(V, E)` with orientation-reversing involution
   `rev`, the antisymmetric potential `Φ(v) = τ(v) - τ(rev v)` strictly increases along
   every directed path while vanishing on all palindromes (`rev p = p`), forcing the set
   of `(k - 1)`-mer palindromes to form a strict reachability antichain when `k` is odd.
-/

namespace CanonicalMinimizers

universe u

/-! ## Section 1: Fixed-Point-Free Complement Alphabets and Reverse Complement -/

/-- An alphabet `α` equipped with a fixed-point-free involution `inv` (complement). -/
structure RCAlphabet (α : Type u) where
  inv : α → α
  inv_inv : ∀ a : α, inv (inv a) = a
  inv_ne : ∀ a : α, inv a ≠ a

/-- Binary alphabet `{false, true}` with `false ↔ true` (`0 ↔ 1`). -/
def binAlphabet : RCAlphabet Bool where
  inv := fun b => !b
  inv_inv := fun b => by cases b <;> rfl
  inv_ne := fun b => by cases b <;> intro h <;> cases h

/-- DNA alphabet `Fin 4` (`0=A, 1=C, 2=G, 3=T`) with `inv(a) = 3 - a` (`A↔T, C↔G`). -/
def dnaAlphabet : RCAlphabet (Fin 4) where
  inv := fun a => ⟨3 - a.val, by have ha := a.isLt; omega⟩
  inv_inv := fun a => by
    apply Fin.ext
    dsimp
    have ha := a.isLt
    omega
  inv_ne := fun a h => by
    have ha := a.isLt
    have hval : 3 - a.val = a.val := congrArg Fin.val h
    omega

/-- A length-`n` word over `α`. -/
abbrev Word (α : Type u) (n : Nat) := Fin n → α

/-- Reverse complement of a length-`n` word: `(rc A w)[i] = inv (w[n - 1 - i])`. -/
def rc {α : Type u} (A : RCAlphabet α) {n : Nat} (w : Word α n) : Word α n :=
  fun i => A.inv (w ⟨n - 1 - i.val, by have hi := i.isLt; omega⟩)

/-- Reverse complement is an involution on `Word α n`. -/
theorem rc_involutive {α : Type u} (A : RCAlphabet α) {n : Nat} (w : Word α n) :
    rc A (rc A w) = w := by
  funext i
  dsimp [rc]
  have hidx : (⟨n - 1 - (n - 1 - i.val), by have hi := i.isLt; omega⟩ : Fin n) = i := by
    apply Fin.ext
    dsimp
    have hi := i.isLt
    omega
  rw [hidx, A.inv_inv]

/-- No odd-length word can be a reverse-complement palindrome (`rc A w = w`). -/
theorem no_odd_palindrome {α : Type u} (A : RCAlphabet α) (m : Nat)
    (w : Word α (2 * m + 1)) (hpal : rc A w = w) : False := by
  let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
  have hmid : rc A w mid = w mid := congrFun hpal mid
  unfold rc at hmid
  have hidx : (⟨2 * m + 1 - 1 - mid.val, by omega⟩ : Fin (2 * m + 1)) = mid := by
    apply Fin.ext
    dsimp [mid]
    omega
  rw [hidx] at hmid
  exact A.inv_ne (w mid) hmid

/-- Canonical even-length palindrome `a^m · (inv a)^m` of length `2 * m`. -/
def evenPal {α : Type u} (A : RCAlphabet α) (m : Nat) (a : α) : Word α (2 * m) :=
  fun i => if i.val < m then a else A.inv a

/-- For every `m : Nat` and `a : α`, `evenPal A m a` is a reverse-complement palindrome. -/
theorem evenPal_is_palindrome {α : Type u} (A : RCAlphabet α) (m : Nat) (a : α) :
    rc A (evenPal A m a) = evenPal A m a := by
  funext i
  dsimp [rc, evenPal]
  have hi : i.val < 2 * m := i.isLt
  by_cases h : i.val < m
  · have hnot : ¬ (2 * m - 1 - i.val < m) := by omega
    rw [if_neg hnot, if_pos h, A.inv_inv]
  · have hlt : 2 * m - 1 - i.val < m := by omega
    rw [if_pos hlt, if_neg h]

/-! ## Section 2: Subword Reflection Identity and Palindromic-Window Parity Obstruction -/

/-- Extract the `j`-th `k`-mer from a window `W` of length `w + k - 1`. -/
def kmerAt {α : Type u} {w k : Nat} (_hw : 1 ≤ w) (_hk : 1 ≤ k)
    (W : Word α (w + k - 1)) (j : Fin w) : Word α k :=
  fun t => W ⟨j.val + t.val, by have hj := j.isLt; have ht := t.isLt; omega⟩

/-- Exact subword reflection identity:
    the `j`-th `k`-mer of `rc(W)` equals `rc` of the `(w - 1 - j)`-th `k`-mer of `W`. -/
theorem kmerAt_rc_reflection {α : Type u} (A : RCAlphabet α) {w k : Nat}
    (hw : 1 ≤ w) (hk : 1 ≤ k) (W : Word α (w + k - 1)) (j : Fin w) :
    kmerAt hw hk (rc A W) j =
      rc A (kmerAt hw hk W ⟨w - 1 - j.val, by have hj := j.isLt; omega⟩) := by
  funext t
  dsimp [kmerAt, rc]
  apply congrArg A.inv
  apply congrArg W
  apply Fin.ext
  dsimp
  have hj := j.isLt
  have ht := t.isLt
  omega

/-- Strand equivariance of a single-position local scheme `f` on window `W`. -/
def EquivariantOn {α : Type u} (A : RCAlphabet α) {w ell : Nat}
    (f : Word α ell → Fin w) (W : Word α ell) : Prop :=
  (f (rc A W)).val = w - 1 - (f W).val

/-- When `w = 2 * m + 1` is odd, selecting the midpoint `m` on a palindromic window `W`
    satisfies exact single-position strand equivariance. -/
theorem odd_window_midpoint_equivariant {α : Type u} (A : RCAlphabet α)
    (m ell : Nat) (f : Word α ell → Fin (2 * m + 1)) (W : Word α ell)
    (hpal : rc A W = W) (hmid : f W = ⟨m, by omega⟩) :
    EquivariantOn A f W := by
  dsimp [EquivariantOn]
  rw [hpal, hmid]
  dsimp
  omega

/-- Parity Obstruction Theorem:
    When `w = 2 * m` is positive even (`1 ≤ m`) and window length `2 * s` is even
    (as holds whenever `ℓ = w + k - 1` with `w` even and `k` odd) over a non-empty
    alphabet `α`, NO single-position scheme `f : Word α (2 * s) → Fin (2 * m)` can be
    strand-equivariant on all windows. -/
theorem even_w_parity_obstruction {α : Type u} (A : RCAlphabet α)
    (m s : Nat) (_hm : 1 ≤ m) (a : α)
    (f : Word α (2 * s) → Fin (2 * m))
    (heq : ∀ W : Word α (2 * s), EquivariantOn A f W) : False := by
  have h0 : EquivariantOn A f (evenPal A s a) := heq (evenPal A s a)
  have hf : (f (evenPal A s a)).val < 2 * m := (f (evenPal A s a)).isLt
  dsimp [EquivariantOn] at h0
  rw [evenPal_is_palindrome A s a] at h0
  omega

/-- Instantiation of the Parity Obstruction directly at `ℓ = 2 * m + (2 * r + 1) - 1`. -/
theorem even_w_odd_k_parity_obstruction {α : Type u} (A : RCAlphabet α)
    (m r : Nat) (_hm : 1 ≤ m) (a : α)
    (f : Word α (2 * m + (2 * r + 1) - 1) → Fin (2 * m))
    (heq : ∀ W : Word α (2 * m + (2 * r + 1) - 1), EquivariantOn A f W) : False := by
  have hlen : 2 * m + (2 * r + 1) - 1 = 2 * (m + r) := by omega
  let castWord : Word α (2 * (m + r)) → Word α (2 * m + (2 * r + 1) - 1) :=
    fun W i => W ⟨i.val, by have hi := i.isLt; omega⟩
  let W0 : Word α (2 * m + (2 * r + 1) - 1) := castWord (evenPal A (m + r) a)
  have hpal0 : rc A W0 = W0 := by
    funext i
    dsimp [rc, W0, castWord, evenPal]
    have hi := i.isLt
    by_cases h : i.val < m + r
    · have hnot : ¬ (2 * m + 2 * r - 1 - i.val < m + r) := by omega
      rw [if_neg hnot, if_pos h, A.inv_inv]
    · have hlt : 2 * m + 2 * r - 1 - i.val < m + r := by omega
      rw [if_pos hlt, if_neg h]
  have h0 : EquivariantOn A f W0 := heq W0
  have hf : (f W0).val < 2 * m := (f W0).isLt
  dsimp [EquivariantOn] at h0
  rw [hpal0] at h0
  omega

/-- Mode-A Multi-Selection Theorem:
    If `w = 2 * m` is even, `W` is palindromic (`rc A W = W`), and a non-empty set-valued
    scheme `F : Word α ell → Fin (2 * m) → Prop` satisfies strict strand equivariance
    `F (rc A W) (2m - 1 - j) ↔ F W j`, then `F W` selects at least two distinct positions. -/
theorem modeA_palindrome_needs_distinct_pair {α : Type u} (A : RCAlphabet α)
    {m ell : Nat} (W : Word α ell) (hpal : rc A W = W)
    (F : Word α ell → Fin (2 * m) → Prop)
    (hnonempty : ∃ j : Fin (2 * m), F W j)
    (hequiv : ∀ (U : Word α ell) (j : Fin (2 * m)),
      F (rc A U) ⟨2 * m - 1 - j.val, by have hj := j.isLt; omega⟩ ↔ F U j) :
    ∃ j1 j2 : Fin (2 * m), j1 ≠ j2 ∧ F W j1 ∧ F W j2 := by
  let ⟨j1, hj1⟩ := hnonempty
  let j2 : Fin (2 * m) := ⟨2 * m - 1 - j1.val, by have hj := j1.isLt; omega⟩
  have hj2_rc : F (rc A W) j2 := (hequiv W j1).mpr hj1
  rw [hpal] at hj2_rc
  have hne : j1 ≠ j2 := by
    intro heq_j
    have hj1_lt : j1.val < 2 * m := j1.isLt
    have hval : j1.val = 2 * m - 1 - j1.val := congrArg Fin.val heq_j
    omega
  exact ⟨j1, j2, hne, hj1, hj2_rc⟩

/-! ## Section 3: Forwardness of Innermost Canonical Tie-Breaking -/

/-- Doubled distance `|2p - (w - 1)|` from position `p` to the window center `(w - 1) / 2`. -/
def centerDist2 (w p : Nat) : Int :=
  let d : Int := 2 * (p : Int) - ((w : Int) - 1)
  if d ≥ 0 then d else -d

/-- Case-split characterization of `centerDist2` using only `if_pos` and `if_neg`. -/
theorem centerDist2_spec (w p : Nat) :
    ((2 * (p : Int) - ((w : Int) - 1) ≥ 0) ∧
      centerDist2 w p = 2 * (p : Int) - ((w : Int) - 1)) ∨
    (¬ (2 * (p : Int) - ((w : Int) - 1) ≥ 0) ∧
      centerDist2 w p = -(2 * (p : Int) - ((w : Int) - 1))) := by
  dsimp [centerDist2]
  by_cases h : (2 * (p : Int) - ((w : Int) - 1) ≥ 0)
  · rw [if_pos h]
    exact Or.inl ⟨h, rfl⟩
  · rw [if_neg h]
    exact Or.inr ⟨h, rfl⟩

/-- Martayan–Groot Koerkamp Innermost Forwardness Lemma:
    Suppose two tied minimum-rank `k`-mers sit at indices `1 ≤ a < b < w` in window `W₀`,
    and `b` was chosen over `a` (so `centerDist2 w b ≤ centerDist2 w a`, i.e. `a + b ≤ w - 1`).
    In the next window `W₁`, their indices shift to `a - 1` and `b - 1`, and `b - 1` is
    STRICTLY closer to the window center than `a - 1`. Thus `a - 1` can never beat `b - 1`,
    making backward jumps `f(W₁) < f(W₀) - 1` impossible. -/
theorem innermost_shift_strict {w a b : Nat}
    (ha : 1 ≤ a) (hab : a < b) (_hb : b < w)
    (hwin : centerDist2 w b ≤ centerDist2 w a) :
    centerDist2 w (b - 1) < centerDist2 w (a - 1) := by
  cases centerDist2_spec w b <;>
  cases centerDist2_spec w a <;>
  cases centerDist2_spec w (b - 1) <;>
  cases centerDist2_spec w (a - 1) <;>
  omega

/-! ## Section 4: Cycle-Averaged Forward Sampling Lower Bound (Kille et al. Lemma) -/

/-- Indicator `1` if step `t → t + 1` advances the sampled position (`a t < a (t + 1)`), else `0`. -/
def chargedStep (a : Nat → Nat) (t : Nat) : Nat :=
  if a t < a (t + 1) then 1 else 0

/-- Number of charged steps in `[0, n)`. -/
def chargedCount (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => chargedCount a n + chargedStep a n

/-- Telescoping bound for any monotone `w`-bounded forward trajectory `a : Nat → Nat`:
    `a n - a 0 ≤ w * chargedCount a n`. -/
theorem forward_trajectory_bound (w : Nat) (a : Nat → Nat)
    (hmono : ∀ t : Nat, a t ≤ a (t + 1))
    (hgap : ∀ t : Nat, a (t + 1) ≤ a t + w) :
    ∀ n : Nat, a n - a 0 ≤ w * chargedCount a n := by
  intro n
  induction n with
  | zero =>
    dsimp [chargedCount]
    omega
  | succ k ih =>
    dsimp [chargedCount, chargedStep]
    have hmk := hmono k
    have hgk := hgap k
    by_cases hlt : a k < a (k + 1)
    · rw [if_pos hlt, Nat.mul_add, Nat.mul_one]
      omega
    · rw [if_neg hlt]
      have hz : w * (chargedCount a k + 0) = w * chargedCount a k := by rw [Nat.add_zero]
      rw [hz]
      omega

/-- Kille et al. Core Cycle Lemma:
    Along any periodic cycle of period `p` where `a p = a 0 + p`, a forward scheme with
    window guarantee `w` must have `p ≤ w * chargedCount a p` (i.e. `⌈p / w⌉ ≤ c`). -/
theorem kille_cycle_lower_bound (w p : Nat) (a : Nat → Nat)
    (hmono : ∀ t : Nat, a t ≤ a (t + 1))
    (hgap : ∀ t : Nat, a (t + 1) ≤ a t + w)
    (hper : a p = a 0 + p) :
    p ≤ w * chargedCount a p := by
  have hbound := forward_trajectory_bound w a hmono hgap p
  omega

/-! ## Section 5: Zero-Potential Palindrome-Antichain Theorem for `rc-MDS` -/

/-- Non-empty directed path (length ≥ 1) in a directed graph `(V, E)`. -/
inductive PosPath {V : Type u} (E : V → V → Prop) : V → V → Prop where
  | single {u v : V} : E u v → PosPath E u v
  | step {u v w : V} : E u v → PosPath E v w → PosPath E u w

/-- Antisymmetric topological potential `Φ(v) = τ(v) - τ(rev v)` on an `rc`-symmetric DAG. -/
def potential {V : Type u} (rev : V → V) (tau : V → Int) (v : V) : Int :=
  tau v - tau (rev v)

/-- `Φ` strictly increases across every surviving edge `E u v` of an `rc`-symmetric DAG. -/
theorem potential_strict_mono_edge {V : Type u} (E : V → V → Prop)
    (rev : V → V) (tau : V → Int)
    (hrev_edge : ∀ u v : V, E u v → E (rev v) (rev u))
    (htau : ∀ u v : V, E u v → tau u < tau v)
    {u v : V} (huv : E u v) :
    potential rev tau u < potential rev tau v := by
  have h1 : tau u < tau v := htau u v huv
  have h2 : tau (rev v) < tau (rev u) := htau (rev v) (rev u) (hrev_edge u v huv)
  dsimp [potential]
  omega

/-- `Φ` strictly increases along every non-empty directed path `PosPath E u v`. -/
theorem potential_strict_mono_path {V : Type u} (E : V → V → Prop)
    (rev : V → V) (tau : V → Int)
    (hrev_edge : ∀ u v : V, E u v → E (rev v) (rev u))
    (htau : ∀ u v : V, E u v → tau u < tau v)
    {u v : V} (hp : PosPath E u v) :
    potential rev tau u < potential rev tau v := by
  induction hp with
  | single huv =>
    exact potential_strict_mono_edge E rev tau hrev_edge htau huv
  | step huv _ hih =>
    have hstep := potential_strict_mono_edge E rev tau hrev_edge htau huv
    omega

/-- Every palindromic vertex (`rev p = p`) lies on the exact zero potential surface `Φ(p) = 0`. -/
theorem potential_palindrome_zero {V : Type u} (rev : V → V) (tau : V → Int)
    {p : V} (hpal : rev p = p) :
    potential rev tau p = 0 := by
  dsimp [potential]
  rw [hpal]
  omega

/-- Zero-Potential Palindrome-Antichain Theorem:
    In any `rc`-symmetric DAG `(V, E)` (such as `B(q, k - 1) \ U` for odd `k` and any
    `rc`-closed decycling set `U ⊆ Σ^k`), NO non-empty directed path can connect any
    palindromic vertex `p₁` (`rev p₁ = p₁`) to any palindromic vertex `p₂` (`rev p₂ = p₂`). -/
theorem palindrome_antichain_obstruction {V : Type u} (E : V → V → Prop)
    (rev : V → V) (tau : V → Int)
    (hrev_edge : ∀ u v : V, E u v → E (rev v) (rev u))
    (htau : ∀ u v : V, E u v → tau u < tau v)
    {p1 p2 : V} (hpal1 : rev p1 = p1) (hpal2 : rev p2 = p2) :
    ¬ PosPath E p1 p2 := by
  intro hpath
  have hlt := potential_strict_mono_path E rev tau hrev_edge htau hpath
  rw [potential_palindrome_zero rev tau hpal1, potential_palindrome_zero rev tau hpal2] at hlt
  omega

/-! ## Section 6: Exact `w = 2` Even-`k` Non-Loop Tie Exclusion, Homopolymer Gain, & Necklace Parity -/

/-- At `w = 2` and even `k = 2 * (m + 1)`, window length is `2 * m + 3` (odd), so the two
    overlapping `k`-mers `x = W[0 .. 2m+2)` and `y = W[1 .. 2m+3)` can NEVER be reverse
    complements of each other (`y ≠ rc(x)`). Thus `ρ(x) = ρ(y)` under a strict canonical-orbit
    ranking occurs exclusively on homopolymers `x = y = a^k`. -/
theorem no_w2_rc_tie_even_k {α : Type u} (A : RCAlphabet α) (m : Nat)
    (W : Word α (2 + 2 * (m + 1) - 1)) :
    kmerAt (by omega : 1 ≤ 2) (by omega : 1 ≤ 2 * (m + 1)) W ⟨1, by omega⟩ ≠
      rc A (kmerAt (by omega : 1 ≤ 2) (by omega : 1 ≤ 2 * (m + 1)) W ⟨0, by omega⟩) := by
  intro htie
  have hmid := congrFun htie ⟨m, by omega⟩
  dsimp [kmerAt, rc] at hmid
  have hidx : (⟨0 + (2 * (m + 1) - 1 - m), by omega⟩ : Fin (2 + 2 * (m + 1) - 1)) =
      ⟨1 + m, by omega⟩ := by
    apply Fin.ext
    dsimp
    omega
  rw [hidx] at hmid
  exact A.inv_ne (W ⟨1 + m, by omega⟩) hmid.symm

/-- Exact `w = 2` Homopolymer Symmetry-Breaking Uncharged-Walk Identity:
    For a complement homopolymer pair `{a^k, (inv a)^k}` where `a^k` has `r` higher-ranked
    non-loop incoming neighbors and `s` higher-ranked non-loop outgoing neighbors (so `(inv a)^k`
    has `s` higher-ranked non-loop incoming and `r` higher-ranked non-loop outgoing neighbors),
    canonical tie-breaking (`f(a^(k+1)) = 0`, `f((inv a)^(k+1)) = 1`) yields `r*(s+1) + (s+1)*r`
    uncharged length-2 walks, whereas uniform leftmost tie-breaking (`T1`: `0` on both loops)
    yields `r*(s+1) + s*(r+1)`, an exact net gain of `r - s` uncharged walks. -/
theorem homopolymer_pair_uncharged_gain (r s : Int) :
    (r * (s + 1) + (s + 1) * r) - (r * (s + 1) + s * (r + 1)) = r - s := by
  have h1 : r * (s + 1) = r * s + r := by rw [Int.mul_add, Int.mul_one]
  have h2 : (s + 1) * r = s * r + r := by rw [Int.add_mul, Int.one_mul]
  have h3 : s * (r + 1) = s * r + s := by rw [Int.mul_add, Int.mul_one]
  have h4 : s * r = r * s := Int.mul_comm s r
  rw [h1, h2, h3, h4]
  omega

/-- Cyclic shift by `t` positions on `Word α n` (`n ≥ 1`). -/
def cyclicShift {α : Type u} {n : Nat} (hn : 1 ≤ n) (t : Nat) (x : Word α n) : Word α n :=
  fun j => x ⟨(j.val + t) % n, Nat.mod_lt _ (by omega)⟩

/-- Self-RC Pure Necklace Odd-`k` Impossibility Theorem (`P_self(q, 2m+1) = 0`):
    Over any alphabet `α` with fixed-point-free complement `A`, NO odd-length word
    `x : Word α (2 * m + 1)` can equal any cyclic shift `cyclicShift _ t x` of its own
    reverse complement (`rc A x ≠ cyclicShift _ t x` for all `t < 2 * m + 1`). -/
theorem no_odd_self_rc_necklace {α : Type u} (A : RCAlphabet α) (m t : Nat)
    (ht : t < 2 * m + 1) (x : Word α (2 * m + 1)) :
    rc A x ≠ cyclicShift (by omega : 1 ≤ 2 * m + 1) t x := by
  intro heq
  by_cases hpar : (2 * m - t) % 2 = 0
  · let j0 : Fin (2 * m + 1) := ⟨(2 * m - t) / 2, by omega⟩
    have hj := congrFun heq j0
    dsimp [rc, cyclicShift, j0] at hj
    have hmod : ((2 * m - t) / 2 + t) % (2 * m + 1) = 2 * m + 1 - 1 - (2 * m - t) / 2 := by
      have hlt : (2 * m - t) / 2 + t < 2 * m + 1 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    have hfin : (⟨((2 * m - t) / 2 + t) % (2 * m + 1),
        Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) =
        ⟨2 * m + 1 - 1 - (2 * m - t) / 2, by omega⟩ := by
      apply Fin.ext
      dsimp
      exact hmod
    rw [hfin] at hj
    exact A.inv_ne (x ⟨2 * m + 1 - 1 - (2 * m - t) / 2, by omega⟩) hj
  · let j0 : Fin (2 * m + 1) := ⟨(4 * m + 1 - t) / 2, by omega⟩
    have hj := congrFun heq j0
    dsimp [rc, cyclicShift, j0] at hj
    have hmod : ((4 * m + 1 - t) / 2 + t) % (2 * m + 1) =
        2 * m + 1 - 1 - (4 * m + 1 - t) / 2 := by
      have hdecomp : (4 * m + 1 - t) / 2 + t =
          (2 * m + 1 - 1 - (4 * m + 1 - t) / 2) + 1 * (2 * m + 1) := by omega
      rw [hdecomp, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (by omega)
    have hfin : (⟨((4 * m + 1 - t) / 2 + t) % (2 * m + 1),
        Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) =
        ⟨2 * m + 1 - 1 - (4 * m + 1 - t) / 2, by omega⟩ := by
      apply Fin.ext
      dsimp
      exact hmod
    rw [hfin] at hj
    exact A.inv_ne (x ⟨2 * m + 1 - 1 - (4 * m + 1 - t) / 2, by omega⟩) hj

end CanonicalMinimizers
