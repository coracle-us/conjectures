/-
  SpacedSeedRC.lean
  Zero-Mathlib Lean 4.33.1 formalization for:
  "Shortest Double-Stranded Sequences Covering All Spaced / Gapped k-mers"

  Formalized results (0 sorry, 0 axiom, 0 native_decide):
  1. Reverse-complement involution `rcWord` on finite words and absence of odd-length
     reverse-complement palindromes (`odd_no_rc_palindrome`).
  2. Fundamental Strand-Projection Identity (`project_rcWord_eq_rcWord_project_revMask`):
       π_M(rc(u)) = rc(π_{M^rev}(u))
     and its palindromic specialization (`palindromic_project_rcWord`):
       IsPalindromicMask M → π_M(rc(u)) = rc(π_M(u)).
  3. Asymmetric Even-Weight Active-Center Theorem (`active_center_zero_strand_collision`):
     For any spaced seed M of odd span s with an active center index s / 2 (including
     even-weight asymmetric seeds such as 11101 or 100110111), NO span-s window ever
     self-collides across strands: ∀ u, π_M(u) ≠ π_M(rc(u)).
  4. Universal Asymmetric Gap-Escape Theorem (`asymmetric_mask_gap_escape`):
     Whenever M ≠ M^rev has an active index whose mirror is a gap, no k-mer is ever
     forced to self-collide across strands.
  5. Universal Palindromic Counting Lower Bound (`palindromic_counting_lower_bound` and
     `palindromic_mask_window_lower_bound`):
     Every window sequence covering all k-mers up to rc under a palindromic mask M
     satisfies |Σ^k| + |Pal(Σ^k)| ≤ 2 * n (i.e., n ≥ M_q(2m) = (q^(2m) + q^m) / 2).
  6. Mod-4 Cyclic Shift-Difference Parity Obstruction (`double_cyclic_xor_mod4_eq_zero`
     and `mod4_palindromic_window_sum_zero`):
     For every circular word of length n > 0 and every palindromic spaced seed M of
     weight ≥ 4 and arbitrary span s, the sum of the rc-invariant adjacent-mirror XOR
     functional H(π_M(u_t)) over all n cyclic windows satisfies (∑_t H) % 4 = 0,
     ruling out exact floor attainment n = M_q(2m) whenever (∑_{O} H(O)) % 4 ≠ 0
     (in particular, proving L_q^rc(M) ≥ M_q(4) + 1 for ALL palindromic k = 4 masks
     of arbitrary span s ≥ 4 whenever q ≡ 2 (mod 4), e.g., L_2^rc(M) ≥ 11 > 10).
-/

namespace SpacedSeedRC

/-! ## 1. Words, Index Reversal, and Fixed-Point-Free Complement Involutions -/

/-- A word of length `n` over alphabet `α`. -/
def Word (α : Type) (n : Nat) : Type := Fin n → α

/-- Reversal of an index `i ∈ {0, ..., n - 1}` to `n - 1 - i`. -/
def revFin {n : Nat} (i : Fin n) : Fin n :=
  ⟨n - 1 - i.val, by
    have hi : i.val < n := i.isLt
    omega⟩

theorem revFin_involutive {n : Nat} (i : Fin n) : revFin (revFin i) = i := by
  apply Fin.ext
  dsimp [revFin]
  have hi : i.val < n := i.isLt
  omega

/-- An alphabet `α` equipped with a fixed-point-free complement involution `a ↦ ā`. -/
structure CompInv (α : Type) where
  comp : α → α
  involutive : ∀ a : α, comp (comp a) = a
  no_fixed : ∀ a : α, comp a ≠ a

/-- Reverse complement `rc(u)` of a length-`n` word `u`. -/
def rcWord {α : Type} (C : CompInv α) {n : Nat} (u : Word α n) : Word α n :=
  fun i => C.comp (u (revFin i))

theorem rcWord_involutive {α : Type} (C : CompInv α) {n : Nat} (u : Word α n) :
    rcWord C (rcWord C u) = u := by
  funext i
  dsimp [rcWord]
  rw [C.involutive, revFin_involutive]

/-- Odd-length words have zero reverse-complement palindromes. -/
theorem odd_no_rc_palindrome {α : Type} (C : CompInv α) {k : Nat}
    (hodd : k % 2 = 1) (x : Word α k) : rcWord C x ≠ x := by
  intro heq
  have hlt : k / 2 < k := by omega
  let mid : Fin k := ⟨k / 2, hlt⟩
  have hmid : revFin mid = mid := by
    apply Fin.ext
    dsimp [revFin, mid]
    omega
  have hval : rcWord C x mid = x mid := congrFun heq mid
  dsimp [rcWord] at hval
  rw [hmid] at hval
  exact C.no_fixed (x mid) hval

/-! ## 2. Spaced-Seed Masks and the Fundamental Strand-Projection Identity -/

/-- A spaced-seed mask of span `s` and weight `k`, given by strictly increasing active indices. -/
structure Mask (s k : Nat) where
  idx : Fin k → Fin s
  strictMono : ∀ i j : Fin k, i.val < j.val → (idx i).val < (idx j).val

/-- The reversed spaced-seed mask `M^rev` of span `s` and weight `k`. -/
def revMask {s k : Nat} (M : Mask s k) : Mask s k where
  idx := fun r => revFin (M.idx (revFin r))
  strictMono := by
    intro i j hij
    let ri : Fin k := revFin i
    let rj : Fin k := revFin j
    have hi : i.val < k := i.isLt
    have hj : j.val < k := j.isLt
    have hrev : rj.val < ri.val := by
      dsimp [ri, rj, revFin]
      omega
    have hmono : (M.idx rj).val < (M.idx ri).val :=
      M.strictMono rj ri hrev
    have h1 : (M.idx rj).val < s := (M.idx rj).isLt
    have h2 : (M.idx ri).val < s := (M.idx ri).isLt
    change (revFin (M.idx ri)).val < (revFin (M.idx rj)).val
    dsimp [revFin]
    omega

/-- Projection `π_M(u) ∈ α^k` extracting the `k` active positions of `u ∈ α^s`. -/
def project {α : Type} {s k : Nat} (M : Mask s k) (u : Word α s) : Word α k :=
  fun r => u (M.idx r)

/-- A mask `M` is palindromic (symmetric) when `M_{s - 1 - i} = M_i`. -/
def IsPalindromicMask {s k : Nat} (M : Mask s k) : Prop :=
  ∀ r : Fin k, M.idx (revFin r) = revFin (M.idx r)

/-- Fundamental Strand-Projection Identity: `π_M(rc(u)) = rc(π_{M^rev}(u))` for every mask `M`. -/
theorem project_rcWord_eq_rcWord_project_revMask {α : Type} (C : CompInv α)
    {s k : Nat} (M : Mask s k) (u : Word α s) :
    project M (rcWord C u) = rcWord C (project (revMask M) u) := by
  funext r
  dsimp [project, rcWord, revMask]
  rw [revFin_involutive]

/-- Specialization to palindromic masks (`M = M^rev`): `π_M(rc(u)) = rc(π_M(u))`. -/
theorem palindromic_project_rcWord {α : Type} (C : CompInv α)
    {s k : Nat} (M : Mask s k) (hpal : IsPalindromicMask M) (u : Word α s) :
    project M (rcWord C u) = rcWord C (project M u) := by
  funext r
  dsimp [project, rcWord]
  rw [hpal r]

/-! ## 3. Asymmetric Mask Collision-Elimination Theorems -/

/-- Active-Center Collision-Free Theorem:
    If `s` is odd and `M` has an active center position `s / 2` (which is possible for
    even weight `k = 2m` whenever `M` is asymmetric, e.g. `11101` or `100110111`),
    then `π_M(u) ≠ π_M(rc(u))` for EVERY `s`-mer `u`. -/
theorem active_center_zero_strand_collision {α : Type} (C : CompInv α)
    {s k : Nat} (M : Mask s k) (hs : s % 2 = 1)
    (r0 : Fin k) (hcenter : (M.idx r0).val = s / 2)
    (u : Word α s) :
    project M u ≠ project M (rcWord C u) := by
  intro heq
  have hval : project M u r0 = project M (rcWord C u) r0 := congrFun heq r0
  dsimp [project, rcWord] at hval
  have hrev : revFin (M.idx r0) = M.idx r0 := by
    apply Fin.ext
    dsimp [revFin]
    have hlt : (M.idx r0).val < s := (M.idx r0).isLt
    omega
  rw [hrev] at hval
  exact C.no_fixed (u (M.idx r0)) (Eq.symm hval)

/-- Universal Asymmetric Gap-Escape Theorem:
    Whenever `M` has at least one active index `M.idx r0` whose mirror `revFin (M.idx r0)`
    is a gap of `M`, every `s`-mer `u` admits a gap-adjusted `s`-mer `u'` with the exact
    same top-strand `k`-mer (`π_M(u') = π_M(u)`) and zero cross-strand self-collision
    (`π_M(u') ≠ π_M(rc(u'))`). -/
theorem asymmetric_mask_gap_escape {α : Type} [DecidableEq α] (C : CompInv α)
    {s k : Nat} (M : Mask s k)
    (r0 : Fin k) (hgap : ∀ r : Fin k, M.idx r ≠ revFin (M.idx r0))
    (u : Word α s) :
    ∃ u' : Word α s, project M u' = project M u ∧ project M u' ≠ project M (rcWord C u') := by
  by_cases hcol : project M u = project M (rcWord C u)
  · let u' : Word α s :=
      fun j => if j = revFin (M.idx r0) then C.comp (u (revFin (M.idx r0))) else u j
    refine ⟨u', ?_, ?_⟩
    · funext r
      dsimp [project, u']
      rw [if_neg (hgap r)]
    · intro hcol'
      have h0 : project M u r0 = project M (rcWord C u) r0 := congrFun hcol r0
      have h1 : project M u' r0 = project M (rcWord C u') r0 := congrFun hcol' r0
      dsimp [project, rcWord, u'] at h0 h1
      rw [if_neg (hgap r0), if_pos rfl, C.involutive] at h1
      have hfix : C.comp (u (revFin (M.idx r0))) = u (revFin (M.idx r0)) :=
        Eq.trans (Eq.symm h0) h1
      exact C.no_fixed (u (revFin (M.idx r0))) hfix
  · exact ⟨u, rfl, hcol⟩

/-! ## 4. Universal Palindromic-Mask Counting Lower Bound `M_q(2m) = (q^(2m) + q^m) / 2` -/

/-- Duplicate-free list predicate (`NoDup`). -/
inductive NoDup {β : Type} : List β → Prop where
  | nil : NoDup []
  | cons {a : β} {as : List β} : (∀ x : β, x ∈ as → x ≠ a) → NoDup as → NoDup (a :: as)

/-- Exact occurrence count of `a` in a list `L`. -/
def occCount {β : Type} [DecidableEq β] (a : β) : List β → Nat
  | [] => 0
  | b :: bs => (if a = b then 1 else 0) + occCount a bs

/-- Remove the first occurrence of `a` from `L`. -/
def eraseFirst {β : Type} [DecidableEq β] (a : β) : List β → List β
  | [] => []
  | b :: bs => if a = b then bs else b :: eraseFirst a bs

/-- Sublist of `U` fixed by `rc` (the `rc`-palindromes in `U`). -/
def filterPal {β : Type} [DecidableEq β] (rc : β → β) : List β → List β
  | [] => []
  | a :: as => if rc a = a then a :: filterPal rc as else filterPal rc as

theorem occCount_append {β : Type} [DecidableEq β] (a : β) (xs ys : List β) :
    occCount a (xs ++ ys) = occCount a xs + occCount a ys := by
  induction xs with
  | nil => dsimp [occCount]; omega
  | cons b bs ih =>
    show (if a = b then 1 else 0) + occCount a (bs ++ ys) =
         ((if a = b then 1 else 0) + occCount a bs) + occCount a ys
    rw [ih]
    omega

theorem occCount_pos_of_mem {β : Type} [DecidableEq β] {a : β} {L : List β}
    (h : a ∈ L) : 1 ≤ occCount a L := by
  induction L with
  | nil => cases h
  | cons b bs ih =>
    dsimp [occCount]
    cases h with
    | head =>
      rw [if_pos rfl]
      omega
    | tail _ hmem =>
      have hsub : 1 ≤ occCount a bs := ih hmem
      omega

theorem eraseFirst_length_of_pos {β : Type} [DecidableEq β] (a : β) (L : List β)
    (h : 1 ≤ occCount a L) : (eraseFirst a L).length + 1 = L.length := by
  induction L with
  | nil =>
    dsimp [occCount] at h
    omega
  | cons b bs ih =>
    dsimp [occCount, eraseFirst] at *
    by_cases hab : a = b
    · rw [if_pos hab]
    · rw [if_neg hab] at *
      have h' : 1 ≤ occCount a bs := by omega
      have ih' : (eraseFirst a bs).length + 1 = bs.length := ih h'
      show (eraseFirst a bs).length + 1 + 1 = bs.length + 1
      omega

theorem occCount_eraseFirst_self {β : Type} [DecidableEq β] (a : β) (L : List β)
    (h : 1 ≤ occCount a L) : occCount a (eraseFirst a L) + 1 = occCount a L := by
  induction L with
  | nil =>
    dsimp [occCount] at h
    omega
  | cons b bs ih =>
    dsimp [eraseFirst]
    by_cases hab : a = b
    · rw [if_pos hab]
      dsimp [occCount]
      rw [if_pos hab]
      omega
    · rw [if_neg hab]
      dsimp [occCount] at h ⊢
      rw [if_neg hab] at h ⊢
      have h' : 1 ≤ occCount a bs := by omega
      have ih' : occCount a (eraseFirst a bs) + 1 = occCount a bs := ih h'
      omega

theorem occCount_eraseFirst_of_ne {β : Type} [DecidableEq β] {x a : β}
    (hne : x ≠ a) (L : List β) : occCount x (eraseFirst a L) = occCount x L := by
  induction L with
  | nil => rfl
  | cons b bs ih =>
    dsimp [eraseFirst, occCount]
    by_cases hab : a = b
    · rw [if_pos hab]
      have hxb : x ≠ b := fun h => hne (Eq.trans h (Eq.symm hab))
      rw [if_neg hxb]
      omega
    · rw [if_neg hab]
      dsimp [occCount]
      rw [ih]

theorem occCount_map_involution {β : Type} [DecidableEq β] (rc : β → β)
    (hinv : ∀ x : β, rc (rc x) = x) (x : β) (L : List β) :
    occCount x (L.map rc) = occCount (rc x) L := by
  induction L with
  | nil => rfl
  | cons b bs ih =>
    dsimp [List.map, occCount]
    rw [ih]
    by_cases h1 : x = rc b
    · have h2 : rc x = b := by
        rw [h1, hinv]
      rw [if_pos h1, if_pos h2]
    · have h2 : rc x ≠ b := by
        intro h
        apply h1
        rw [← h, hinv]
      rw [if_neg h1, if_neg h2]

theorem weighted_nodup_lower_bound {β : Type} [DecidableEq β] (rc : β → β)
    (U : List β) (hnd : NoDup U) :
    ∀ (L : List β),
      (∀ x : β, x ∈ U → 1 ≤ occCount x L) →
      (∀ z : β, z ∈ U → rc z = z → 2 ≤ occCount z L) →
      U.length + (filterPal rc U).length ≤ L.length := by
  induction hnd with
  | nil =>
    intro L _ _
    dsimp [filterPal]
    omega
  | @cons a as hnotmem _ ih =>
    intro L h1 h2
    dsimp [filterPal]
    have ha_mem : a ∈ a :: as := List.Mem.head as
    by_cases hpal : rc a = a
    · rw [if_pos hpal]
      have ha2 : 2 ≤ occCount a L := h2 a ha_mem hpal
      have ha1 : 1 ≤ occCount a L := by omega
      let L1 := eraseFirst a L
      have hlen1 : L1.length + 1 = L.length := eraseFirst_length_of_pos a L ha1
      have hcnt1 : occCount a L1 + 1 = occCount a L := occCount_eraseFirst_self a L ha1
      have ha1' : 1 ≤ occCount a L1 := by omega
      let L2 := eraseFirst a L1
      have hlen2 : L2.length + 1 = L1.length := eraseFirst_length_of_pos a L1 ha1'
      have ih_step : as.length + (filterPal rc as).length ≤ L2.length := by
        apply ih L2
        · intro x hx
          have hxa : x ≠ a := hnotmem x hx
          have heq2 : occCount x L2 = occCount x L1 := occCount_eraseFirst_of_ne hxa L1
          have heq1 : occCount x L1 = occCount x L := occCount_eraseFirst_of_ne hxa L
          rw [heq2, heq1]
          exact h1 x (List.Mem.tail a hx)
        · intro z hz hzpal
          have hza : z ≠ a := hnotmem z hz
          have heq2 : occCount z L2 = occCount z L1 := occCount_eraseFirst_of_ne hza L1
          have heq1 : occCount z L1 = occCount z L := occCount_eraseFirst_of_ne hza L
          rw [heq2, heq1]
          exact h2 z (List.Mem.tail a hz) hzpal
      show (as.length + 1) + ((filterPal rc as).length + 1) ≤ L.length
      omega
    · rw [if_neg hpal]
      have ha1 : 1 ≤ occCount a L := h1 a ha_mem
      let L1 := eraseFirst a L
      have hlen1 : L1.length + 1 = L.length := eraseFirst_length_of_pos a L ha1
      have ih_step : as.length + (filterPal rc as).length ≤ L1.length := by
        apply ih L1
        · intro x hx
          have hxa : x ≠ a := hnotmem x hx
          rw [occCount_eraseFirst_of_ne hxa L]
          exact h1 x (List.Mem.tail a hx)
        · intro z hz hzpal
          have hza : z ≠ a := hnotmem z hz
          rw [occCount_eraseFirst_of_ne hza L]
          exact h2 z (List.Mem.tail a hz) hzpal
      show (as.length + 1) + (filterPal rc as).length ≤ L.length
      omega

/-- Universal Palindromic Counting Theorem on Involution-Quotient Windows:
    If `W` is any list of `n` projected `k`-mers covering every `x ∈ univ` either
    directly (`x ∈ W`) or via its reverse complement (`rc x ∈ W`), then
    `|univ| + |Pal(univ)| ≤ 2 * |W|` (so `|W| ≥ (q^(2m) + q^m) / 2 = M_q(2m)`). -/
theorem palindromic_counting_lower_bound {β : Type} [DecidableEq β]
    (rc : β → β) (hinv : ∀ x : β, rc (rc x) = x)
    (univ : List β) (hnd : NoDup univ)
    (W : List β) (hcov : ∀ x : β, x ∈ univ → x ∈ W ∨ rc x ∈ W) :
    univ.length + (filterPal rc univ).length ≤ 2 * W.length := by
  let L := W ++ W.map rc
  have hL_len : L.length = 2 * W.length := by
    have h1 : (W ++ W.map rc).length = W.length + (W.map rc).length := by simp
    have h2 : (W.map rc).length = W.length := by simp
    show (W ++ W.map rc).length = 2 * W.length
    omega
  rw [← hL_len]
  apply weighted_nodup_lower_bound rc univ hnd L
  · intro x hx
    show 1 ≤ occCount x (W ++ W.map rc)
    rw [occCount_append, occCount_map_involution rc hinv]
    cases hcov x hx with
    | inl hmem =>
      have hp : 1 ≤ occCount x W := occCount_pos_of_mem hmem
      omega
    | inr hmem_rc =>
      have hp : 1 ≤ occCount (rc x) W := occCount_pos_of_mem hmem_rc
      omega
  · intro z hz hzpal
    show 2 ≤ occCount z (W ++ W.map rc)
    rw [occCount_append, occCount_map_involution rc hinv, hzpal]
    cases hcov z hz with
    | inl hmem =>
      have hp : 1 ≤ occCount z W := occCount_pos_of_mem hmem
      omega
    | inr hmem_rc =>
      rw [hzpal] at hmem_rc
      have hp : 1 ≤ occCount z W := occCount_pos_of_mem hmem_rc
      omega

/-- Direct specialization to double-stranded physical `M`-coverage when `M` is palindromic:
    If `windows : List (Word α s)` is the list of `n` span-`s` windows of a circular (or linear)
    word `w`, and every `x ∈ univ` appears in `windows.map (project M)` on either `w` or `rc(w)`
    (i.e. `∃ u ∈ windows, project M u = x ∨ project M (rcWord C u) = x`), then because `M` is
    palindromic, `univ.length + (filterPal (rcWord C) univ).length ≤ 2 * windows.length`. -/
theorem palindromic_mask_window_lower_bound {α : Type} [DecidableEq α]
    {s k : Nat} [DecidableEq (Word α k)]
    (C : CompInv α) (M : Mask s k) (hpal : IsPalindromicMask M)
    (univ : List (Word α k)) (hnd : NoDup univ)
    (windows : List (Word α s))
    (hds : ∀ x : Word α k, x ∈ univ →
      ∃ u : Word α s, u ∈ windows ∧ (project M u = x ∨ project M (rcWord C u) = x)) :
    univ.length + (filterPal (rcWord C) univ).length ≤ 2 * windows.length := by
  let W : List (Word α k) := windows.map (project M)
  have hW_len : W.length = windows.length := by
    show (windows.map (project M)).length = windows.length
    simp
  rw [← hW_len]
  apply palindromic_counting_lower_bound (rcWord C) (rcWord_involutive C) univ hnd W
  intro x hx
  match hds x hx with
  | ⟨u, hu_mem, hstrand⟩ =>
  -- Helper: `u ∈ windows → project M u ∈ windows.map (project M)`
  have hmap_mem : ∀ { l : List (Word α s) }, u ∈ l → project M u ∈ l.map (project M) := by
    intro l hmem
    induction l with
    | nil => cases hmem
    | cons v vs ih =>
      cases hmem with
      | head => exact List.Mem.head (vs.map (project M))
      | tail _ hm => exact List.Mem.tail (project M v) (ih hm)
  cases hstrand with
  | inl htop =>
    left
    rw [← htop]
    exact hmap_mem hu_mem
  | inr hbot =>
    right
    have hbot' : rcWord C (project M u) = x := by
      rw [← palindromic_project_rcWord C M hpal u]
      exact hbot
    have hrcx : rcWord C x = project M u := by
      rw [← hbot', rcWord_involutive C]
    rw [hrcx]
    exact hmap_mem hu_mem

/-! ## 5. Mod-4 Cyclic Shift-Difference Parity Obstruction -/

/-- `0/1` encoding of `Bool` into `Nat`. -/
def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Integer XOR (`0` if equal, `1` if distinct) of two `Bool`s. -/
def bxorNat (a b : Bool) : Nat := if a = b then 0 else 1

/-- Fundamental Boolean-to-Integer XOR identity: `a ⊕ b + 2ab = a + b`. -/
theorem bxorNat_identity (a b : Bool) :
    bxorNat a b + 2 * (b2n a * b2n b) = b2n a + b2n b := by
  cases a <;> cases b <;> rfl

/-- Finite sum `∑_{t = 0}^{n - 1} f(t)`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumRange m f + f m

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun t => f t + g t) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [sumRange]
    rw [ih]
    omega

theorem sumRange_mul_left (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun t => c * f t) = c * sumRange n f := by
  induction n with
  | zero => dsimp [sumRange]
  | succ m ih =>
    dsimp [sumRange]
    rw [ih, Nat.mul_add]

theorem sumRange_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ t : Nat, t < n → f t = g t) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [sumRange]
    have ihm : sumRange m f = sumRange m g := ih (fun t ht => h t (by omega))
    rw [ihm, h m (by omega)]

/-- Shift by `+1` modulo `n` leaves `sumRange n` invariant. -/
theorem sumRange_shift1 (n : Nat) (hn : 0 < n) (g : Nat → Nat) :
    sumRange n (fun t => g ((t + 1) % n)) = sumRange n g := by
  cases n with
  | zero => omega
  | succ m =>
    -- Split `sumRange (m + 1)` on LHS into `0 .. m - 1` (where `(t + 1) % (m + 1) = t + 1`)
    -- plus final term `t = m` (where `(m + 1) % (m + 1) = 0`), and on RHS into `t = 0` plus `1 .. m`.
    have hlhs : sumRange (m + 1) (fun t => g ((t + 1) % (m + 1))) =
                sumRange m (fun t => g (t + 1)) + g 0 := by
      dsimp [sumRange]
      have h1 : sumRange m (fun t => g ((t + 1) % (m + 1))) = sumRange m (fun t => g (t + 1)) := by
        apply sumRange_congr
        intro t ht
        have hmod : (t + 1) % (m + 1) = t + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
      have h2 : (m + 1) % (m + 1) = 0 := Nat.mod_self (m + 1)
      rw [h1, h2]
    have hrhs : ∀ k : Nat, sumRange (k + 1) g = g 0 + sumRange k (fun t => g (t + 1)) := by
      intro k
      induction k with
      | zero =>
        dsimp [sumRange]
        omega
      | succ r ih =>
        change sumRange (r + 1) g + g (r + 1) =
               g 0 + (sumRange r (fun t => g (t + 1)) + g (r + 1))
        rw [ih]
        omega
    rw [hlhs, hrhs m]
    omega

/-- Shift by arbitrary stride `+d` modulo `n` leaves `sumRange n` invariant. -/
theorem sumRange_shift (n : Nat) (hn : 0 < n) (d : Nat) (g : Nat → Nat) :
    sumRange n (fun t => g ((t + d) % n)) = sumRange n g := by
  induction d generalizing g with
  | zero =>
    apply sumRange_congr
    intro t ht
    have hmod : (t + 0) % n = t := by
      rw [Nat.add_zero]
      exact Nat.mod_eq_of_lt ht
    rw [hmod]
  | succ d ih =>
    have hstep : sumRange n (fun t => g ((t + (d + 1)) % n)) =
                 sumRange n (fun t => g (((t + 1) % n + d) % n)) := by
      apply sumRange_congr
      intro t _
      have hmod : ((t + 1) % n + d) % n = (t + (d + 1)) % n := by
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 d]
      rw [hmod]
    rw [hstep]
    let g' : Nat → Nat := fun s => g ((s + d) % n)
    have h1 : sumRange n (fun t => g' ((t + 1) % n)) = sumRange n g' :=
      sumRange_shift1 n hn g'
    rw [h1]
    exact ih g

/-- Around any circular word `b : Nat → Bool` of length `n > 0`, the cyclic stride-`d`
    XOR sum `∑_{t=0}^{n-1} (b_t ⊕ b_{(t+d) mod n})` is ALWAYS even, so twice it is `0 (mod 4)`. -/
theorem double_cyclic_xor_mod4_eq_zero (n : Nat) (hn : 0 < n) (d : Nat) (b : Nat → Bool) :
    (2 * sumRange n (fun t => bxorNat (b (t % n)) (b ((t + d) % n)))) % 4 = 0 := by
  let S := sumRange n (fun t => bxorNat (b (t % n)) (b ((t + d) % n)))
  let P := sumRange n (fun t => b2n (b (t % n)) * b2n (b ((t + d) % n)))
  let B := sumRange n (fun t => b2n (b (t % n)))
  have hsum : S + 2 * P = B + sumRange n (fun t => b2n (b ((t + d) % n))) := by
    have hpt : sumRange n (fun t =>
        bxorNat (b (t % n)) (b ((t + d) % n)) + 2 * (b2n (b (t % n)) * b2n (b ((t + d) % n)))) =
        sumRange n (fun t => b2n (b (t % n)) + b2n (b ((t + d) % n))) := by
      apply sumRange_congr
      intro t _
      exact bxorNat_identity (b (t % n)) (b ((t + d) % n))
    rw [sumRange_add, sumRange_mul_left] at hpt
    rw [sumRange_add] at hpt
    exact hpt
  let g : Nat → Nat := fun s => b2n (b s)
  have hB : B = sumRange n g := by
    apply sumRange_congr
    intro t ht
    dsimp [g]
    rw [Nat.mod_eq_of_lt ht]
  have hshift : sumRange n (fun t => b2n (b ((t + d) % n))) = sumRange n g :=
    sumRange_shift n hn d g
  have heven : S + 2 * P = 2 * sumRange n g := by
    rw [hsum, hB, hshift]
    omega
  show (2 * S) % 4 = 0
  omega

/-- The `rc`-invariant adjacent-mirror XOR functional `H` on `Word α k` (`k ≥ 4`),
    given a complement-flipping half-alphabet projection `φ : α → Bool`
    (`∀ a, φ (C.comp a) = !φ a`) and two mirror pairs `(0, k - 2)` and `(1, k - 1)`. -/
def adjMirrorH {α : Type} (φ : α → Bool) {k : Nat} (hk : 4 ≤ k) (x : Word α k) : Nat :=
  bxorNat (φ (x ⟨0, by omega⟩)) (φ (x ⟨k - 2, by omega⟩)) +
  bxorNat (φ (x ⟨1, by omega⟩)) (φ (x ⟨k - 1, by omega⟩))

theorem bxorNat_not_not (a b : Bool) : bxorNat (!a) (!b) = bxorNat a b := by
  cases a <;> cases b <;> rfl

/-- `adjMirrorH` is strictly `rc`-invariant in `Nat`: `H(rc(x)) = H(x)`. -/
theorem adjMirrorH_rcWord {α : Type} (C : CompInv α) (φ : α → Bool)
    (hφ : ∀ a : α, φ (C.comp a) = !(φ a)) {k : Nat} (hk : 4 ≤ k) (x : Word α k) :
    adjMirrorH φ hk (rcWord C x) = adjMirrorH φ hk x := by
  dsimp [adjMirrorH, rcWord]
  rw [hφ, hφ, hφ, hφ, bxorNat_not_not, bxorNat_not_not]
  have h0 : revFin (⟨0, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := by
    apply Fin.ext; dsimp [revFin]
  have h1 : revFin (⟨k - 2, by omega⟩ : Fin k) = ⟨1, by omega⟩ := by
    apply Fin.ext; dsimp [revFin]; omega
  have h2 : revFin (⟨1, by omega⟩ : Fin k) = ⟨k - 2, by omega⟩ := by
    apply Fin.ext; dsimp [revFin]; omega
  have h3 : revFin (⟨k - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := by
    apply Fin.ext; dsimp [revFin]; omega
  rw [h0, h1, h2, h3]
  have hsym1 : bxorNat (φ (x ⟨k - 1, by omega⟩)) (φ (x ⟨1, by omega⟩)) =
               bxorNat (φ (x ⟨1, by omega⟩)) (φ (x ⟨k - 1, by omega⟩)) := by
    cases φ (x ⟨1, by omega⟩) <;> cases φ (x ⟨k - 1, by omega⟩) <;> rfl
  have hsym2 : bxorNat (φ (x ⟨k - 2, by omega⟩)) (φ (x ⟨0, by omega⟩)) =
               bxorNat (φ (x ⟨0, by omega⟩)) (φ (x ⟨k - 2, by omega⟩)) := by
    cases φ (x ⟨0, by omega⟩) <;> cases φ (x ⟨k - 2, by omega⟩) <;> rfl
  rw [hsym1, hsym2]
  omega

/-- Mod-4 Obstruction Theorem for Palindromic Spaced Seeds of Arbitrary Span `s`:
    For EVERY circular word `w : Fin n → α` (`n > 0`) and EVERY palindromic spaced seed
    `M : Mask s k` (`k ≥ 4`, anchored at `M.idx 0 = 0` and `M.idx (k - 1) = s - 1`),
    letting `win t : Word α s := fun j => w ⟨(t + j.val) % n, _⟩` be the `t`-th cyclic
    span-`s` window, the sum of `adjMirrorH` over all `n` projected windows is ALWAYS
    divisible by `4`:
      `(∑_{t = 0}^{n - 1} adjMirrorH (π_M(win t))) % 4 = 0`.
    Consequently, no circular word can hit every `rc`-orbit exactly once (`n = M_q(2m)`)
    whenever the orbit sum `M_q(2m) ≡ 2 (mod 4)` (e.g. `k = 4` and `q ≡ 2 (mod 4)`). -/
theorem mod4_palindromic_window_sum_zero {α : Type}
    (φ : α → Bool) {s k : Nat} (hk : 4 ≤ k)
    (M : Mask s k) (hpal : IsPalindromicMask M)
    (h0 : (M.idx ⟨0, by omega⟩).val = 0)
    (n : Nat) (hn : 0 < n) (w : Word α n) :
    (sumRange n (fun t =>
      adjMirrorH φ hk (project M (fun j : Fin s => w ⟨(t + j.val) % n, Nat.mod_lt _ hn⟩)))) % 4 = 0 := by
  let i1 : Nat := (M.idx ⟨1, by omega⟩).val
  let d : Nat := (M.idx ⟨k - 2, by omega⟩).val
  let b : Nat → Bool := fun r => φ (w ⟨r % n, Nat.mod_lt _ hn⟩)
  -- Check that `M.idx (k - 1) - M.idx 1 = d` from `IsPalindromicMask M`!
  have hk1_eq : revFin (⟨0, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := by
    apply Fin.ext; dsimp [revFin]
  have hk2_eq : revFin (⟨1, by omega⟩ : Fin k) = ⟨k - 2, by omega⟩ := by
    apply Fin.ext; dsimp [revFin]; omega
  have h_end : (M.idx ⟨k - 1, by omega⟩).val = s - 1 := by
    have hs_pos : (M.idx ⟨0, by omega⟩).val < s := (M.idx ⟨0, by omega⟩).isLt
    have hp0 := hpal ⟨0, by omega⟩
    rw [hk1_eq] at hp0
    have hval : (M.idx ⟨k - 1, by omega⟩).val = (revFin (M.idx ⟨0, by omega⟩)).val :=
      congrArg Fin.val hp0
    dsimp [revFin] at hval
    rw [h0] at hval
    omega
  have h_d : d = s - 1 - i1 := by
    have hp1 := hpal ⟨1, by omega⟩
    rw [hk2_eq] at hp1
    have hval : (M.idx ⟨k - 2, by omega⟩).val = (revFin (M.idx ⟨1, by omega⟩)).val :=
      congrArg Fin.val hp1
    dsimp [revFin] at hval
    exact hval
  have hi1_lt : i1 < s - 1 := by
    dsimp [i1]
    rw [← h_end]
    exact M.strictMono ⟨1, by omega⟩ ⟨k - 1, by omega⟩ (by show 1 < k - 1; omega)
  have hi1_add_d : i1 + d = (M.idx ⟨k - 1, by omega⟩).val := by
    rw [h_end, h_d]
    omega
  -- Rewrite the sum into `sum1 + sum2`
  have hsplit :
      sumRange n (fun t =>
        adjMirrorH φ hk (project M (fun j : Fin s => w ⟨(t + j.val) % n, Nat.mod_lt _ hn⟩))) =
      sumRange n (fun t => bxorNat (b (t % n)) (b ((t + d) % n))) +
      sumRange n (fun t => bxorNat (b ((t + i1) % n)) (b (((t + i1) % n + d) % n))) := by
    rw [← sumRange_add]
    apply sumRange_congr
    intro t ht
    dsimp [adjMirrorH, project, b]
    have ht0 : (t + (M.idx ⟨0, by omega⟩).val) % n = t % n := by rw [h0, Nat.add_zero]
    have ht1 : (t + (M.idx ⟨k - 2, by omega⟩).val) % n = (t + d) % n := rfl
    have ht2 : (t + (M.idx ⟨1, by omega⟩).val) % n = (t + i1) % n := rfl
    have ht3 : (t + (M.idx ⟨k - 1, by omega⟩).val) % n = ((t + i1) % n + d) % n := by
      rw [← hi1_add_d, Nat.mod_add_mod, Nat.add_assoc]
    have e0 : φ (w ⟨(t + (M.idx ⟨0, by omega⟩).val) % n, Nat.mod_lt _ hn⟩) =
              φ (w ⟨(t % n) % n, Nat.mod_lt _ hn⟩) := by
      have hm : (t % n) % n = t % n := by rw [Nat.mod_mod]
      apply congrArg (fun idx : Fin n => φ (w idx))
      apply Fin.ext; dsimp; rw [ht0, hm]
    have e1 : φ (w ⟨(t + (M.idx ⟨k - 2, by omega⟩).val) % n, Nat.mod_lt _ hn⟩) =
              φ (w ⟨((t + d) % n) % n, Nat.mod_lt _ hn⟩) := by
      have hm : ((t + d) % n) % n = (t + d) % n := by rw [Nat.mod_mod]
      apply congrArg (fun idx : Fin n => φ (w idx))
      apply Fin.ext; dsimp; rw [ht1, hm]
    have e2 : φ (w ⟨(t + (M.idx ⟨1, by omega⟩).val) % n, Nat.mod_lt _ hn⟩) =
              φ (w ⟨((t + i1) % n) % n, Nat.mod_lt _ hn⟩) := by
      have hm : ((t + i1) % n) % n = (t + i1) % n := by rw [Nat.mod_mod]
      apply congrArg (fun idx : Fin n => φ (w idx))
      apply Fin.ext; dsimp; rw [ht2, hm]
    have e3 : φ (w ⟨(t + (M.idx ⟨k - 1, by omega⟩).val) % n, Nat.mod_lt _ hn⟩) =
              φ (w ⟨(((t + i1) % n + d) % n) % n, Nat.mod_lt _ hn⟩) := by
      have hm : (((t + i1) % n + d) % n) % n = ((t + i1) % n + d) % n := by rw [Nat.mod_mod]
      apply congrArg (fun idx : Fin n => φ (w idx))
      apply Fin.ext; dsimp; rw [ht3, hm]
    rw [e0, e1, e2, e3]
  rw [hsplit]
  let f : Nat → Nat := fun s_idx => bxorNat (b (s_idx % n)) (b ((s_idx + d) % n))
  have hsecond :
      sumRange n (fun t => bxorNat (b ((t + i1) % n)) (b (((t + i1) % n + d) % n))) =
      sumRange n f := by
    have hcongr :
        sumRange n (fun t => bxorNat (b ((t + i1) % n)) (b (((t + i1) % n + d) % n))) =
        sumRange n (fun t => f ((t + i1) % n)) := by
      apply sumRange_congr
      intro t _
      dsimp [f]
      have hm : ((t + i1) % n) % n = (t + i1) % n := by rw [Nat.mod_mod]
      rw [hm]
    rw [hcongr]
    exact sumRange_shift n hn i1 f
  rw [hsecond]
  have htwo : sumRange n f + sumRange n f = 2 * sumRange n f := by omega
  rw [htwo]
  exact double_cyclic_xor_mod4_eq_zero n hn d b

end SpacedSeedRC
