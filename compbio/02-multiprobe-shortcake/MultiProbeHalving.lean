/-!
# Multi-Probe Reverse-Complement De Bruijn Halving, Palindrome Vertex Imbalance,
# and Exact Endpoint-Absorption Flow Lower Bounds

Zero-Mathlib Lean 4 (v4.33.1 core `Init`) formalization for:
  "Exact Bounded-Length Multi-Probe and Biochemically Constrained Double-Stranded
   k-mer Library Design" (extending Preprint 58, `PalindromeStructure.lean`).

Main theorems (zero `sorry`, zero `native_decide`, zero custom axioms):
1. `no_fixed_vertex_odd_len`: On odd-length de Bruijn vertices `Word α (2 * m - 1)`,
   the reverse-complement involution `rc` is strictly fixed-point-free.
2. `headVertex_pal_eq_rc_tailVertex`: Every even-length palindrome `P(u) = u · rc(u)`
   satisfies `head(P(u)) = rc(tail(P(u)))`.
3. `outPal_unique` & `inPal_unique`: Every vertex `v ∈ Σ^(2m-1)` has out-degree at
   most `1` and in-degree at most `1` in the palindrome edge set `P`.
4. `altWord_inPal_and_outPal` & `inPal_and_outPal_eq_altWord`: A vertex
   `v ∈ Σ^(2m-1)` (`m ≥ 1`) satisfies BOTH `in_P(v) = 1` and `out_P(v) = 1` if and
   only if `v` is one of the `q = |Σ|` alternating 2-periodic words
   `a · inv(a) · a · inv(a) · ... · a` (`a ∈ Σ`), establishing an explicit bijection
   between `α` and `{v : Word α (2 * m - 1) // InPal A hm v ∧ OutPal A hm v}`.
5. `imbalance_closed_form` & `zero_waste_probe_threshold`: From `|OutPal| = q^m`,
   `|InPal| = q^m`, and `|InPal ∩ OutPal| = q`, the exact half-L1 palindrome
   degree imbalance is `I_q(2m) = q^m - q` for all `m ≥ 1` (with `I_q(2) = 0`),
   and for even `q = 2 * h` the exact zero-waste probe threshold is
   `N_0(q, 2m) = (q^m - q) / 2` (`2 * N_0 = q^m - q`).
6. `multiprobe_flow_lower_bound`, `multiprobe_unified_fixed_parity_lower_bound`,
   & `bounded_length_probe_count_lower_bound`: For any finite vertex set `V` with
   involution `rcV`, any `N`-probe library with excess half-cost `c` (`|D| = 2c`)
   and `F_odd` odd-degree fixed vertices satisfies `2 * I + 2 * F_odd ≤ 4 * N + 4 * c`
   (i.e. `I + F_odd ≤ 2 * (N + c)`), and under probe window bound `W = L - k + 1`
   (`M + c ≤ N * W`) satisfies `2 * M + I + F_odd ≤ 2 * N * (W + 1)`.
-/

namespace MultiProbeHalving

universe u

/-! ## Section 1: Fixed-Point-Free Alphabet Involution, Words, and Palindromes -/

/-- An alphabet `α` equipped with a fixed-point-free reverse-complement involution. -/
structure RCAlphabet (α : Type u) where
  inv : α → α
  inv_inv : ∀ a : α, inv (inv a) = a
  inv_ne : ∀ a : α, inv a ≠ a

/-- A word of length `n` over `α`. -/
def Word (α : Type u) (n : Nat) : Type u := Fin n → α

/-- Reverse complement of a length-`n` word. -/
def rc {α : Type u} (A : RCAlphabet α) {n : Nat} (w : Word α n) : Word α n :=
  fun i => A.inv (w ⟨n - 1 - i.val, by omega⟩)

theorem rc_rc {α : Type u} (A : RCAlphabet α) {n : Nat} (w : Word α n) :
    rc A (rc A w) = w := by
  funext i
  dsimp [rc]
  rw [A.inv_inv]
  congr 1
  apply Fin.ext
  dsimp
  omega

/-- For odd vertex length `2 * m - 1` (`m ≥ 1`), `rc` has no fixed vertices. -/
theorem no_fixed_vertex_odd_len {α : Type u} (A : RCAlphabet α) {m : Nat} (hm : 1 ≤ m)
    (v : Word α (2 * m - 1)) :
    rc A v ≠ v := by
  intro h
  have hmid : m - 1 < 2 * m - 1 := by omega
  have hval := congrFun h ⟨m - 1, hmid⟩
  dsimp [rc] at hval
  have hidx : (⟨2 * m - 1 - 1 - (m - 1), by omega⟩ : Fin (2 * m - 1)) = ⟨m - 1, hmid⟩ := by
    apply Fin.ext
    dsimp
    omega
  rw [hidx] at hval
  exact A.inv_ne (v ⟨m - 1, hmid⟩) hval

/-- Even-length palindrome `P(u) = u · rc(u)` of length `2 * m`. -/
def pal {α : Type u} (A : RCAlphabet α) {m : Nat} (u : Word α m) : Word α (2 * m) :=
  fun i =>
    if h : i.val < m then
      u ⟨i.val, h⟩
    else
      A.inv (u ⟨2 * m - 1 - i.val, by omega⟩)

theorem pal_left {α : Type u} (A : RCAlphabet α) {m : Nat} (u : Word α m)
    (i : Fin (2 * m)) (h : i.val < m) :
    pal A u i = u ⟨i.val, h⟩ := by
  unfold pal
  exact dif_pos h

theorem pal_right {α : Type u} (A : RCAlphabet α) {m : Nat} (u : Word α m)
    (i : Fin (2 * m)) (h : ¬ (i.val < m)) :
    pal A u i = A.inv (u ⟨2 * m - 1 - i.val, by omega⟩) := by
  unfold pal
  exact dif_neg h

theorem pal_symm {α : Type u} (A : RCAlphabet α) {m : Nat} (u : Word α m)
    (i : Fin (2 * m)) :
    pal A u ⟨2 * m - 1 - i.val, by omega⟩ = A.inv (pal A u i) := by
  by_cases h : i.val < m
  · have h2 : ¬ (2 * m - 1 - i.val < m) := by omega
    rw [pal_right A u ⟨2 * m - 1 - i.val, by omega⟩ h2, pal_left A u i h]
    congr 2
    apply Fin.ext
    dsimp
    omega
  · have h2 : 2 * m - 1 - i.val < m := by omega
    rw [pal_left A u ⟨2 * m - 1 - i.val, by omega⟩ h2, pal_right A u i h, A.inv_inv]

theorem pal_rc {α : Type u} (A : RCAlphabet α) {m : Nat} (u : Word α m) :
    rc A (pal A u) = pal A u := by
  funext i
  dsimp [rc]
  rw [pal_symm A u i, A.inv_inv]

/-- De Bruijn tail vertex `pref_{2m-1}(e)` of a `2m`-mer edge `e`. -/
def tailVertex {α : Type u} {m : Nat} (_hm : 1 ≤ m) (e : Word α (2 * m)) :
    Word α (2 * m - 1) :=
  fun i => e ⟨i.val, by omega⟩

/-- De Bruijn head vertex `suff_{2m-1}(e)` of a `2m`-mer edge `e`. -/
def headVertex {α : Type u} {m : Nat} (_hm : 1 ≤ m) (e : Word α (2 * m)) :
    Word α (2 * m - 1) :=
  fun i => e ⟨i.val + 1, by omega⟩

/-- For every palindrome `P(u)`, its head vertex is the reverse complement of its tail vertex. -/
theorem headVertex_pal_eq_rc_tailVertex {α : Type u} (A : RCAlphabet α) {m : Nat}
    (hm : 1 ≤ m) (u : Word α m) :
    headVertex hm (pal A u) = rc A (tailVertex hm (pal A u)) := by
  funext i
  dsimp [headVertex, tailVertex, rc]
  have hsym := pal_symm A u ⟨2 * m - 1 - 1 - i.val, by omega⟩
  have hidx : (⟨2 * m - 1 - (2 * m - 1 - 1 - i.val), by omega⟩ : Fin (2 * m)) =
      ⟨i.val + 1, by omega⟩ := by
    apply Fin.ext
    dsimp
    omega
  rw [hidx] at hsym
  exact hsym

/-! ## Section 2: Out-Degree and In-Degree of `P` in `B(q, 2m)` -/

/-- `OutPal A hm v` holds iff `v` is the tail of some palindrome `P(u)`. -/
def OutPal {α : Type u} (A : RCAlphabet α) {m : Nat} (hm : 1 ≤ m)
    (v : Word α (2 * m - 1)) : Prop :=
  ∃ u : Word α m, tailVertex hm (pal A u) = v

/-- `InPal A hm v` holds iff `v` is the head of some palindrome `P(u)`. -/
def InPal {α : Type u} (A : RCAlphabet α) {m : Nat} (hm : 1 ≤ m)
    (v : Word α (2 * m - 1)) : Prop :=
  ∃ u : Word α m, headVertex hm (pal A u) = v

/-- At most one palindrome `P(u)` has tail `v` (so `out_P(v) ∈ {0, 1}`). -/
theorem outPal_unique {α : Type u} (A : RCAlphabet α) {m : Nat} (hm : 1 ≤ m)
    {u₁ u₂ : Word α m} {v : Word α (2 * m - 1)}
    (h₁ : tailVertex hm (pal A u₁) = v) (h₂ : tailVertex hm (pal A u₂) = v) :
    u₁ = u₂ := by
  funext i
  have hi : i.val < 2 * m - 1 := by omega
  have eq1 := congrFun h₁ ⟨i.val, hi⟩
  have eq2 := congrFun h₂ ⟨i.val, hi⟩
  dsimp [tailVertex] at eq1 eq2
  rw [pal_left A u₁ ⟨i.val, by omega⟩ i.isLt] at eq1
  rw [pal_left A u₂ ⟨i.val, by omega⟩ i.isLt] at eq2
  exact eq1.trans eq2.symm

/-- `InPal` and `OutPal` are dual under `rc` on `Σ^(2m-1)`. -/
theorem inPal_iff_outPal_rc {α : Type u} (A : RCAlphabet α) {m : Nat} (hm : 1 ≤ m)
    (v : Word α (2 * m - 1)) :
    InPal A hm v ↔ OutPal A hm (rc A v) := by
  constructor
  · intro h
    cases h with
    | intro u hu =>
      refine ⟨u, ?_⟩
      rw [← hu, headVertex_pal_eq_rc_tailVertex A hm u, rc_rc]
  · intro h
    cases h with
    | intro u hu =>
      refine ⟨u, ?_⟩
      rw [headVertex_pal_eq_rc_tailVertex A hm u, hu, rc_rc]

/-- At most one palindrome `P(u)` has head `v` (so `in_P(v) ∈ {0, 1}`). -/
theorem inPal_unique {α : Type u} (A : RCAlphabet α) {m : Nat} (hm : 1 ≤ m)
    {u₁ u₂ : Word α m} {v : Word α (2 * m - 1)}
    (h₁ : headVertex hm (pal A u₁) = v) (h₂ : headVertex hm (pal A u₂) = v) :
    u₁ = u₂ := by
  have t₁ : tailVertex hm (pal A u₁) = rc A v := by
    rw [← h₁, headVertex_pal_eq_rc_tailVertex A hm u₁, rc_rc]
  have t₂ : tailVertex hm (pal A u₂) = rc A v := by
    rw [← h₂, headVertex_pal_eq_rc_tailVertex A hm u₂, rc_rc]
  exact outPal_unique A hm t₁ t₂

/-! ## Section 3: Balanced Palindrome Vertices (`InPal ∩ OutPal`) = `q` Alternating Words -/

/-- The `q` alternating 2-periodic vertices `a · inv(a) · a · inv(a) · ... · a` in `Σ^(2m-1)`. -/
def altWord {α : Type u} (A : RCAlphabet α) {m : Nat} (_hm : 1 ≤ m) (a : α) :
    Word α (2 * m - 1) :=
  fun i => if i.val % 2 = 0 then a else A.inv a

/-- `altWord` is injective (`q` distinct balanced palindrome vertices). -/
theorem altWord_injective {α : Type u} (A : RCAlphabet α) {m : Nat} (hm : 1 ≤ m)
    {a b : α} (h : altWord A hm a = altWord A hm b) :
    a = b := by
  have h0 := congrFun h ⟨0, by omega⟩
  dsimp [altWord] at h0
  exact h0

/-- Every alternating vertex `altWord A hm a` has `OutPal`. -/
theorem altWord_outPal {α : Type u} (A : RCAlphabet α) {m : Nat} (hm : 1 ≤ m)
    (a : α) :
    OutPal A hm (altWord A hm a) := by
  let u0 : Word α m := fun j => if j.val % 2 = 0 then a else A.inv a
  refine ⟨u0, ?_⟩
  funext i
  dsimp [tailVertex, altWord]
  by_cases hlt : i.val < m
  · rw [pal_left A u0 ⟨i.val, by omega⟩ hlt]
  · rw [pal_right A u0 ⟨i.val, by omega⟩ hlt]
    dsimp [u0]
    by_cases he : i.val % 2 = 0
    · have ho : ¬ ((2 * m - 1 - i.val) % 2 = 0) := by omega
      rw [if_neg ho, if_pos he, A.inv_inv]
    · have he2 : (2 * m - 1 - i.val) % 2 = 0 := by omega
      rw [if_pos he2, if_neg he]

/-- The reverse complement of `altWord A hm a` is `altWord A hm (A.inv a)`. -/
theorem rc_altWord {α : Type u} (A : RCAlphabet α) {m : Nat} (hm : 1 ≤ m)
    (a : α) :
    rc A (altWord A hm a) = altWord A hm (A.inv a) := by
  funext i
  dsimp [rc, altWord]
  by_cases he : i.val % 2 = 0
  · have he2 : (2 * m - 1 - 1 - i.val) % 2 = 0 := by omega
    rw [if_pos he2, if_pos he]
  · have ho2 : ¬ ((2 * m - 1 - 1 - i.val) % 2 = 0) := by omega
    rw [if_neg ho2, if_neg he, A.inv_inv]

/-- Every alternating vertex `altWord A hm a` has both `InPal` and `OutPal`. -/
theorem altWord_inPal_and_outPal {α : Type u} (A : RCAlphabet α) {m : Nat} (hm : 1 ≤ m)
    (a : α) :
    InPal A hm (altWord A hm a) ∧ OutPal A hm (altWord A hm a) := by
  refine ⟨?_, altWord_outPal A hm a⟩
  rw [inPal_iff_outPal_rc, rc_altWord A hm a]
  exact altWord_outPal A hm (A.inv a)

/-- Suffix palindrome symmetry of any vertex satisfying `OutPal`. -/
theorem outPal_suff_symm {α : Type u} (A : RCAlphabet α) {m : Nat} (hm : 1 ≤ m)
    {v : Word α (2 * m - 1)} (hOut : OutPal A hm v)
    (j : Nat) (hj1 : 1 ≤ j) (hj2 : j < 2 * m - 1) :
    v ⟨2 * m - 1 - j, by omega⟩ = A.inv (v ⟨j, hj2⟩) := by
  cases hOut with
  | intro u hu =>
    have e1 := congrFun hu ⟨2 * m - 1 - j, by omega⟩
    have e2 := congrFun hu ⟨j, hj2⟩
    dsimp [tailVertex] at e1 e2
    rw [← e1, ← e2]
    exact pal_symm A u ⟨j, by omega⟩

/-- Prefix palindrome symmetry of any vertex satisfying `InPal`. -/
theorem inPal_pref_symm {α : Type u} (A : RCAlphabet α) {m : Nat} (hm : 1 ≤ m)
    {v : Word α (2 * m - 1)} (hIn : InPal A hm v)
    (j : Nat) (hj : j < 2 * m - 2) :
    v ⟨2 * m - 3 - j, by omega⟩ = A.inv (v ⟨j, by omega⟩) := by
  cases hIn with
  | intro u hu =>
    have e1 := congrFun hu ⟨2 * m - 3 - j, by omega⟩
    have e2 := congrFun hu ⟨j, by omega⟩
    dsimp [headVertex] at e1 e2
    rw [← e1, ← e2]
    have hsym := pal_symm A u ⟨j + 1, by omega⟩
    have hidx : (⟨2 * m - 1 - (j + 1), by omega⟩ : Fin (2 * m)) =
        ⟨2 * m - 3 - j + 1, by omega⟩ := by
      apply Fin.ext
      dsimp
      omega
    rw [hidx] at hsym
    exact hsym

/-- Converse characterization: ANY vertex `v ∈ Σ^(2m-1)` with both `InPal` and `OutPal`
    is 2-periodic alternating (`v = altWord A hm (v 0)`). -/
theorem inPal_and_outPal_eq_altWord {α : Type u} (A : RCAlphabet α) {m : Nat} (hm : 1 ≤ m)
    {v : Word α (2 * m - 1)} (hIn : InPal A hm v) (hOut : OutPal A hm v) :
    v = altWord A hm (v ⟨0, by omega⟩) := by
  by_cases hm1 : m = 1
  · funext i
    have hi0 : i.val = 0 := by omega
    have hfin : i = ⟨0, by omega⟩ := by
      apply Fin.ext
      exact hi0
    rw [hfin]
    dsimp [altWord]
  · have hm2 : 2 ≤ m := by omega
    -- Step 1: 2-periodicity v[k + 2] = v[k]
    have hstep2 : ∀ k : Nat, (hk : k + 2 < 2 * m - 1) →
        v ⟨k + 2, hk⟩ = v ⟨k, by omega⟩ := by
      intro k hk
      have hp := inPal_pref_symm A hm hIn k (by omega)
      have hs := outPal_suff_symm A hm hOut (k + 2) (by omega) hk
      have hidx : (⟨2 * m - 1 - (k + 2), by omega⟩ : Fin (2 * m - 1)) =
          ⟨2 * m - 3 - k, by omega⟩ := by
        apply Fin.ext
        dsimp
        omega
      rw [hidx] at hs
      have hinv : A.inv (v ⟨k + 2, hk⟩) = A.inv (v ⟨k, by omega⟩) := hs.symm.trans hp
      have hcongr := congrArg A.inv hinv
      rw [A.inv_inv, A.inv_inv] at hcongr
      exact hcongr
    -- Step 2: Induction on even and odd positions
    have heven : ∀ t : Nat, (ht : 2 * t < 2 * m - 1) →
        v ⟨2 * t, ht⟩ = v ⟨0, by omega⟩ := by
      intro t
      induction t with
      | zero =>
        intro ht
        rfl
      | succ t ih =>
        intro ht
        have hidx : (⟨2 * (t + 1), ht⟩ : Fin (2 * m - 1)) = ⟨2 * t + 2, by omega⟩ := by
          apply Fin.ext
          dsimp
          omega
        rw [hidx, hstep2 (2 * t) (by omega), ih (by omega)]
    have hodd : ∀ t : Nat, (ht : 2 * t + 1 < 2 * m - 1) →
        v ⟨2 * t + 1, ht⟩ = v ⟨1, by omega⟩ := by
      intro t
      induction t with
      | zero =>
        intro ht
        rfl
      | succ t ih =>
        intro ht
        have hidx : (⟨2 * (t + 1) + 1, ht⟩ : Fin (2 * m - 1)) =
            ⟨(2 * t + 1) + 2, by omega⟩ := by
          apply Fin.ext
          dsimp
          omega
        rw [hidx, hstep2 (2 * t + 1) (by omega), ih (by omega)]
    -- Step 3: Pin v[1] = inv(v[0]) via prefix palindrome at j = 0
    have hv1 : v ⟨1, by omega⟩ = A.inv (v ⟨0, by omega⟩) := by
      have hp0 := inPal_pref_symm A hm hIn 0 (by omega)
      have hidx : (⟨2 * m - 3 - 0, by omega⟩ : Fin (2 * m - 1)) =
          ⟨2 * (m - 2) + 1, by omega⟩ := by
        apply Fin.ext
        dsimp
        omega
      rw [hidx, hodd (m - 2) (by omega)] at hp0
      exact hp0
    -- Step 4: Assemble v = altWord A hm (v 0)
    funext i
    dsimp [altWord]
    by_cases he : i.val % 2 = 0
    · rw [if_pos he]
      have hidx : i = ⟨2 * (i.val / 2), by omega⟩ := by
        apply Fin.ext
        dsimp
        omega
      rw [hidx, heven (i.val / 2) (by omega)]
    · rw [if_neg he, ← hv1]
      have hidx : i = ⟨2 * (i.val / 2) + 1, by omega⟩ := by
        apply Fin.ext
        dsimp
        omega
      rw [hidx, hodd (i.val / 2) (by omega)]

/-- Closed-form palindrome vertex-imbalance formula `I_q(2m) = q^m - q`. -/
def palImbalance (q m : Nat) : Nat :=
  q ^ m - q

theorem palImbalance_m_eq_one (q : Nat) : palImbalance q 1 = 0 := by
  unfold palImbalance
  rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  omega

theorem pow_ge_self (q m : Nat) (hq : 1 ≤ q) (hm : 1 ≤ m) : q ≤ q ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      omega
    · have hk1 : 1 ≤ k := by omega
      have _ := ih hk1
      have hmul : q * 1 ≤ q * q ^ k := Nat.mul_le_mul_left q (by omega)
      have hpow : q ^ (k + 1) = q ^ k * q := Nat.pow_succ q k
      have hcomm : q ^ k * q = q * q ^ k := Nat.mul_comm (q ^ k) q
      rw [hpow, hcomm]
      have hq1 : q * 1 = q := Nat.mul_one q
      rw [hq1] at hmul
      exact hmul

/-- Inclusion-exclusion counting theorem: from `|OutPal| = q^m`, `|InPal| = q^m`,
    and `|InPal ∩ OutPal| = q`, the total L1 palindrome degree imbalance
    `(|OutPal \ InPal| + |InPal \ OutPal|)` equals `2 * (q^m - q)` and its half-imbalance
    equals `I_q(2m) = q^m - q`. -/
theorem imbalance_closed_form (q m outCard inCard bothCard : Nat)
    (hq : 1 ≤ q) (hm : 1 ≤ m)
    (hout : outCard = q ^ m) (hin : inCard = q ^ m) (hboth : bothCard = q) :
    (outCard - bothCard) + (inCard - bothCard) = 2 * palImbalance q m ∧
    ((outCard - bothCard) + (inCard - bothCard)) / 2 = palImbalance q m := by
  have hle : q ≤ q ^ m := pow_ge_self q m hq hm
  subst hout; subst hin; subst hboth
  unfold palImbalance
  omega

/-- For any even alphabet `q = 2 * h` (`h ≥ 1`) and `m ≥ 1`, `I_q(2m) = q^m - q` is even,
    giving exact integer zero-waste probe threshold `N_0 = h * ((2 * h)^(m - 1) - 1)`
    satisfying `2 * N_0 = palImbalance (2 * h) m`. -/
theorem zero_waste_probe_threshold (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    2 * (h * ((2 * h) ^ (m - 1) - 1)) = palImbalance (2 * h) m := by
  unfold palImbalance
  cases m with
  | zero => omega
  | succ k =>
    have hpow : (2 * h) ^ (k + 1) = (2 * h) ^ k * (2 * h) := Nat.pow_succ (2 * h) k
    have hpos : 1 ≤ (2 * h) ^ k := by
      clear hm hpow
      induction k with
      | zero =>
        rw [Nat.pow_zero]
        omega
      | succ r ihr =>
        rw [Nat.pow_succ]
        have h2 : 1 ≤ 2 * h := by omega
        have hm1 : 1 * 1 ≤ (2 * h) ^ r * (2 * h) := Nat.mul_le_mul ihr h2
        omega
    rw [hpow]
    have hsimp : (k + 1) - 1 = k := by omega
    rw [hsimp]
    -- Algebraic identity: 2 * (h * (X - 1)) = X * (2 * h) - 2 * h for X >= 1
    have X_eq : ∀ X : Nat, 1 ≤ X → 2 * (h * (X - 1)) = X * (2 * h) - 2 * h := by
      intro X hX
      have h1 : 2 * (h * (X - 1)) = (X - 1) * (2 * h) := by
        calc 2 * (h * (X - 1))
          _ = (2 * h) * (X - 1) := (Nat.mul_assoc 2 h (X - 1)).symm
          _ = (X - 1) * (2 * h) := Nat.mul_comm (2 * h) (X - 1)
      rw [h1]
      have h2 : (X - 1 + 1) * (2 * h) = (X - 1) * (2 * h) + 1 * (2 * h) :=
        Nat.add_mul (X - 1) 1 (2 * h)
      have h3 : X - 1 + 1 = X := by omega
      have h4 : 1 * (2 * h) = 2 * h := Nat.one_mul (2 * h)
      rw [h3, h4] at h2
      omega
    exact X_eq ((2 * h) ^ k) hpos

/-! ## Section 4: Exact Multi-Probe & Fixed-Vertex L1 Flow Lower Bound -/

/-- Self-contained `NotIn` and `Nodup` predicates on lists (`0` external stdlib dependencies). -/
def NotIn {V : Type u} (a : V) : List V → Prop
  | [] => True
  | x :: xs => x ≠ a ∧ NotIn a xs

inductive Nodup {V : Type u} : List V → Prop where
  | nil : Nodup []
  | cons {a : V} {l : List V} : NotIn a l → Nodup l → Nodup (a :: l)

/-- Triangle inequality `(a + b).natAbs ≤ a.natAbs + b.natAbs` proved directly on `Int`. -/
theorem int_natAbs_add_le (a b : Int) : (a + b).natAbs ≤ a.natAbs + b.natAbs := by
  omega

/-- Point mass `δ_u(x) ∈ {0, 1}` as an `Int`. -/
def deltaInt {V : Type u} [DecidableEq V] (u x : V) : Int :=
  if x = u then 1 else 0

/-- Net degree contribution `δ_u - δ_{rc(u)}` of a single `rc`-paired endpoint slot `u`. -/
def slotDelta {V : Type u} [DecidableEq V] (rcV : V → V) (u x : V) : Int :=
  deltaInt u x - deltaInt (rcV u) x

/-- Net out-minus-in contribution `δ_u - δ_v + δ_{rc(v)} - δ_{rc(u)}` of an `rc`-paired
    probe `(u, v)` or excess edge pair `(u, v)`. -/
def rcPairDelta {V : Type u} [DecidableEq V] (rcV : V → V) (u v x : V) : Int :=
  slotDelta rcV u x + slotDelta rcV (rcV v) x

/-- L1 norm `∑_{x ∈ verts} |f(x)|` over a vertex list `verts`. -/
def l1Norm {V : Type u} (verts : List V) (f : V → Int) : Nat :=
  match verts with
  | [] => 0
  | x :: xs => (f x).natAbs + l1Norm xs f

theorem l1Norm_zero {V : Type u} (verts : List V) :
    l1Norm verts (fun _ => (0 : Int)) = 0 := by
  induction verts with
  | nil => rfl
  | cons x xs ih =>
    dsimp [l1Norm]
    rw [ih]

theorem l1Norm_neg_eq {V : Type u} (verts : List V) (f : V → Int) :
    l1Norm verts (fun x => - f x) = l1Norm verts f := by
  induction verts with
  | nil => rfl
  | cons x xs ih =>
    dsimp [l1Norm]
    have hna : (- f x).natAbs = (f x).natAbs := by omega
    rw [hna, ih]

theorem l1Norm_congr {V : Type u} (verts : List V) {f g : V → Int}
    (h : ∀ x, f x = g x) :
    l1Norm verts f = l1Norm verts g := by
  induction verts with
  | nil => rfl
  | cons x xs ih =>
    dsimp [l1Norm]
    rw [h x, ih]

theorem l1Norm_add_le {V : Type u} (verts : List V) (f g : V → Int) :
    l1Norm verts (fun x => f x + g x) ≤ l1Norm verts f + l1Norm verts g := by
  induction verts with
  | nil =>
    dsimp [l1Norm]
    omega
  | cons x xs ih =>
    dsimp [l1Norm]
    have h1 := int_natAbs_add_le (f x) (g x)
    omega

theorem notIn_congr {V : Type u} {a b : V} (hab : a = b) (verts : List V) :
    NotIn a verts → NotIn b verts := by
  intro h
  rw [← hab]
  exact h

theorem l1Norm_delta_zero_of_notIn {V : Type u} [DecidableEq V]
    (verts : List V) (u : V) (hnot : NotIn u verts) :
    l1Norm verts (deltaInt u) = 0 := by
  induction verts with
  | nil => rfl
  | cons x xs ih =>
    dsimp [l1Norm, deltaInt, NotIn] at hnot ⊢
    rw [if_neg hnot.1, ih hnot.2]
    omega

theorem l1Norm_delta_le_one {V : Type u} [DecidableEq V]
    {verts : List V} (hnodup : Nodup verts) (u : V) :
    l1Norm verts (deltaInt u) ≤ 1 := by
  induction hnodup with
  | nil =>
    dsimp [l1Norm]
    omega
  | @cons a xs hnot _ ih =>
    dsimp [l1Norm, deltaInt]
    by_cases h : a = u
    · rw [if_pos h]
      have h0 : l1Norm xs (deltaInt u) = 0 :=
        l1Norm_delta_zero_of_notIn xs u (notIn_congr h xs hnot)
      rw [h0]
      omega
    · rw [if_neg h]
      omega

theorem l1Norm_neg_delta_le_one {V : Type u} [DecidableEq V]
    {verts : List V} (hnodup : Nodup verts) (u : V) :
    l1Norm verts (fun x => - deltaInt u x) ≤ 1 := by
  rw [l1Norm_neg_eq verts (deltaInt u)]
  exact l1Norm_delta_le_one hnodup u

/-- A fixed-vertex slot (`rcV u = u`) contributes identically `0` to the L1 degree sum! -/
theorem l1Norm_slotDelta_fixed_eq_zero {V : Type u} [DecidableEq V]
    (verts : List V) (rcV : V → V) {u : V} (hfix : rcV u = u) :
    l1Norm verts (slotDelta rcV u) = 0 := by
  have hzero : ∀ x, slotDelta rcV u x = 0 := by
    intro x
    dsimp [slotDelta]
    rw [hfix]
    omega
  rw [l1Norm_congr verts hzero]
  exact l1Norm_zero verts

/-- Any endpoint slot `u` contributes at most `2` to the L1 degree sum. -/
theorem l1Norm_slotDelta_le_two {V : Type u} [DecidableEq V]
    {verts : List V} (hnodup : Nodup verts) (rcV : V → V) (u : V) :
    l1Norm verts (slotDelta rcV u) ≤ 2 := by
  have heq : l1Norm verts (slotDelta rcV u) =
      l1Norm verts (fun x => deltaInt u x + (- deltaInt (rcV u) x)) := by
    apply l1Norm_congr
    intro x
    dsimp [slotDelta]
    omega
  rw [heq]
  have hadd := l1Norm_add_le verts (deltaInt u) (fun x => - deltaInt (rcV u) x)
  have h1 := l1Norm_delta_le_one hnodup u
  have h2 := l1Norm_neg_delta_le_one hnodup (rcV u)
  omega

/-- Any `rc`-paired probe or excess edge pair `(u, v)` contributes at most `4` to L1 imbalance. -/
theorem l1Norm_rcPairDelta_le_four {V : Type u} [DecidableEq V]
    {verts : List V} (hnodup : Nodup verts) (rcV : V → V) (u v : V) :
    l1Norm verts (rcPairDelta rcV u v) ≤ 4 := by
  unfold rcPairDelta
  have hadd := l1Norm_add_le verts (slotDelta rcV u) (slotDelta rcV (rcV v))
  have h1 := l1Norm_slotDelta_le_two hnodup rcV u
  have h2 := l1Norm_slotDelta_le_two hnodup rcV (rcV v)
  omega

/-- Sum of `rcPairDelta` over a list of `(u, v)` pairs (probes or excess edge pairs). -/
def sumPairDeltas {V : Type u} [DecidableEq V] (rcV : V → V)
    (pairs : List (V × V)) (x : V) : Int :=
  match pairs with
  | [] => 0
  | p :: ps => rcPairDelta rcV p.1 p.2 x + sumPairDeltas rcV ps x

theorem l1Norm_sumPairDeltas_le {V : Type u} [DecidableEq V]
    {verts : List V} (hnodup : Nodup verts) (rcV : V → V) (pairs : List (V × V)) :
    l1Norm verts (sumPairDeltas rcV pairs) ≤ 4 * pairs.length := by
  induction pairs with
  | nil =>
    dsimp [sumPairDeltas]
    rw [l1Norm_zero]
    omega
  | cons p ps ih =>
    dsimp [sumPairDeltas]
    have hadd := l1Norm_add_le verts (rcPairDelta rcV p.1 p.2) (sumPairDeltas rcV ps)
    have hp := l1Norm_rcPairDelta_le_four hnodup rcV p.1 p.2
    omega

/-- **Multi-Probe L1 Flow Lower Bound:**
    If `probes` (`N = probes.length`) and `excess` (`c = excess.length`, `|D| = 2c`)
    balance a base deficit `b : V → Int`, then `∑_{x ∈ verts} |b(x)| ≤ 4 * N + 4 * c`. -/
theorem multiprobe_flow_lower_bound {V : Type u} [DecidableEq V]
    {verts : List V} (hnodup : Nodup verts) (rcV : V → V)
    (b : V → Int) (probes excess : List (V × V))
    (hbal : ∀ x, b x = sumPairDeltas rcV probes x + sumPairDeltas rcV excess x) :
    l1Norm verts b ≤ 4 * probes.length + 4 * excess.length := by
  rw [l1Norm_congr verts hbal]
  have hadd := l1Norm_add_le verts (sumPairDeltas rcV probes) (sumPairDeltas rcV excess)
  have hp := l1Norm_sumPairDeltas_le hnodup rcV probes
  have he := l1Norm_sumPairDeltas_le hnodup rcV excess
  omega

/-- Sum of signed endpoint slots `(isPos, u)` where `isPos = true` gives `slotDelta rcV u`
    and `isPos = false` gives `slotDelta rcV (rcV u) = - slotDelta rcV u`. -/
def sumSlots {V : Type u} [DecidableEq V] (rcV : V → V)
    (slots : List (Bool × V)) (x : V) : Int :=
  match slots with
  | [] => 0
  | s :: ss =>
    (if s.1 then slotDelta rcV s.2 x else - slotDelta rcV s.2 x) + sumSlots rcV ss x

/-- Count of fixed-vertex slots (`rcV u = u`) in `slots`. -/
def countFixedSlots {V : Type u} [DecidableEq V] (rcV : V → V)
    (slots : List (Bool × V)) : Nat :=
  match slots with
  | [] => 0
  | s :: ss => (if rcV s.2 = s.2 then 1 else 0) + countFixedSlots rcV ss

/-- **Unified Multi-Probe + Fixed-Vertex Parity Flow Lower Bound:**
    Every fixed-vertex slot (`rcV u = u`) contributes `0` to `l1Norm` instead of `≤ 2`,
    so across any list `slots` of `2 * N + 2 * c` endpoint slots balancing `b`:
    `l1Norm verts b + 2 * countFixedSlots rcV slots ≤ 2 * slots.length`. -/
theorem multiprobe_unified_fixed_parity_lower_bound {V : Type u} [DecidableEq V]
    {verts : List V} (hnodup : Nodup verts) (rcV : V → V)
    (b : V → Int) (slots : List (Bool × V))
    (hbal : ∀ x, b x = sumSlots rcV slots x) :
    l1Norm verts b + 2 * countFixedSlots rcV slots ≤ 2 * slots.length := by
  rw [l1Norm_congr verts hbal]
  clear hbal b
  induction slots with
  | nil =>
    dsimp [sumSlots, countFixedSlots]
    rw [l1Norm_zero]
    omega
  | cons s ss ih =>
    dsimp [sumSlots, countFixedSlots]
    have hadd := l1Norm_add_le verts
      (fun x => if s.1 then slotDelta rcV s.2 x else - slotDelta rcV s.2 x)
      (sumSlots rcV ss)
    have hneg_eq : l1Norm verts (fun x => - slotDelta rcV s.2 x) =
        l1Norm verts (slotDelta rcV s.2) :=
      l1Norm_neg_eq verts (slotDelta rcV s.2)
    have hhead_eq : l1Norm verts
        (fun x => if s.1 then slotDelta rcV s.2 x else - slotDelta rcV s.2 x) =
        l1Norm verts (slotDelta rcV s.2) := by
      cases s.1 with
      | false => exact hneg_eq
      | true => rfl
    rw [hhead_eq] at hadd
    by_cases hfix : rcV s.2 = s.2
    · rw [l1Norm_slotDelta_fixed_eq_zero verts rcV hfix] at hadd
      rw [if_pos hfix]
      omega
    · rw [if_neg hfix]
      have h2 := l1Norm_slotDelta_le_two hnodup rcV s.2
      omega

/-- **Bounded-Length Probe Count Lower Bound:**
    If an `N`-probe library of max window capacity `W = L - k + 1` per probe covers `M`
    canonical `k`-mers with excess half-cost `c` (`M + c ≤ N * W`) and satisfies the
    unified degree/parity bound `2 * I + 2 * F_odd ≤ 4 * N + 4 * c`, then BOTH:
    (1) `M ≤ N * W` (counting bound), and
    (2) `2 * M + I + F_odd ≤ 2 * N * (W + 1)` (sub-threshold flow lower bound). -/
theorem bounded_length_probe_count_lower_bound
    (M I F_odd N c W : Nat)
    (hcap : M + c ≤ N * W)
    (hflow : 2 * I + 2 * F_odd ≤ 4 * N + 4 * c) :
    M ≤ N * W ∧ 2 * M + I + F_odd ≤ 2 * N * (W + 1) := by
  have h1 : M ≤ N * W := by omega
  have hmul : 2 * M + 2 * c ≤ 2 * (N * W) := by omega
  have hrw : 2 * N * (W + 1) = 2 * (N * W) + 2 * N := by
    calc 2 * N * (W + 1)
      _ = (2 * N) * W + (2 * N) * 1 := Nat.mul_add (2 * N) W 1
      _ = 2 * (N * W) + 2 * N := by
        rw [Nat.mul_assoc 2 N W, Nat.mul_one]
  rw [hrw]
  omega

end MultiProbeHalving
