import OOOOOOB.Game

/-!
# OOOOOOB Version C: Exact 7-Pile State-Compression Soundness Bridge

Connects list-based positions `p : List Nat` (with `∀ x ∈ p, x ≤ 7` and `p.length ≤ 31`)
to 35-bit packed count codes (`5` bits per pile size `1..7`), balanced strategy trees `KT`,
and `Cert`-level reflection (`KT.all (checkNode kt) = true → Lose p`).
-/

namespace OOOOOOB

/-- 7-slot count tuple for piles of sizes `1..7`. -/
structure St7 where
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat
  deriving DecidableEq

/-- Total number of non-empty piles (`1..7`). -/
def St7.sum (st : St7) : Nat :=
  st.c1 + st.c2 + st.c3 + st.c4 + st.c5 + st.c6 + st.c7

/-- Pack `St7` at radix `32` (`5` bits per slot, valid whenever each `c_k < 32`). -/
def pack7 (st : St7) : Nat :=
  st.c1 + st.c2 * 32 + st.c3 * 1024 + st.c4 * 32768 +
  st.c5 * 1048576 + st.c6 * 33554432 + st.c7 * 1073741824

/-- Unpack a `Nat` back into `St7` at radix `32`. -/
def unpack7 (p : Nat) : St7 :=
  { c1 := p % 32
    c2 := (p / 32) % 32
    c3 := (p / 1024) % 32
    c4 := (p / 32768) % 32
    c5 := (p / 1048576) % 32
    c6 := (p / 33554432) % 32
    c7 := (p / 1073741824) % 32 }

def countsSt7 (p : List Nat) : St7 :=
  { c1 := p.count 1
    c2 := p.count 2
    c3 := p.count 3
    c4 := p.count 4
    c5 := p.count 5
    c6 := p.count 6
    c7 := p.count 7 }

def counts7 (p : List Nat) : Nat :=
  pack7 (countsSt7 p)

theorem div_32 (a b : Nat) (ha : a < 32) : (a + b * 32) / 32 = b := by
  rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem mod_32 (a b : Nat) (ha : a < 32) : (a + b * 32) % 32 = a := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

theorem pack7_factor (st : St7) :
    pack7 st = st.c1 + (st.c2 + (st.c3 + (st.c4 + (st.c5 + (st.c6 + st.c7 * 32) * 32) * 32) * 32) * 32) * 32 := by
  simp only [pack7]
  omega

theorem unpack7_pack7 (st : St7)
    (h1 : st.c1 < 32) (h2 : st.c2 < 32) (h3 : st.c3 < 32)
    (h4 : st.c4 < 32) (h5 : st.c5 < 32) (h6 : st.c6 < 32) (h7 : st.c7 < 32) :
    unpack7 (pack7 st) = st := by
  have hdiv32 : ∀ a b, (a + b * 32) / 32 = a / 32 + b := fun a b =>
    Nat.add_mul_div_right a b (by decide)
  rw [pack7_factor st]
  simp only [unpack7]
  have e1 : (st.c1 + (st.c2 + (st.c3 + (st.c4 + (st.c5 + (st.c6 + st.c7 * 32) * 32) * 32) * 32) * 32) * 32) % 32 = st.c1 :=
    mod_32 _ _ h1
  have d1 : (st.c1 + (st.c2 + (st.c3 + (st.c4 + (st.c5 + (st.c6 + st.c7 * 32) * 32) * 32) * 32) * 32) * 32) / 32 =
      st.c2 + (st.c3 + (st.c4 + (st.c5 + (st.c6 + st.c7 * 32) * 32) * 32) * 32) * 32 :=
    div_32 _ _ h1
  have h1024 : ∀ x, x / 1024 = (x / 32) / 32 := fun x => by omega
  have h32768 : ∀ x, x / 32768 = (x / 1024) / 32 := fun x => by omega
  have h1048576 : ∀ x, x / 1048576 = (x / 32768) / 32 := fun x => by omega
  have h33554432 : ∀ x, x / 33554432 = (x / 1048576) / 32 := fun x => by omega
  have h1073741824 : ∀ x, x / 1073741824 = (x / 33554432) / 32 := fun x => by omega
  rw [h1073741824, h33554432, h1048576, h32768, h1024, d1, e1]
  rw [div_32 _ _ h2, mod_32 _ _ h2, div_32 _ _ h3, mod_32 _ _ h3,
      div_32 _ _ h4, mod_32 _ _ h4, div_32 _ _ h5, mod_32 _ _ h5,
      div_32 _ _ h6, mod_32 _ _ h6, Nat.mod_eq_of_lt h7]

/-- All-even boolean test on a packed 35-bit state (true iff odd-size pile counts are 0). -/
def allEvenP (p : Nat) : Bool :=
  p % 32 == 0 && (p / 1024) % 32 == 0 && (p / 1048576) % 32 == 0 && (p / 1073741824) % 32 == 0

/-- Single-token decrement on pile size `s ∈ 1..7`. -/
def dec1 (st : St7) (s : Nat) : Option St7 :=
  match s with
  | 1 => if st.c1 ≥ 1 then some { st with c1 := st.c1 - 1 } else none
  | 2 => if st.c2 ≥ 1 then some { st with c1 := st.c1 + 1, c2 := st.c2 - 1 } else none
  | 3 => if st.c3 ≥ 1 then some { st with c2 := st.c2 + 1, c3 := st.c3 - 1 } else none
  | 4 => if st.c4 ≥ 1 then some { st with c3 := st.c3 + 1, c4 := st.c4 - 1 } else none
  | 5 => if st.c5 ≥ 1 then some { st with c4 := st.c4 + 1, c5 := st.c5 - 1 } else none
  | 6 => if st.c6 ≥ 1 then some { st with c5 := st.c5 + 1, c6 := st.c6 - 1 } else none
  | 7 => if st.c7 ≥ 1 then some { st with c6 := st.c6 + 1, c7 := st.c7 - 1 } else none
  | _ => none

/-- First component (`1..7`) of move index `m ∈ 0..34` via binary dispatch. -/
def moveA (m : Nat) : Nat :=
  if m < 17 then
    if m < 8 then
      if m < 4 then (if m < 2 then (if m < 1 then 1 else 2) else (if m < 3 then 3 else 4))
      else (if m < 6 then (if m < 5 then 5 else 6) else (if m < 7 then 7 else 1))
    else if m < 12 then
      if m < 10 then (if m < 9 then 2 else 3) else (if m < 11 then 4 else 5)
    else if m < 14 then (if m < 13 then 6 else 7)
    else (if m < 15 then 1 else (if m < 16 then 1 else 1))
  else if m < 26 then
    if m < 21 then
      if m < 19 then (if m < 18 then 1 else 1) else (if m < 20 then 1 else 2)
    else if m < 23 then (if m < 22 then 2 else 2)
    else (if m < 24 then 2 else (if m < 25 then 2 else 3))
  else if m < 30 then
    if m < 28 then (if m < 27 then 3 else 3) else (if m < 29 then 3 else 4)
  else if m < 32 then (if m < 31 then 4 else 4)
  else (if m < 33 then 5 else (if m < 34 then 5 else 6))

/-- Second component (`0` for 1-pile, or `1..7` for 2-pile) of move index `m ∈ 0..34`. -/
def moveB (m : Nat) : Nat :=
  if m < 17 then
    if m < 8 then
      if m < 4 then (if m < 2 then (if m < 1 then 0 else 0) else (if m < 3 then 0 else 0))
      else (if m < 6 then (if m < 5 then 0 else 0) else (if m < 7 then 0 else 1))
    else if m < 12 then
      if m < 10 then (if m < 9 then 2 else 3) else (if m < 11 then 4 else 5)
    else if m < 14 then (if m < 13 then 6 else 7)
    else (if m < 15 then 2 else (if m < 16 then 3 else 4))
  else if m < 26 then
    if m < 21 then
      if m < 19 then (if m < 18 then 5 else 6) else (if m < 20 then 7 else 3)
    else if m < 23 then (if m < 22 then 4 else 5)
    else (if m < 24 then 6 else (if m < 25 then 7 else 4))
  else if m < 30 then
    if m < 28 then (if m < 27 then 5 else 6) else (if m < 29 then 7 else 5)
  else if m < 32 then (if m < 31 then 6 else 7)
  else (if m < 33 then 6 else (if m < 34 then 7 else 7))

/-- Apply move `m ∈ 0..34` to a packed 35-bit state. -/
def applyM (p m : Nat) : Option Nat :=
  let st := unpack7 p
  match dec1 st (moveA m) with
  | none => none
  | some st1 =>
    let b := moveB m
    if b == 0 then some (pack7 st1)
    else match dec1 st1 b with
      | none => none
      | some st2 => some (pack7 st2)

/-- Balanced strategy tree storing `(packed_key, packed_replies)`. -/
inductive KT where
  | nil : KT
  | nd : Nat → Nat → KT → KT → KT

def KT.mem (x : Nat) : KT → Bool
  | .nil => false
  | .nd k _ l r =>
    if Nat.beq x k then true
    else if Nat.blt x k then l.mem x
    else r.mem x

def KT.all (P : Nat → Nat → Bool) : KT → Bool
  | .nil => true
  | .nd k reps l r => P k reps && l.all P && r.all P

theorem KT.mem_all (P : Nat → Nat → Bool) (t : KT) (h : t.all P = true)
    (x : Nat) (hm : t.mem x = true) : ∃ reps, P x reps = true := by
  induction t with
  | nil => simp [KT.mem] at hm
  | nd k reps l r ihl ihr =>
    simp only [KT.all, Bool.and_eq_true] at h
    rcases h with ⟨⟨hp, hl⟩, hr⟩
    simp only [KT.mem] at hm
    cases hbeq : Nat.beq x k
    · rw [hbeq] at hm
      cases hblt : Nat.blt x k
      · rw [hblt] at hm
        exact ihr hr hm
      · rw [hblt] at hm
        exact ihl hl hm
    · have hxk : x = k := Nat.eq_of_beq_eq_true hbeq
      subst hxk
      exact ⟨reps, hp⟩

def inW (kt : KT) (p : Nat) : Bool :=
  allEvenP p || kt.mem p

def checkMoves (kt : KT) (p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | m + 1, reps =>
    match applyM p (34 - m) with
    | none => checkMoves kt p m reps
    | some o =>
      let r := reps % 64
      if r < 35 then
        match applyM o r with
        | none => false
        | some q => inW kt q && checkMoves kt p m (reps / 64)
      else false

def checkNode (kt : KT) (k reps : Nat) : Bool :=
  checkMoves kt k 35 reps

theorem checkMoves_sound (kt : KT) (p : Nat) :
    ∀ k reps, checkMoves kt p k reps = true →
      ∀ m, m < k → ∀ o, applyM p (34 - m) = some o →
        ∃ r, r < 35 ∧ ∃ q, applyM o r = some q ∧ inW kt q = true := by
  intro k
  induction k with
  | zero => intro _ _ m hm; omega
  | succ k ih =>
    intro reps hchk m hm o ho
    simp only [checkMoves] at hchk
    by_cases hmk : m = k
    · subst hmk
      rw [ho] at hchk
      dsimp only at hchk
      by_cases hlt : reps % 64 < 35
      · simp only [hlt, if_true] at hchk
        cases hq : applyM o (reps % 64)
        · rw [hq] at hchk; simp at hchk
        · rw [hq] at hchk
          simp only [Bool.and_eq_true] at hchk
          exact ⟨reps % 64, hlt, _, hq, hchk.1⟩
      · simp only [hlt, if_false] at hchk
        contradiction
    · have hmlt : m < k := by omega
      cases hap : applyM p (34 - k) with
      | none =>
        rw [hap] at hchk
        exact ih reps hchk m hmlt o ho
      | some o' =>
        rw [hap] at hchk
        dsimp only at hchk
        by_cases hlt : reps % 64 < 35
        · simp only [hlt, if_true] at hchk
          cases hq : applyM o' (reps % 64)
          · rw [hq] at hchk; simp at hchk
          · rw [hq] at hchk
            simp only [Bool.and_eq_true] at hchk
            exact ih (reps / 64) hchk.2 m hmlt o ho
        · simp only [hlt, if_false] at hchk
          contradiction

theorem checkNode_sound (kt : KT) (p reps : Nat) (h : checkNode kt p reps = true)
    (m : Nat) (hm : m < 35) (o : Nat) (ho : applyM p m = some o) :
    ∃ r, r < 35 ∧ ∃ q, applyM o r = some q ∧ inW kt q = true := by
  have hm' : 34 - m < 35 := by omega
  have heq : 34 - (34 - m) = m := by omega
  rw [← heq] at ho
  exact checkMoves_sound kt p 35 reps h (34 - m) hm' o ho

/-! ### Relating `List.count`, `List.set`, `countsSt7`, and `dec1` -/

theorem count_le_length (p : List Nat) (k : Nat) : p.count k ≤ p.length := by
  induction p with
  | nil => simp
  | cons a as ih =>
    simp only [List.count_cons, List.length_cons]
    split <;> omega

theorem sum_counts_le_length_aux (p : List Nat) :
    p.count 1 + p.count 2 + p.count 3 + p.count 4 + p.count 5 + p.count 6 + p.count 7 ≤ p.length := by
  induction p with
  | nil => simp
  | cons a as ih =>
    simp only [List.count_cons, List.length_cons]
    by_cases h1 : a = 1 <;> by_cases h2 : a = 2 <;> by_cases h3 : a = 3 <;>
    by_cases h4 : a = 4 <;> by_cases h5 : a = 5 <;> by_cases h6 : a = 6 <;>
    by_cases h7 : a = 7 <;> simp_all <;> omega

theorem countsSt7_sum_le (p : List Nat) : (countsSt7 p).sum ≤ p.length :=
  sum_counts_le_length_aux p

theorem getElem_le_count (p : List Nat) (i : Nat) (hi : i < p.length) :
    1 ≤ p.count p[i] := by
  induction p generalizing i with
  | nil => cases hi
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.getElem_cons_succ, List.count_cons]
      have := ih k (Nat.lt_of_succ_lt_succ hi)
      omega

theorem exists_index_of_count_pos (p : List Nat) (a : Nat) (h : 1 ≤ p.count a) :
    ∃ (i : Nat) (hi : i < p.length), p[i]'hi = a := by
  induction p with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa; exact ⟨0, by simp, rfl⟩
    · simp only [List.count_cons, beq_false_of_ne hxa] at h
      rcases ih h with ⟨i, hi, hxi⟩
      exact ⟨i + 1, by simp; exact hi, hxi⟩

theorem count_set (p : List Nat) (i : Nat) (hi : i < p.length) (v k : Nat) :
    (p.set i v).count k =
      p.count k - (if p[i] == k then 1 else 0) + (if v == k then 1 else 0) := by
  induction p generalizing i with
  | nil => cases hi
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, List.count_cons]
      by_cases hak : a = k <;> by_cases hvk : v = k <;> simp_all <;> omega
    | succ m =>
      have hm : m < as.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.set_cons_succ, List.getElem_cons_succ, List.count_cons]
      have ihm := ih m hm
      have hge := getElem_le_count as m hm
      by_cases hask : as[m] = k <;> by_cases hak : a = k <;> by_cases hvk : v = k <;>
        simp_all <;> omega

theorem mem_set_le (p : List Nat) (i : Nat) (_hi : i < p.length) (v : Nat)
    (hv : v ≤ 7) (hp : ∀ x ∈ p, x ≤ 7) : ∀ x ∈ p.set i v, x ≤ 7 := by
  intro x hx
  rcases List.mem_iff_getElem.1 hx with ⟨k, hk, hkx⟩
  rw [← hkx]
  by_cases hik : i = k
  · subst hik
    rw [List.getElem_set_self hk]
    exact hv
  · have hkp : k < p.length := by simpa [List.length_set] using hk
    rw [List.getElem_set_ne hik hk]
    exact hp p[k] (List.getElem_mem hkp)

theorem St7.ext_eq {a b : St7}
    (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4)
    (h5 : a.c5 = b.c5) (h6 : a.c6 = b.c6) (h7 : a.c7 = b.c7) : a = b := by
  cases a; cases b; simp_all

theorem dec1_countsSt7 (p : List Nat) (i : Nat) (hi : i < p.length)
    (hp : ∀ x ∈ p, x ≤ 7) (hpos : 0 < p[i]) :
    dec1 (countsSt7 p) p[i] = some (countsSt7 (p.set i (p[i] - 1))) := by
  have hle : p[i] ≤ 7 := hp p[i] (List.getElem_mem hi)
  have hcnt : 1 ≤ p.count p[i] := getElem_le_count p i hi
  have hcs : ∀ k, (p.set i (p[i] - 1)).count k =
      p.count k - (if p[i] == k then 1 else 0) + (if p[i] - 1 == k then 1 else 0) :=
    fun k => count_set p i hi (p[i] - 1) k
  rcases (by omega : p[i] = 1 ∨ p[i] = 2 ∨ p[i] = 3 ∨ p[i] = 4 ∨ p[i] = 5 ∨ p[i] = 6 ∨ p[i] = 7) with
    h | h | h | h | h | h | h
  · rw [h]
    change (if (countsSt7 p).c1 ≥ 1 then some { countsSt7 p with c1 := (countsSt7 p).c1 - 1 } else none) = _
    rw [if_pos (by simp only [countsSt7]; exact h.symm ▸ hcnt)]
    congr 1; apply St7.ext_eq <;> · simp only [countsSt7]; rw [h] at hcs; rw [hcs]; simp <;> omega
  · rw [h]
    change (if (countsSt7 p).c2 ≥ 1 then some { countsSt7 p with c1 := (countsSt7 p).c1 + 1, c2 := (countsSt7 p).c2 - 1 } else none) = _
    rw [if_pos (by simp only [countsSt7]; exact h.symm ▸ hcnt)]
    congr 1; apply St7.ext_eq <;> · simp only [countsSt7]; rw [h] at hcs; rw [hcs]; simp <;> omega
  · rw [h]
    change (if (countsSt7 p).c3 ≥ 1 then some { countsSt7 p with c2 := (countsSt7 p).c2 + 1, c3 := (countsSt7 p).c3 - 1 } else none) = _
    rw [if_pos (by simp only [countsSt7]; exact h.symm ▸ hcnt)]
    congr 1; apply St7.ext_eq <;> · simp only [countsSt7]; rw [h] at hcs; rw [hcs]; simp <;> omega
  · rw [h]
    change (if (countsSt7 p).c4 ≥ 1 then some { countsSt7 p with c3 := (countsSt7 p).c3 + 1, c4 := (countsSt7 p).c4 - 1 } else none) = _
    rw [if_pos (by simp only [countsSt7]; exact h.symm ▸ hcnt)]
    congr 1; apply St7.ext_eq <;> · simp only [countsSt7]; rw [h] at hcs; rw [hcs]; simp <;> omega
  · rw [h]
    change (if (countsSt7 p).c5 ≥ 1 then some { countsSt7 p with c4 := (countsSt7 p).c4 + 1, c5 := (countsSt7 p).c5 - 1 } else none) = _
    rw [if_pos (by simp only [countsSt7]; exact h.symm ▸ hcnt)]
    congr 1; apply St7.ext_eq <;> · simp only [countsSt7]; rw [h] at hcs; rw [hcs]; simp <;> omega
  · rw [h]
    change (if (countsSt7 p).c6 ≥ 1 then some { countsSt7 p with c5 := (countsSt7 p).c5 + 1, c6 := (countsSt7 p).c6 - 1 } else none) = _
    rw [if_pos (by simp only [countsSt7]; exact h.symm ▸ hcnt)]
    congr 1; apply St7.ext_eq <;> · simp only [countsSt7]; rw [h] at hcs; rw [hcs]; simp <;> omega
  · rw [h]
    change (if (countsSt7 p).c7 ≥ 1 then some { countsSt7 p with c6 := (countsSt7 p).c6 + 1, c7 := (countsSt7 p).c7 - 1 } else none) = _
    rw [if_pos (by simp only [countsSt7]; exact h.symm ▸ hcnt)]
    congr 1; apply St7.ext_eq <;> · simp only [countsSt7]; rw [h] at hcs; rw [hcs]; simp <;> omega

theorem dec1_eq_some_iff (st : St7) (a : Nat) :
    (∃ st', dec1 st a = some st') ↔
      (a = 1 ∧ 1 ≤ st.c1) ∨ (a = 2 ∧ 1 ≤ st.c2) ∨ (a = 3 ∧ 1 ≤ st.c3) ∨
      (a = 4 ∧ 1 ≤ st.c4) ∨ (a = 5 ∧ 1 ≤ st.c5) ∨ (a = 6 ∧ 1 ≤ st.c6) ∨
      (a = 7 ∧ 1 ≤ st.c7) := by
  rcases a with _ | a; · simp [dec1]
  rcases a with _ | a; · simp only [dec1]; split <;> simp <;> omega
  rcases a with _ | a; · simp only [dec1]; split <;> simp <;> omega
  rcases a with _ | a; · simp only [dec1]; split <;> simp <;> omega
  rcases a with _ | a; · simp only [dec1]; split <;> simp <;> omega
  rcases a with _ | a; · simp only [dec1]; split <;> simp <;> omega
  rcases a with _ | a; · simp only [dec1]; split <;> simp <;> omega
  rcases a with _ | a; · simp only [dec1]; split <;> simp <;> omega
  simp [dec1]

/-! ### Bridging `moveA`/`moveB` and `Step` -/

theorem moveSpec_1 (a : Nat) (ha1 : 1 ≤ a) (ha7 : a ≤ 7) :
    ∃ m, m < 35 ∧ moveA m = a ∧ moveB m = 0 := by
  refine ⟨a - 1, by omega, ?_⟩
  rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7) with
    h | h | h | h | h | h | h <;> subst h <;> decide

theorem moveSpec_2 (a b : Nat) (ha1 : 1 ≤ a) (ha7 : a ≤ 7) (hb1 : 1 ≤ b) (hb7 : b ≤ 7) :
    ∃ m, m < 35 ∧ ((moveA m = a ∧ moveB m = b) ∨ (moveA m = b ∧ moveB m = a)) := by
  rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7) with
    ha | ha | ha | ha | ha | ha | ha <;>
  rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    hb | hb | hb | hb | hb | hb | hb <;>
  subst ha hb <;>
  · decide

theorem step_to_applyM {p q : List Nat} (hp7 : ∀ x ∈ p, x ≤ 7) (hplen : p.length ≤ 31)
    (hs : Step p q) :
    ∃ m, m < 35 ∧ applyM (counts7 p) m = some (counts7 q) ∧
      (∀ x ∈ q, x ≤ 7) ∧ q.length ≤ 31 := by
  have hsum : (countsSt7 p).sum ≤ 31 := Nat.le_trans (countsSt7_sum_le p) hplen
  have hunp : unpack7 (counts7 p) = countsSt7 p := by
    apply unpack7_pack7 <;> simp [St7.sum] at hsum <;> omega
  cases hs with
  | one i hi_lt hi_pos =>
    have hq7 : ∀ x ∈ p.set i (p[i] - 1), x ≤ 7 :=
      mem_set_le p i hi_lt (p[i] - 1) (by have := hp7 p[i] (List.getElem_mem hi_lt); omega) hp7
    have hqlen : (p.set i (p[i] - 1)).length ≤ 31 := by simp [List.length_set]; exact hplen
    have ha1 : 1 ≤ p[i] := hi_pos
    have ha7 : p[i] ≤ 7 := hp7 p[i] (List.getElem_mem hi_lt)
    rcases moveSpec_1 p[i] ha1 ha7 with ⟨m, hm, hmA, hmB⟩
    refine ⟨m, hm, ?_, hq7, hqlen⟩
    simp only [applyM, hunp, hmA, hmB]
    rw [dec1_countsSt7 p i hi_lt hp7 hi_pos]
    simp [counts7]
  | two i j hi_lt hj_lt hij hi_pos hj_pos =>
    let p1 := p.set i (p[i] - 1)
    have hp1_7 : ∀ x ∈ p1, x ≤ 7 :=
      mem_set_le p i hi_lt (p[i] - 1) (by have := hp7 p[i] (List.getElem_mem hi_lt); omega) hp7
    have hp1_len : p1.length ≤ 31 := by simp [p1, List.length_set]; exact hplen
    have hj1 : j < p1.length := by simp [p1, List.length_set]; exact hj_lt
    have hp1j : p1[j] = p[j] := List.getElem_set_ne hij hj1
    have hp1j_pos : 0 < p1[j] := by rw [hp1j]; exact hj_pos
    let q2 := p1.set j (p1[j] - 1)
    have hq_eq : (p.set i (p[i] - 1)).set j (p[j] - 1) = q2 := by simp [q2, p1, hp1j]
    have hq2_7 : ∀ x ∈ q2, x ≤ 7 :=
      mem_set_le p1 j hj1 (p1[j] - 1) (by have := hp1_7 p1[j] (List.getElem_mem hj1); omega) hp1_7
    have hq2_len : q2.length ≤ 31 := by simp [q2, p1, List.length_set]; exact hplen
    -- Also consider reversed order p2 := (p.set j _).set i _
    let p2 := p.set j (p[j] - 1)
    have hp2_7 : ∀ x ∈ p2, x ≤ 7 :=
      mem_set_le p j hj_lt (p[j] - 1) (by have := hp7 p[j] (List.getElem_mem hj_lt); omega) hp7
    have hi2 : i < p2.length := by simp [p2, List.length_set]; exact hi_lt
    have hp2i : p2[i] = p[i] := List.getElem_set_ne hij.symm hi2
    have hp2i_pos : 0 < p2[i] := by rw [hp2i]; exact hi_pos
    let q2' := p2.set i (p2[i] - 1)
    have hq_symm : q2 = q2' := by
      simp only [q2, q2', p1, p2, hp1j, hp2i]
      apply List.ext_getElem
      · simp [List.length_set]
      · intro k hk1 hk2
        by_cases hjk : j = k
        · subst hjk
          have hk1' : j < (p.set i (p[i] - 1)).length := by simp [List.length_set]; exact hj_lt
          have hk2' : j < (p.set j (p[j] - 1)).length := by simp [List.length_set]; exact hj_lt
          rw [List.getElem_set_self (by simpa [List.length_set] using hk1)]
          rw [List.getElem_set_ne hij (by simpa [List.length_set] using hk2)]
          rw [List.getElem_set_self hk2']
        · by_cases hik : i = k
          · subst hik
            have hk1' : i < (p.set i (p[i] - 1)).length := by simp [List.length_set]; exact hi_lt
            rw [List.getElem_set_ne (fun h => hij h.symm) hk1]
            rw [List.getElem_set_self hk1']
            rw [List.getElem_set_self (by simpa [List.length_set] using hk2)]
          · have hkp : k < p.length := by simpa [List.length_set] using hk1
            have hk1' : k < (p.set i (p[i] - 1)).length := by simp [List.length_set]; exact hkp
            have hk2' : k < (p.set j (p[j] - 1)).length := by simp [List.length_set]; exact hkp
            rw [List.getElem_set_ne hjk hk1, List.getElem_set_ne hik hk1',
                List.getElem_set_ne hik hk2, List.getElem_set_ne hjk hk2']
    have ha1 : 1 ≤ p[i] := hi_pos
    have ha7 : p[i] ≤ 7 := hp7 p[i] (List.getElem_mem hi_lt)
    have hb1 : 1 ≤ p[j] := hj_pos
    have hb7 : p[j] ≤ 7 := hp7 p[j] (List.getElem_mem hj_lt)
    rcases moveSpec_2 p[i] p[j] ha1 ha7 hb1 hb7 with ⟨m, hm, ⟨hmA, hmB⟩ | ⟨hmA, hmB⟩⟩
    · refine ⟨m, hm, ?_, by rw [hq_eq]; exact hq2_7, by rw [hq_eq]; exact hq2_len⟩
      rw [hq_eq]
      simp only [applyM, hunp, hmA, hmB]
      rw [dec1_countsSt7 p i hi_lt hp7 hi_pos]
      have hBne : (p[j] == 0) = false := beq_false_of_ne (by omega)
      simp only [hBne, Bool.false_eq_true, if_false]
      have hd2 := dec1_countsSt7 p1 j hj1 hp1_7 hp1j_pos
      rw [hp1j] at hd2
      rw [hd2]
      simp [counts7, q2, hp1j]
    · refine ⟨m, hm, ?_, by rw [hq_eq]; exact hq2_7, by rw [hq_eq]; exact hq2_len⟩
      rw [hq_eq, hq_symm]
      simp only [applyM, hunp, hmA, hmB]
      rw [dec1_countsSt7 p j hj_lt hp7 hj_pos]
      have hAne : (p[i] == 0) = false := beq_false_of_ne (by omega)
      simp only [hAne, Bool.false_eq_true, if_false]
      have hd2 := dec1_countsSt7 p2 i hi2 hp2_7 hp2i_pos
      rw [hp2i] at hd2
      rw [hd2]
      simp [counts7, q2', hp2i]

theorem applyM_to_step {p : List Nat} (hp7 : ∀ x ∈ p, x ≤ 7) (hplen : p.length ≤ 31)
    {m k' : Nat} (hm : m < 35) (hap : applyM (counts7 p) m = some k') :
    ∃ q, Step p q ∧ counts7 q = k' ∧ (∀ x ∈ q, x ≤ 7) ∧ q.length ≤ 31 := by
  have hsum : (countsSt7 p).sum ≤ 31 := Nat.le_trans (countsSt7_sum_le p) hplen
  have hunp : unpack7 (counts7 p) = countsSt7 p := by
    apply unpack7_pack7 <;> simp [St7.sum] at hsum <;> omega
  simp only [applyM, hunp] at hap
  cases hd1 : dec1 (countsSt7 p) (moveA m) with
  | none => rw [hd1] at hap; simp at hap
  | some st1 =>
    rw [hd1] at hap
    dsimp only at hap
    have hex1 : ∃ st', dec1 (countsSt7 p) (moveA m) = some st' := ⟨st1, hd1⟩
    rw [dec1_eq_some_iff] at hex1
    have ha_pos : 1 ≤ p.count (moveA m) ∧ 1 ≤ moveA m ∧ moveA m ≤ 7 := by
      rcases hex1 with ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩ <;>
        · rw [ha]; exact ⟨by simpa [countsSt7] using hc, by omega, by omega⟩
    rcases exists_index_of_count_pos p (moveA m) ha_pos.1 with ⟨i, hi_lt, hpi⟩
    have hpi_pos : p[i] > 0 := by omega
    have hdec1 : dec1 (countsSt7 p) (moveA m) = some (countsSt7 (p.set i (p[i] - 1))) := by
      rw [← hpi]
      exact dec1_countsSt7 p i hi_lt hp7 hpi_pos
    rw [hdec1] at hd1
    have hst1 : st1 = countsSt7 (p.set i (p[i] - 1)) := Option.some.inj hd1.symm
    subst hst1
    let p1 := p.set i (p[i] - 1)
    have hp1_7 : ∀ x ∈ p1, x ≤ 7 :=
      mem_set_le p i hi_lt (p[i] - 1) (by omega) hp7
    have hp1_len : p1.length ≤ 31 := by simp [p1, List.length_set]; exact hplen
    by_cases hb0 : moveB m = 0
    · simp [hb0] at hap
      subst hap
      exact ⟨p1, Step.one i hi_lt hpi_pos, rfl, hp1_7, hp1_len⟩
    · have hbf : (moveB m == 0) = false := beq_false_of_ne hb0
      simp only [hbf, Bool.false_eq_true, if_false] at hap
      cases hd2 : dec1 (countsSt7 p1) (moveB m) with
      | none => rw [hd2] at hap; simp at hap
      | some st2 =>
        rw [hd2] at hap
        have hk' : pack7 st2 = k' := Option.some.inj hap
        subst hk'
        have hex2 : ∃ st', dec1 (countsSt7 p1) (moveB m) = some st' := ⟨st2, hd2⟩
        rw [dec1_eq_some_iff] at hex2
        have hb_pos : 1 ≤ p1.count (moveB m) ∧ 1 ≤ moveB m ∧ moveB m ≤ 7 := by
          rcases hex2 with ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩ <;>
            · rw [hb]; exact ⟨by simpa [countsSt7] using hc, by omega, by omega⟩
        -- Crucial: pick index `j ≠ i` in `p` where `p[j] = moveB m`!
        -- Since `p1.count (moveB m) ≥ 1`, either `moveB m = moveA m - 1` or `moveB m ≠ moveA m - 1`?
        -- WAIT! What if `moveB m = moveA m - 1`? Notice in our move list `(a, b)`, `b = 0` or `a ≤ b`!
        have hab_le : moveA m ≤ moveB m := by
          have hbne : moveB m ≠ 0 := hb0
          have hm35 : m < 35 := hm
          rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
            m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨
            m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨
            m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34) with
            h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
            h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
            subst h <;> simp_all [moveA, moveB]
        -- Since `moveA m ≤ moveB m`, `p[i] - 1 < moveA m ≤ moveB m`, so `p1[i] ≠ moveB m`!
        have hp1i_ne : p1[i]'(by simp [p1, List.length_set]; exact hi_lt) ≠ moveB m := by
          have : p1[i]'(by simp [p1, List.length_set]; exact hi_lt) = p[i] - 1 :=
            List.getElem_set_self (by simp [List.length_set]; exact hi_lt)
          omega
        rcases exists_index_of_count_pos p1 (moveB m) hb_pos.1 with ⟨j, hj_lt, hp1j⟩
        have hij : i ≠ j := by
          intro h
          subst h
          exact hp1i_ne hp1j
        have hj_p : j < p.length := by simpa [p1, List.length_set] using hj_lt
        have hpj : p[j] = moveB m := by
          have : p1[j] = p[j] := List.getElem_set_ne hij hj_lt
          omega
        have hpj_pos : p[j] > 0 := by omega
        have hdec2 : dec1 (countsSt7 p1) (moveB m) = some (countsSt7 (p1.set j (p1[j] - 1))) := by
          rw [← hp1j]
          exact dec1_countsSt7 p1 j hj_lt hp1_7 (by rw [hp1j]; omega)
        rw [hdec2] at hd2
        have hst2 : st2 = countsSt7 (p1.set j (p1[j] - 1)) := Option.some.inj hd2.symm
        subst hst2
        have hq_eq : (p.set i (p[i] - 1)).set j (p[j] - 1) = p1.set j (p1[j] - 1) := by
          simp [p1, hp1j, hpj]
        refine ⟨(p.set i (p[i] - 1)).set j (p[j] - 1),
          Step.two i j hi_lt hj_p hij hpi_pos hpj_pos, ?_, ?_, ?_⟩
        · rw [hq_eq]; rfl
        · rw [hq_eq]; exact mem_set_le p1 j hj_lt (p1[j] - 1) (by omega) hp1_7
        · rw [hq_eq]; simp [p1, List.length_set]; exact hplen

theorem allEvenP_counts7 {p : List Nat} (hp7 : ∀ x ∈ p, x ≤ 7) (hplen : p.length ≤ 31)
    (heven : allEvenP (counts7 p) = true) : ∀ x ∈ p, x % 2 = 0 := by
  have hsum : (countsSt7 p).sum ≤ 31 := Nat.le_trans (countsSt7_sum_le p) hplen
  have hunp : unpack7 (counts7 p) = countsSt7 p := by
    apply unpack7_pack7 <;> simp [St7.sum] at hsum <;> omega
  simp only [allEvenP, Bool.and_eq_true, beq_iff_eq] at heven
  rcases heven with ⟨⟨⟨hc1, hc3⟩, hc5⟩, hc7⟩
  have h1 : p.count 1 = 0 := by
    have h := congrArg St7.c1 hunp; simp only [unpack7, countsSt7, counts7] at h; exact h.symm.trans hc1
  have h3 : p.count 3 = 0 := by
    have h := congrArg St7.c3 hunp; simp only [unpack7, countsSt7, counts7] at h; exact h.symm.trans hc3
  have h5 : p.count 5 = 0 := by
    have h := congrArg St7.c5 hunp; simp only [unpack7, countsSt7, counts7] at h; exact h.symm.trans hc5
  have h7 : p.count 7 = 0 := by
    have h := congrArg St7.c7 hunp; simp only [unpack7, countsSt7, counts7] at h; exact h.symm.trans hc7
  intro x hx
  have hx7 : x ≤ 7 := hp7 x hx
  have hcnt : 1 ≤ p.count x := by
    rcases List.mem_iff_getElem.1 hx with ⟨k, hk, hkx⟩
    rw [← hkx]; exact getElem_le_count p k hk
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) with
    h | h | h | h | h | h | h | h <;> subst h <;> omega

/-- Master certificate soundness theorem: if `kt.all (checkNode kt) = true`, then
    every position `p` with piles `≤ 7`, length `≤ 31`, and `inW kt (counts7 p) = true`
    is a P-position (`Lose p`). -/
theorem cert_lose_aux (kt : KT) (hkt : kt.all (checkNode kt) = true) :
    ∀ (t : Nat) (p : List Nat), totalTokens p ≤ t →
      (∀ x ∈ p, x ≤ 7) → p.length ≤ 31 → inW kt (counts7 p) = true → Lose p := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro p ht hp7 hplen hin
    simp only [inW, Bool.or_eq_true] at hin
    rcases hin with hev | hmem
    · exact allEven_lose p (allEvenP_counts7 hp7 hplen hev)
    · rcases KT.mem_all (checkNode kt) kt hkt (counts7 p) hmem with ⟨reps, hnode⟩
      apply Lose.all
      intro o hs
      rcases step_to_applyM hp7 hplen hs with ⟨m, hm35, ho_code, ho7, holen⟩
      rcases checkNode_sound kt (counts7 p) reps hnode m hm35 (counts7 o) ho_code with
        ⟨r, hr35, q_code, hq_code, hq_in⟩
      rcases applyM_to_step ho7 holen hr35 hq_code with ⟨q, hsoq, hq_c, hq7, hqlen⟩
      have hqt : totalTokens q < totalTokens p := by
        have h1 := hs.totalTokens_lt
        have h2 := hsoq.totalTokens_lt
        omega
      have hqlose : Lose q := by
        apply ih (totalTokens q) (by omega) q (Nat.le_refl _) hq7 hqlen
        rw [hq_c]; exact hq_in
      exact Win.step hsoq hqlose

theorem cert_lose (kt : KT) (hkt : kt.all (checkNode kt) = true)
    (p : List Nat) (hp7 : ∀ x ∈ p, x ≤ 7) (hplen : p.length ≤ 31)
    (hin : inW kt (counts7 p) = true) : Lose p :=
  cert_lose_aux kt hkt (totalTokens p) p (Nat.le_refl _) hp7 hplen hin

end OOOOOOB
