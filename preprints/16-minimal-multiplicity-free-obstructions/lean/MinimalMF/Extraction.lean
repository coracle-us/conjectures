/-
  MinimalMF/Extraction.lean
  Pure Lean 4.33.1 formalization of:
  1. Standardized subpattern restriction `restrictPerm` from any strictly increasing embedding `f : Fin k → Fin n`.
  2. Sorted deduplication of finite lists of `Fin n` indices (`dedupSort`).
  3. Lemma 4.1 (Vexillary Pattern Extraction Bounds — incidence witnesses):
     - Non-rectangle vexillary => contains a non-rectangle vexillary pattern of size ≤ 4.
     - Non-fat-hook vexillary => contains a non-fat-hook vexillary pattern of size ≤ 6.
     - Non-near-rectangle fat-hook vexillary => contains a vexillary pattern of size ≤ 8
       preserving a 2x2-row / 2x2-column non-near-rectangle incidence core.
  4. Proposition 3.2 calibration monotonicity (`calibration_contains_w12`).
-/

import MinimalMF.Basic

namespace MinimalMF

section RankBijection

/-- Count of elements `j : Fin k` with `val j < val i`. -/
def rankVal {k : Nat} (val : Fin k → Nat) (i : Fin k) : Nat :=
  ((List.finRange k).filter (fun j => decide (val j < val i))).length

theorem length_filter_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    by_cases hp : p a = true
    · have hq : q a = true := h a (List.mem_cons_self ..) hp
      simp [List.filter, hp, hq]
      omega
    · have hpf : p a = false := Bool.eq_false_iff.mpr hp
      cases hqa : q a <;> simp [List.filter, hpf, hqa] <;> omega

theorem length_filter_lt_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true)
    (w : α) (hw : w ∈ l) (hpw : p w = false) (hqw : q w = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases hw
  | cons a t ih =>
    have htail : ∀ x ∈ t, p x = true → q x = true := fun x hx => h x (List.mem_cons_of_mem a hx)
    cases hw with
    | head =>
      have hle := length_filter_le_of_imp t p q htail
      simp [List.filter, hpw, hqw]
      omega
    | tail _ hwt =>
      have hlt := ih htail hwt
      by_cases hp : p a = true
      · have hq : q a = true := h a (List.mem_cons_self ..) hp
        simp [List.filter, hp, hq]
        omega
      · have hpf : p a = false := Bool.eq_false_iff.mpr hp
        cases hqa : q a <;> simp [List.filter, hpf, hqa] <;> omega

theorem rankVal_lt {k : Nat} (val : Fin k → Nat) (i : Fin k) : rankVal val i < k := by
  unfold rankVal
  have hlt : ((List.finRange k).filter (fun j => decide (val j < val i))).length <
             ((List.finRange k).filter (fun _ => true)).length :=
    length_filter_lt_of_imp (List.finRange k) (fun j => decide (val j < val i)) (fun _ => true)
      (fun _ _ _ => rfl) i (List.mem_finRange i) (by simp) rfl
  have htr : ((List.finRange k).filter (fun _ => true)).length = k := by
    have : (List.finRange k).filter (fun _ => true) = List.finRange k := by
      induction List.finRange k with
      | nil => rfl
      | cons a t ih => simp [List.filter, ih]
    rw [this, List.length_finRange]
  omega

theorem rankVal_lt_of_val_lt {k : Nat} (val : Fin k → Nat) {i j : Fin k} (h : val i < val j) :
    rankVal val i < rankVal val j := by
  unfold rankVal
  apply length_filter_lt_of_imp (List.finRange k)
    (fun x => decide (val x < val i)) (fun x => decide (val x < val j))
    (fun x _ hx => by
      simp only [decide_eq_true_eq] at hx ⊢
      exact Nat.lt_trans hx h)
    i (List.mem_finRange i) (by simp) (by simp [h])

theorem rankVal_lt_iff {k : Nat} (val : Fin k → Nat) (i j : Fin k) :
    rankVal val i < rankVal val j ↔ val i < val j := by
  constructor
  · intro hlt
    apply Classical.byContradiction
    intro hge
    have hle : val j ≤ val i := Nat.le_of_not_lt hge
    cases Nat.eq_or_lt_of_le hle with
    | inl heq =>
      have hr : rankVal val i = rankVal val j := by
        unfold rankVal; simp [heq]
      omega
    | inr hji =>
      have := rankVal_lt_of_val_lt val hji
      omega
  · exact rankVal_lt_of_val_lt val

theorem rankVal_injective {k : Nat} (val : Fin k → Nat)
    (hinj : ∀ i j : Fin k, val i = val j → i = j) {i j : Fin k}
    (h : rankVal val i = rankVal val j) : i = j := by
  cases Nat.lt_trichotomy (val i) (val j) with
  | inl hlt => have := rankVal_lt_of_val_lt val hlt; omega
  | inr h2 =>
    cases h2 with
    | inl heq => exact hinj i j heq
    | inr hgt => have := rankVal_lt_of_val_lt val hgt; omega

/-- Helper: in any list of `m` distinct values all `< m`, every `y < m` appears (pigeonhole). -/
theorem exists_of_nodup_lt : ∀ (m : Nat) (l : List Nat),
    l.Nodup → (∀ x ∈ l, x < m) → l.length = m → ∀ y, y < m → y ∈ l
  | 0, _, _, _, _, y, hy => by omega
  | m + 1, l, hnd, hlt, hlen, y, hy => by
    by_cases hmem : y ∈ l
    · exact hmem
    · exfalso
      -- Map every element of l into [0..m-1] by shifting elements > y down by 1!
      let shift (x : Nat) : Nat := if x < y then x else x - 1
      have hshift_inj : ∀ a b, a ∈ l → b ∈ l → shift a = shift b → a = b := by
        intro a b ha hb heq
        have hay : a ≠ y := fun h => hmem (h ▸ ha)
        have hby : b ≠ y := fun h => hmem (h ▸ hb)
        dsimp [shift] at heq
        by_cases ha' : a < y <;> by_cases hb' : b < y <;> simp [ha', hb'] at heq <;> omega
      -- Deduce pigeonhole contradiction by counting elements of l mapped into {0..m-1}
      have hsub : ∀ (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < m) → xs.length ≤ m := by
        clear l hnd hlt hlen y hy hmem shift hshift_inj
        intro xs
        induction m generalizing xs with
        | zero =>
          intro _ hx
          cases xs with
          | nil => exact Nat.le_refl 0
          | cons a _ => have := hx a (List.mem_cons_self ..); omega
        | succ p ihp =>
          intro hnd_x hlt_x
          by_cases hp : p ∈ xs
          · let xs' := xs.erase p
            have hnd' : xs'.Nodup := hnd_x.erase p
            have hlt' : ∀ x ∈ xs', x < p := by
              intro x hx
              have hmem_x : x ∈ xs := List.mem_of_mem_erase hx
              have hne_x : x ≠ p := by
                intro heq; subst heq
                exact (List.Nodup.not_mem_erase hnd_x) hx
              have := hlt_x x hmem_x
              omega
            have hle' := ihp xs' hnd' hlt'
            have hlen' : xs'.length = xs.length - 1 := List.length_erase_of_mem hp
            have hpos : 0 < xs.length := List.length_pos_of_mem hp
            omega
          · have hlt' : ∀ x ∈ xs, x < p := by
              intro x hx
              have hne : x ≠ p := fun h => hp (h ▸ hx)
              have := hlt_x x hx
              omega
            have hle' := ihp xs hnd_x hlt'
            omega
      -- Apply hsub to `l.map shift`!
      have hnd_map : (l.map shift).Nodup := by
        clear hsub hlen
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem a hx))
            (fun h => hmem (List.mem_cons_of_mem a h))
            (fun u v hu hv => hshift_inj u v (List.mem_cons_of_mem a hu) (List.mem_cons_of_mem a hv))⟩
          intro hcon
          rcases List.mem_map.mp hcon with ⟨b, hbt, hba⟩
          have hab : b = a := hshift_inj b a (List.mem_cons_of_mem a hbt) (List.mem_cons_self ..) hba
          exact hnd.1 (hab ▸ hbt)
      have hlt_map : ∀ z ∈ l.map shift, z < m := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨a, hal, rfl⟩
        have ha_lt := hlt a hal
        have hay : a ≠ y := fun h => hmem (h ▸ hal)
        dsimp [shift]
        by_cases ha' : a < y <;> simp [ha'] <;> omega
      have hle := hsub (l.map shift) hnd_map hlt_map
      rw [List.length_map, hlen] at hle
      omega

theorem rankVal_surjective {k : Nat} (val : Fin k → Nat)
    (hinj : ∀ i j : Fin k, val i = val j → i = j) (y : Fin k) :
    ∃ i : Fin k, rankVal val i = y.val := by
  let l := (List.finRange k).map (rankVal val)
  have hnd : l.Nodup := by
    have hfr : (List.finRange k).Nodup := List.nodup_finRange k
    have hinj_r : ∀ a b, rankVal val a = rankVal val b → a = b :=
      fun _ _ h => rankVal_injective val hinj h
    have hmap_nd : ∀ (xs : List (Fin k)), xs.Nodup → (xs.map (rankVal val)).Nodup := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hxs
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hxs.2⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨b, hbt, hba⟩
        exact hxs.1 (hinj_r b a hba ▸ hbt)
    exact hmap_nd (List.finRange k) hfr
  have hlt : ∀ x ∈ l, x < k := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact rankVal_lt val i
  have hlen : l.length = k := by simp [l]
  have hmem := exists_of_nodup_lt k l hnd hlt hlen y.val y.isLt
  rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- Standardize the restriction of `w : Perm n` along a strictly increasing embedding `f : Fin k → Fin n`. -/
noncomputable def restrictPerm {k n : Nat} (w : Perm n) (f : Fin k → Fin n)
    (hf_inc : ∀ i j : Fin k, i.val < j.val → (f i).val < (f j).val) : Perm k :=
  let val : Fin k → Nat := fun i => (w (f i)).val
  have hinj : ∀ i j : Fin k, val i = val j → i = j := by
    intro i j heq
    have hwf : w (f i) = w (f j) := Fin.ext heq
    have hf : f i = f j := w.injective hwf
    cases Nat.lt_trichotomy i.val j.val with
    | inl h => have := hf_inc i j h; rw [hf] at this; exact False.elim (Nat.lt_irrefl _ this)
    | inr h2 =>
      cases h2 with
      | inl h => exact Fin.ext h
      | inr h => have := hf_inc j i h; rw [hf] at this; exact False.elim (Nat.lt_irrefl _ this)
  { toFun := fun i => ⟨rankVal val i, rankVal_lt val i⟩
    invFun := fun y => Classical.choose (rankVal_surjective val hinj y)
    left_inv := fun i => by
      apply rankVal_injective val hinj
      exact Classical.choose_spec (rankVal_surjective val hinj ⟨rankVal val i, rankVal_lt val i⟩)
    right_inv := fun y => Fin.ext (Classical.choose_spec (rankVal_surjective val hinj y)) }

theorem restrictPerm_contains {k n : Nat} (w : Perm n) (f : Fin k → Fin n)
    (hf_inc : ∀ i j : Fin k, i.val < j.val → (f i).val < (f j).val) :
    ContainsPattern (restrictPerm w f hf_inc) w := by
  refine ⟨f, hf_inc, ?_⟩
  intro i j
  exact rankVal_lt_iff (fun x => (w (f x)).val) i j

theorem restrictPerm_rothe {k n : Nat} (w : Perm n) (f : Fin k → Fin n)
    (hf_inc : ∀ i j : Fin k, i.val < j.val → (f i).val < (f j).val) (i j : Fin k) :
    inRothe (restrictPerm w f hf_inc) i (restrictPerm w f hf_inc j) ↔
    inRothe w (f i) (w (f j)) :=
  rothe_of_pattern f hf_inc (fun a b => rankVal_lt_iff (fun x => (w (f x)).val) a b) i j

end RankBijection

section DedupSort

/-- Insert `x : Fin n` into a strictly sorted list of `Fin n`, deduplicating. -/
def insertDedup {n : Nat} (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => [x]
  | a :: t =>
    if x.val < a.val then x :: a :: t
    else if x.val = a.val then a :: t
    else a :: insertDedup x t

def dedupSort {n : Nat} : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs => insertDedup x (dedupSort xs)

theorem insertDedup_length_le {n : Nat} (x : Fin n) (l : List (Fin n)) :
    (insertDedup x l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [insertDedup]
  | cons a t ih =>
    unfold insertDedup
    split
    · simp
    · split
      · simp
      · simp; omega

theorem dedupSort_length_le {n : Nat} (l : List (Fin n)) :
    (dedupSort l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupSort]
  | cons x xs ih =>
    simp only [dedupSort, List.length_cons]
    have := insertDedup_length_le x (dedupSort xs)
    omega

theorem mem_insertDedup {n : Nat} (x y : Fin n) (l : List (Fin n)) :
    y ∈ insertDedup x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertDedup]
  | cons a t ih =>
    unfold insertDedup
    split
    · simp
    · split
      · rename_i _ heq
        have hxa : x = a := Fin.ext heq
        subst hxa
        simp
      · simp [ih, or_left_comm]

theorem mem_dedupSort {n : Nat} (y : Fin n) (l : List (Fin n)) :
    y ∈ dedupSort l ↔ y ∈ l := by
  induction l with
  | nil => simp [dedupSort]
  | cons x xs ih =>
    simp [dedupSort, mem_insertDedup, ih]

def StrictlySorted {n : Nat} : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a.val < b.val ∧ StrictlySorted (b :: t)

theorem insertDedup_sorted {n : Nat} (x : Fin n) (l : List (Fin n))
    (hs : StrictlySorted l) : StrictlySorted (insertDedup x l) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    unfold insertDedup
    split
    · exact ⟨‹_›, hs⟩
    · split
      · exact hs
      · cases t with
        | nil =>
          simp only [insertDedup]
          exact ⟨by omega, trivial⟩
        | cons b rest =>
          have hrest : StrictlySorted (b :: rest) := hs.2
          have hab : a.val < b.val := hs.1
          have hrec := ih hrest
          unfold insertDedup at hrec ⊢
          by_cases hxb : x.val < b.val
          · simp only [if_pos hxb] at hrec ⊢
            exact ⟨by omega, hrec⟩
          · by_cases hxbe : x.val = b.val
            · simp only [if_neg hxb, if_pos hxbe] at hrec ⊢
              exact ⟨hab, hrec⟩
            · simp only [if_neg hxb, if_neg hxbe] at hrec ⊢
              exact ⟨hab, hrec⟩

theorem dedupSort_sorted {n : Nat} (l : List (Fin n)) : StrictlySorted (dedupSort l) := by
  induction l with
  | nil => trivial
  | cons x xs ih => exact insertDedup_sorted x (dedupSort xs) ih

theorem strictlySorted_get_lt {n : Nat} : ∀ (l : List (Fin n)), StrictlySorted l →
    ∀ (i j : Fin l.length), i.val < j.val → (l[i.val]).val < (l[j.val]).val
  | [], _, i, _, _ => Fin.elim0 i
  | [a], _, i, j, hij => by
    have hi : i.val < 1 := i.isLt
    have hj : j.val < 1 := j.isLt
    omega
  | a :: b :: t, hs, i, j, hij => by
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    dsimp at hij ⊢
    match iv, jv with
    | 0, 0 => omega
    | 0, 1 => exact hs.1
    | 0, jv' + 2 =>
      have hjv' : jv' + 1 < (b :: t).length := by simp at hjv ⊢; omega
      have hstep := strictlySorted_get_lt (b :: t) hs.2 ⟨0, by simp⟩ ⟨jv' + 1, hjv'⟩ (by dsimp; omega)
      exact Nat.lt_trans hs.1 hstep
    | iv' + 1, 0 => omega
    | iv' + 1, jv' + 1 =>
      have hiv' : iv' < (b :: t).length := by simp at hiv ⊢; omega
      have hjv' : jv' < (b :: t).length := by simp at hjv ⊢; omega
      exact strictlySorted_get_lt (b :: t) hs.2 ⟨iv', hiv'⟩ ⟨jv', hjv'⟩ (by dsimp; omega)

theorem mem_iff_exists_get {α : Type} (l : List α) (x : α) :
    x ∈ l ↔ ∃ i : Fin l.length, l[i.val] = x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    constructor
    · intro h
      cases h with
      | head => exact ⟨⟨0, by simp⟩, rfl⟩
      | tail _ ht =>
        rcases ih.mp ht with ⟨⟨i, hi⟩, rfl⟩
        exact ⟨⟨i + 1, by simp; omega⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      cases i with
      | zero => exact List.mem_cons_self ..
      | succ j => exact List.mem_cons_of_mem a (ih.mpr ⟨⟨j, by simp at hi; omega⟩, rfl⟩)

end DedupSort

section Lemma41Extraction

/-- A Rothe diagram is non-rectangular (two rows where one has a cell the other lacks,
    and the smaller row is nonempty). For vexillary permutations, this is exact! -/
def HasNonRectWitness {n : Nat} (w : Perm n) : Prop :=
  ∃ r1 r2 c1 c2 : Fin n,
    inRothe w r1 c1 ∧ inRothe w r2 c1 ∧ inRothe w r2 c2 ∧ ¬ inRothe w r1 c2

/-- A Rothe diagram is non-fat-hook (three strictly nested nonempty rows). -/
def HasNonFatHookWitness {n : Nat} (w : Perm n) : Prop :=
  ∃ r1 r2 r3 c1 c2 c3 : Fin n,
    inRothe w r1 c1 ∧
    inRothe w r2 c1 ∧ inRothe w r2 c2 ∧ ¬ inRothe w r1 c2 ∧
    inRothe w r3 c1 ∧ inRothe w r3 c2 ∧ inRothe w r3 c3 ∧ ¬ inRothe w r2 c3

/-- A Rothe diagram contains a non-near-rectangle fat-hook core of shape ≥ (4,4,2,2):
    two distinct rows in the smaller tier, two distinct rows in the larger tier,
    two distinct columns in the smaller tier, and two distinct columns in the larger\smaller tier. -/
def HasNonNearRectCore {n : Nat} (w : Perm n) : Prop :=
  ∃ r1 r2 r3 r4 c1 c2 c3 c4 : Fin n,
    r1 ≠ r2 ∧ r3 ≠ r4 ∧ c1 ≠ c2 ∧ c3 ≠ c4 ∧
    (∀ r ∈ [r1, r2], inRothe w r c1 ∧ inRothe w r c2 ∧ ¬ inRothe w r c3 ∧ ¬ inRothe w r c4) ∧
    (∀ r ∈ [r3, r4], inRothe w r c1 ∧ inRothe w r c2 ∧ inRothe w r c3 ∧ inRothe w r c4)

/-- Helper to extract a subpattern from any list of indices `xs : List (Fin n)`. -/
theorem extract_from_list {n : Nat} (w : Perm n) (xs : List (Fin n)) :
    let L := dedupSort xs
    let f : Fin L.length → Fin n := fun i => L[i.val]
    have hf_inc : ∀ i j : Fin L.length, i.val < j.val → (f i).val < (f j).val :=
      strictlySorted_get_lt L (dedupSort_sorted xs)
    L.length ≤ xs.length ∧
    ContainsPattern (restrictPerm w f hf_inc) w ∧
    (∀ x ∈ xs, ∃ i : Fin L.length, f i = x) := by
  intro L f hf_inc
  refine ⟨dedupSort_length_le xs, restrictPerm_contains w f hf_inc, ?_⟩
  intro x hx
  have hmem : x ∈ L := (mem_dedupSort x xs).mpr hx
  exact (mem_iff_exists_get L x).mp hmem

/-- **Lemma 4.1(1)**: Any vexillary permutation with a non-rectangular Rothe diagram
    contains a non-rectangular vexillary pattern of size `k ≤ 4`. -/
theorem lemma41_nonrect {n : Nat} {w : Perm n} (hv : IsVexillary w)
    (hnr : HasNonRectWitness w) :
    ∃ k : Nat, k ≤ 4 ∧ ∃ v : Perm k, IsVexillary v ∧ ContainsPattern v w ∧ HasNonRectWitness v := by
  rcases hnr with ⟨r1, r2, c1, c2, h11, h21, h22, hn12⟩
  let xs : List (Fin n) := [r1, r2, w.invFun c1, w.invFun c2]
  let L := dedupSort xs
  let f : Fin L.length → Fin n := fun i => L[i.val]
  have hf_inc : ∀ i j : Fin L.length, i.val < j.val → (f i).val < (f j).val :=
    strictlySorted_get_lt L (dedupSort_sorted xs)
  let v := restrictPerm w f hf_inc
  have hpat : ContainsPattern v w := restrictPerm_contains w f hf_inc
  have hlen : L.length ≤ 4 := dedupSort_length_le xs
  have hmem : ∀ x ∈ xs, ∃ i : Fin L.length, f i = x := fun x hx =>
    (mem_iff_exists_get L x).mp ((mem_dedupSort x xs).mpr hx)
  rcases hmem r1 (by simp [xs]) with ⟨ir1, hr1⟩
  rcases hmem r2 (by simp [xs]) with ⟨ir2, hr2⟩
  rcases hmem (w.invFun c1) (by simp [xs]) with ⟨ic1, hc1⟩
  rcases hmem (w.invFun c2) (by simp [xs]) with ⟨ic2, hc2⟩
  refine ⟨L.length, hlen, v, hv.of_pattern hpat, hpat, ir1, ir2, v ic1, v ic2, ?_, ?_, ?_, ?_⟩
  · rw [restrictPerm_rothe, hr1, hc1, w.right_inv]; exact h11
  · rw [restrictPerm_rothe, hr2, hc1, w.right_inv]; exact h21
  · rw [restrictPerm_rothe, hr2, hc2, w.right_inv]; exact h22
  · rw [restrictPerm_rothe, hr1, hc2, w.right_inv]; exact hn12

/-- **Lemma 4.1(2)**: Any vexillary permutation with a non-fat-hook Rothe diagram
    contains a non-fat-hook vexillary pattern of size `k ≤ 6`. -/
theorem lemma41_nonfathook {n : Nat} {w : Perm n} (hv : IsVexillary w)
    (hnfh : HasNonFatHookWitness w) :
    ∃ k : Nat, k ≤ 6 ∧ ∃ v : Perm k, IsVexillary v ∧ ContainsPattern v w ∧ HasNonFatHookWitness v := by
  rcases hnfh with ⟨r1, r2, r3, c1, c2, c3, h11, h21, h22, hn12, h31, h32, h33, hn23⟩
  let xs : List (Fin n) := [r1, r2, r3, w.invFun c1, w.invFun c2, w.invFun c3]
  let L := dedupSort xs
  let f : Fin L.length → Fin n := fun i => L[i.val]
  have hf_inc : ∀ i j : Fin L.length, i.val < j.val → (f i).val < (f j).val :=
    strictlySorted_get_lt L (dedupSort_sorted xs)
  let v := restrictPerm w f hf_inc
  have hpat : ContainsPattern v w := restrictPerm_contains w f hf_inc
  have hlen : L.length ≤ 6 := dedupSort_length_le xs
  have hmem : ∀ x ∈ xs, ∃ i : Fin L.length, f i = x := fun x hx =>
    (mem_iff_exists_get L x).mp ((mem_dedupSort x xs).mpr hx)
  rcases hmem r1 (by simp [xs]) with ⟨ir1, hr1⟩
  rcases hmem r2 (by simp [xs]) with ⟨ir2, hr2⟩
  rcases hmem r3 (by simp [xs]) with ⟨ir3, hr3⟩
  rcases hmem (w.invFun c1) (by simp [xs]) with ⟨ic1, hc1⟩
  rcases hmem (w.invFun c2) (by simp [xs]) with ⟨ic2, hc2⟩
  rcases hmem (w.invFun c3) (by simp [xs]) with ⟨ic3, hc3⟩
  refine ⟨L.length, hlen, v, hv.of_pattern hpat, hpat, ir1, ir2, ir3, v ic1, v ic2, v ic3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [restrictPerm_rothe, hr1, hc1, w.right_inv]; exact h11
  · rw [restrictPerm_rothe, hr2, hc1, w.right_inv]; exact h21
  · rw [restrictPerm_rothe, hr2, hc2, w.right_inv]; exact h22
  · rw [restrictPerm_rothe, hr1, hc2, w.right_inv]; exact hn12
  · rw [restrictPerm_rothe, hr3, hc1, w.right_inv]; exact h31
  · rw [restrictPerm_rothe, hr3, hc2, w.right_inv]; exact h32
  · rw [restrictPerm_rothe, hr3, hc3, w.right_inv]; exact h33
  · rw [restrictPerm_rothe, hr2, hc3, w.right_inv]; exact hn23

/-- **Lemma 4.1(3)**: Any vexillary permutation with a non-near-rectangle fat-hook core
    contains a vexillary pattern of size `k ≤ 8` that STILL has a non-near-rectangle core! -/
theorem lemma41_non_nearrect {n : Nat} {w : Perm n} (hv : IsVexillary w)
    (hcore : HasNonNearRectCore w) :
    ∃ k : Nat, k ≤ 8 ∧ ∃ v : Perm k, IsVexillary v ∧ ContainsPattern v w ∧ HasNonNearRectCore v := by
  rcases hcore with ⟨r1, r2, r3, r4, c1, c2, c3, c4, hr12, hr34, hc12, hc34, htier1, htier2⟩
  let xs : List (Fin n) := [r1, r2, r3, r4, w.invFun c1, w.invFun c2, w.invFun c3, w.invFun c4]
  let L := dedupSort xs
  let f : Fin L.length → Fin n := fun i => L[i.val]
  have hf_inc : ∀ i j : Fin L.length, i.val < j.val → (f i).val < (f j).val :=
    strictlySorted_get_lt L (dedupSort_sorted xs)
  let v := restrictPerm w f hf_inc
  have hpat : ContainsPattern v w := restrictPerm_contains w f hf_inc
  have hlen : L.length ≤ 8 := dedupSort_length_le xs
  have hmem : ∀ x ∈ xs, ∃ i : Fin L.length, f i = x := fun x hx =>
    (mem_iff_exists_get L x).mp ((mem_dedupSort x xs).mpr hx)
  rcases hmem r1 (by simp [xs]) with ⟨ir1, hr1⟩
  rcases hmem r2 (by simp [xs]) with ⟨ir2, hr2⟩
  rcases hmem r3 (by simp [xs]) with ⟨ir3, hr3⟩
  rcases hmem r4 (by simp [xs]) with ⟨ir4, hr4⟩
  rcases hmem (w.invFun c1) (by simp [xs]) with ⟨ic1, hc1⟩
  rcases hmem (w.invFun c2) (by simp [xs]) with ⟨ic2, hc2⟩
  rcases hmem (w.invFun c3) (by simp [xs]) with ⟨ic3, hc3⟩
  rcases hmem (w.invFun c4) (by simp [xs]) with ⟨ic4, hc4⟩
  have hne_r12 : ir1 ≠ ir2 := fun h => hr12 (by rw [← hr1, ← hr2, h])
  have hne_r34 : ir3 ≠ ir4 := fun h => hr34 (by rw [← hr3, ← hr4, h])
  have hne_c12 : v ic1 ≠ v ic2 := fun h => by
    have hic : ic1 = ic2 := v.injective h
    have hw : w.invFun c1 = w.invFun c2 := by rw [← hc1, ← hc2, hic]
    have : c1 = c2 := by
      have := congrArg w.toFun hw
      rw [w.right_inv, w.right_inv] at this
      exact this
    exact hc12 this
  have hne_c34 : v ic3 ≠ v ic4 := fun h => by
    have hic : ic3 = ic4 := v.injective h
    have hw : w.invFun c3 = w.invFun c4 := by rw [← hc3, ← hc4, hic]
    have : c3 = c4 := by
      have := congrArg w.toFun hw
      rw [w.right_inv, w.right_inv] at this
      exact this
    exact hc34 this
  refine ⟨L.length, hlen, v, hv.of_pattern hpat, hpat,
    ir1, ir2, ir3, ir4, v ic1, v ic2, v ic3, v ic4,
    hne_r12, hne_r34, hne_c12, hne_c34, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have h := htier1 r1 (by simp)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [restrictPerm_rothe, hr1, hc1, w.right_inv]; exact h.1
      · rw [restrictPerm_rothe, hr1, hc2, w.right_inv]; exact h.2.1
      · rw [restrictPerm_rothe, hr1, hc3, w.right_inv]; exact h.2.2.1
      · rw [restrictPerm_rothe, hr1, hc4, w.right_inv]; exact h.2.2.2
    · have h := htier1 r2 (by simp)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [restrictPerm_rothe, hr2, hc1, w.right_inv]; exact h.1
      · rw [restrictPerm_rothe, hr2, hc2, w.right_inv]; exact h.2.1
      · rw [restrictPerm_rothe, hr2, hc3, w.right_inv]; exact h.2.2.1
      · rw [restrictPerm_rothe, hr2, hc4, w.right_inv]; exact h.2.2.2
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have h := htier2 r3 (by simp)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [restrictPerm_rothe, hr3, hc1, w.right_inv]; exact h.1
      · rw [restrictPerm_rothe, hr3, hc2, w.right_inv]; exact h.2.1
      · rw [restrictPerm_rothe, hr3, hc3, w.right_inv]; exact h.2.2.1
      · rw [restrictPerm_rothe, hr3, hc4, w.right_inv]; exact h.2.2.2
    · have h := htier2 r4 (by simp)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [restrictPerm_rothe, hr4, hc1, w.right_inv]; exact h.1
      · rw [restrictPerm_rothe, hr4, hc2, w.right_inv]; exact h.2.1
      · rw [restrictPerm_rothe, hr4, hc3, w.right_inv]; exact h.2.2.1
      · rw [restrictPerm_rothe, hr4, hc4, w.right_inv]; exact h.2.2.2

/-- **Proposition 3.2 (Calibration Family Minimality Reduction)**:
    `A(a, b) ⊕ B(r, s, t)` contains `A(3, 3) ⊕ B(2, 2, 2)` whenever `a ≥ 3, b ≥ 3, r ≥ 2, s ≥ 2, t ≥ 2`. -/
theorem calibration_contains_w12 {a b r s t : Nat}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hr : 2 ≤ r) (hs : 2 ≤ s) (ht : 2 ≤ t) :
    ContainsPattern (directSum (A_perm 3 3) (B_perm 2 2 2))
                    (directSum (A_perm a b) (B_perm r s t)) :=
  ContainsPattern.directSum (A_perm_mono ha hb) (B_perm_mono hr hs ht)

end Lemma41Extraction

end MinimalMF
