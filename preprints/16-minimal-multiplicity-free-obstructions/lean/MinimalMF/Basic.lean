/-
  MinimalMF/Basic.lean
  Pure Lean 4.33.1 formalization (zero Mathlib, zero axioms) of permutations,
  Rothe diagrams, vexillary/dominant/321-avoiding predicates, pattern containment,
  Lemma 3.1 (Rothe diagram deletion & vexillary row-nestedness),
  Proposition 3.2 (Phase 1 calibration family A(a,b) (+) B(r,s,t)), and
  the key decomposable reduction lemma (non-vexillary summand => contains 214365).
-/

namespace MinimalMF

/-- A permutation of `Fin n` represented as an explicit bijection. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

instance : CoeFun (Perm n) (fun _ => Fin n → Fin n) := ⟨Perm.toFun⟩

@[ext]
theorem Perm.ext {n : Nat} {u v : Perm n} (h : ∀ x, u x = v x) : u = v := by
  cases u with
  | mk f fi fl fr =>
    cases v with
    | mk g gi gl gr =>
      have hfg : f = g := funext h
      subst hfg
      have hinv : fi = gi := funext fun y => by
        have := congrArg fi (gr y)
        rw [fl] at this
        exact this.symm
      subst hinv
      rfl

theorem Perm.injective {n : Nat} (w : Perm n) {x y : Fin n} (h : w x = w y) : x = y := by
  have := congrArg w.invFun h
  rw [w.left_inv, w.left_inv] at this
  exact this

def Perm.symm {n : Nat} (w : Perm n) : Perm n where
  toFun := w.invFun
  invFun := w.toFun
  left_inv := w.right_inv
  right_inv := w.left_inv

/-- Rothe diagram `D(w) = {(i, c) : i < w⁻¹(c) ∧ c < w(i)}`. -/
def inRothe {n : Nat} (w : Perm n) (i c : Fin n) : Prop :=
  i.val < (w.invFun c).val ∧ c.val < (w i).val

instance {n : Nat} (w : Perm n) (i c : Fin n) : Decidable (inRothe w i c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Rows of `D(w)` are totally ordered by inclusion. -/
def RowsNested {n : Nat} (w : Perm n) : Prop :=
  ∀ i j : Fin n,
    (∀ c, inRothe w i c → inRothe w j c) ∨ (∀ c, inRothe w j c → inRothe w i c)

/-- Vexillary (2143-avoiding) permutation. -/
def IsVexillary {n : Nat} (w : Perm n) : Prop :=
  ∀ i j k l : Fin n,
    i.val < j.val → j.val < k.val → k.val < l.val →
    ¬ ((w j).val < (w i).val ∧ (w i).val < (w l).val ∧ (w l).val < (w k).val)

/-- Dominant (132-avoiding) permutation. -/
def IsDominant {n : Nat} (w : Perm n) : Prop :=
  ∀ i j k : Fin n,
    i.val < j.val → j.val < k.val →
    ¬ ((w i).val < (w k).val ∧ (w k).val < (w j).val)

/-- 321-avoiding permutation. -/
def Is321Avoiding {n : Nat} (w : Perm n) : Prop :=
  ∀ i j k : Fin n,
    i.val < j.val → j.val < k.val →
    ¬ ((w k).val < (w j).val ∧ (w j).val < (w i).val)

/-- Pattern containment `v ≤ w`. -/
def ContainsPattern {k n : Nat} (v : Perm k) (w : Perm n) : Prop :=
  ∃ f : Fin k → Fin n,
    (∀ i j : Fin k, i.val < j.val → (f i).val < (f j).val) ∧
    (∀ i j : Fin k, (v i).val < (v j).val ↔ (w (f i)).val < (w (f j)).val)

theorem ContainsPattern.trans {a b c : Nat} {u : Perm a} {v : Perm b} {w : Perm c}
    (h1 : ContainsPattern u v) (h2 : ContainsPattern v w) : ContainsPattern u w := by
  rcases h1 with ⟨f, hf_inc, hf_ord⟩
  rcases h2 with ⟨g, hg_inc, hg_ord⟩
  refine ⟨fun i => g (f i), ?_, ?_⟩
  · intro i j hij; exact hg_inc _ _ (hf_inc _ _ hij)
  · intro i j; exact (hf_ord i j).trans (hg_ord (f i) (f j))

theorem ContainsPattern.refl {n : Nat} (w : Perm n) : ContainsPattern w w :=
  ⟨id, fun _ _ h => h, fun _ _ => Iff.rfl⟩

theorem IsDominant.isVexillary {n : Nat} {w : Perm n} (hd : IsDominant w) : IsVexillary w := by
  intro i j k l _ hjk hkl ⟨hji, hil, hlk⟩
  exact hd j k l hjk hkl ⟨Nat.lt_trans hji hil, hlk⟩

theorem IsVexillary.of_pattern {k n : Nat} {v : Perm k} {w : Perm n}
    (hw : IsVexillary w) (h : ContainsPattern v w) : IsVexillary v := by
  rcases h with ⟨f, hf_inc, hf_ord⟩
  intro i j r l hij hjr hrl ⟨hji, hil, hlr⟩
  exact hw (f i) (f j) (f r) (f l)
    (hf_inc _ _ hij) (hf_inc _ _ hjr) (hf_inc _ _ hrl)
    ⟨(hf_ord _ _).mp hji, (hf_ord _ _).mp hil, (hf_ord _ _).mp hlr⟩

theorem Is321Avoiding.of_pattern {k n : Nat} {v : Perm k} {w : Perm n}
    (hw : Is321Avoiding w) (h : ContainsPattern v w) : Is321Avoiding v := by
  rcases h with ⟨f, hf_inc, hf_ord⟩
  intro i j r hij hjr ⟨hrj, hji⟩
  exact hw (f i) (f j) (f r) (hf_inc _ _ hij) (hf_inc _ _ hjr)
    ⟨(hf_ord _ _).mp hrj, (hf_ord _ _).mp hji⟩

theorem IsDominant.of_pattern {k n : Nat} {v : Perm k} {w : Perm n}
    (hw : IsDominant w) (h : ContainsPattern v w) : IsDominant v := by
  rcases h with ⟨f, hf_inc, hf_ord⟩
  intro i j r hij hjr ⟨hir, hrj⟩
  exact hw (f i) (f j) (f r) (hf_inc _ _ hij) (hf_inc _ _ hjr)
    ⟨(hf_ord _ _).mp hir, (hf_ord _ _).mp hrj⟩

/-- Lemma 3.1(1): Rothe diagram restriction under any pattern embedding. -/
theorem rothe_of_pattern {k n : Nat} {v : Perm k} {w : Perm n}
    (f : Fin k → Fin n)
    (hf_inc : ∀ i j : Fin k, i.val < j.val → (f i).val < (f j).val)
    (hf_ord : ∀ i j : Fin k, (v i).val < (v j).val ↔ (w (f i)).val < (w (f j)).val)
    (i j : Fin k) :
    inRothe v i (v j) ↔ inRothe w (f i) (w (f j)) := by
  unfold inRothe
  rw [v.left_inv, w.left_inv]
  constructor
  · rintro ⟨hij, hv⟩
    exact ⟨hf_inc i j hij, (hf_ord j i).mp hv⟩
  · rintro ⟨hfij, hwv⟩
    have hij : i.val < j.val := by
      cases Nat.lt_trichotomy i.val j.val with
      | inl h => exact h
      | inr h =>
        cases h with
        | inl heq =>
          have : i = j := Fin.ext heq
          subst this
          exact False.elim (Nat.lt_irrefl _ hfij)
        | inr hgt =>
          exact False.elim (Nat.lt_asymm hfij (hf_inc j i hgt))
    exact ⟨hij, (hf_ord j i).mpr hwv⟩

/-- Lemma 3.1(2): Vexillary (2143-avoiding) implies Rothe diagram rows are totally ordered by inclusion. -/
theorem IsVexillary.rowsNested {n : Nat} {w : Perm n} (hv : IsVexillary w) : RowsNested w := by
  intro i j
  by_cases h1 : ∀ c, inRothe w i c → inRothe w j c
  · exact Or.inl h1
  · right
    intro c hjc
    apply Classical.byContradiction
    intro hic
    have hex : ∃ d : Fin n, inRothe w i d ∧ ¬ inRothe w j d := by
      apply Classical.byContradiction
      intro hne
      apply h1
      intro d hid
      apply Classical.byContradiction
      intro hnjd
      exact hne ⟨d, hid, hnjd⟩
    rcases hex with ⟨d, hid, hnjd⟩
    rcases Nat.lt_trichotomy i.val j.val with hij | hij | hji
    · have hwic : (w i).val ≤ c.val := by
        apply Classical.byContradiction
        intro hlt
        exact hic ⟨Nat.lt_trans hij hjc.1, Nat.lt_of_not_le hlt⟩
      have hdwj : d.val < (w j).val := Nat.lt_trans hid.2 (Nat.lt_of_le_of_lt hwic hjc.2)
      have hwdj : (w.invFun d).val ≤ j.val := by
        apply Classical.byContradiction
        intro hlt
        exact hnjd ⟨Nat.lt_of_not_le hlt, hdwj⟩
      have hwd_lt_j : (w.invFun d).val < j.val := by
        apply Nat.lt_of_le_of_ne hwdj
        intro heq
        have hjeq : w.invFun d = j := Fin.ext heq
        have : d = w j := by rw [← hjeq, w.right_inv]
        rw [this] at hdwj
        exact Nat.lt_irrefl _ hdwj
      have hwi_lt_c : (w i).val < c.val := by
        apply Nat.lt_of_le_of_ne hwic
        intro heq
        have : w i = w (w.invFun c) := by rw [w.right_inv]; exact Fin.ext heq
        have hi_eq := w.injective this
        have := Nat.lt_trans hij hjc.1
        rw [hi_eq] at this
        exact Nat.lt_irrefl _ this
      have h2143 : (w (w.invFun d)).val < (w i).val ∧
                   (w i).val < (w (w.invFun c)).val ∧
                   (w (w.invFun c)).val < (w j).val := by
        rw [w.right_inv, w.right_inv]
        exact ⟨hid.2, hwi_lt_c, hjc.2⟩
      exact hv i (w.invFun d) j (w.invFun c) hid.1 hwd_lt_j hjc.1 h2143
    · have : i = j := Fin.ext hij
      subst this
      exact hic hjc
    · have hwjd : (w j).val ≤ d.val := by
        apply Classical.byContradiction
        intro hlt
        exact hnjd ⟨Nat.lt_trans hji hid.1, Nat.lt_of_not_le hlt⟩
      have hcwi : c.val < (w i).val := Nat.lt_trans hjc.2 (Nat.lt_of_le_of_lt hwjd hid.2)
      have hwci : (w.invFun c).val ≤ i.val := by
        apply Classical.byContradiction
        intro hlt
        exact hic ⟨Nat.lt_of_not_le hlt, hcwi⟩
      have hwc_lt_i : (w.invFun c).val < i.val := by
        apply Nat.lt_of_le_of_ne hwci
        intro heq
        have hieq : w.invFun c = i := Fin.ext heq
        have : c = w i := by rw [← hieq, w.right_inv]
        rw [this] at hcwi
        exact Nat.lt_irrefl _ hcwi
      have hwj_lt_d : (w j).val < d.val := by
        apply Nat.lt_of_le_of_ne hwjd
        intro heq
        have : w j = w (w.invFun d) := by rw [w.right_inv]; exact Fin.ext heq
        have hj_eq := w.injective this
        have := Nat.lt_trans hji hid.1
        rw [hj_eq] at this
        exact Nat.lt_irrefl _ this
      have h2143 : (w (w.invFun c)).val < (w j).val ∧
                   (w j).val < (w (w.invFun d)).val ∧
                   (w (w.invFun d)).val < (w i).val := by
        rw [w.right_inv, w.right_inv]
        exact ⟨hjc.2, hwj_lt_d, hid.2⟩
      exact hv j (w.invFun c) i (w.invFun d) hjc.1 hwc_lt_i hid.1 h2143

theorem not_inRothe_self {n : Nat} (w : Perm n) (i : Fin n) : ¬ inRothe w i (w i) := by
  rintro ⟨_, hlt⟩; exact Nat.lt_irrefl _ hlt

/-- Under 321-avoidance, no dot lies in both a nonempty row and a nonempty column. -/
theorem Is321Avoiding.no_row_col_overlap {n : Nat} {w : Perm n} (h321 : Is321Avoiding w)
    (i c r : Fin n) (hrow : inRothe w i c) (hcol : inRothe w r (w i)) : False := by
  have hr_lt_i : r.val < i.val := by
    have := hcol.1; rw [w.left_inv] at this; exact this
  exact h321 r i (w.invFun c) hr_lt_i hrow.1 ⟨by rw [w.right_inv]; exact hrow.2, hcol.2⟩

/-- Direct sum `u ⊕ v`. -/
def directSum {m k : Nat} (u : Perm m) (v : Perm k) : Perm (m + k) where
  toFun i :=
    if h : i.val < m then
      ⟨(u ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (u ⟨i.val, h⟩).isLt (Nat.le_add_right m k)⟩
    else
      ⟨m + (v ⟨i.val - m, by omega⟩).val, by have := (v ⟨i.val - m, by omega⟩).isLt; omega⟩
  invFun y :=
    if h : y.val < m then
      ⟨(u.invFun ⟨y.val, h⟩).val, Nat.lt_of_lt_of_le (u.invFun ⟨y.val, h⟩).isLt (Nat.le_add_right m k)⟩
    else
      ⟨m + (v.invFun ⟨y.val - m, by omega⟩).val, by have := (v.invFun ⟨y.val - m, by omega⟩).isLt; omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val < m
    · have hu : (u ⟨i.val, h⟩).val < m := (u ⟨i.val, h⟩).isLt
      simp only [dif_pos h, dif_pos hu]
      have hl := congrArg Fin.val (u.left_inv ⟨i.val, h⟩)
      exact hl
    · have hge : ¬ (m + (v ⟨i.val - m, by omega⟩).val < m) := by omega
      simp only [dif_neg h, dif_neg hge]
      have heq : (⟨m + (v ⟨i.val - m, by omega⟩).val - m, by
          have := (v ⟨i.val - m, by omega⟩).isLt; omega⟩ : Fin k) = v ⟨i.val - m, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq, v.left_inv]
      dsimp; omega
  right_inv y := by
    apply Fin.ext
    by_cases h : y.val < m
    · have hu : (u.invFun ⟨y.val, h⟩).val < m := (u.invFun ⟨y.val, h⟩).isLt
      simp only [dif_pos h, dif_pos hu]
      exact congrArg Fin.val (u.right_inv ⟨y.val, h⟩)
    · have hge : ¬ (m + (v.invFun ⟨y.val - m, by omega⟩).val < m) := by omega
      simp only [dif_neg h, dif_neg hge]
      have heq : (⟨m + (v.invFun ⟨y.val - m, by omega⟩).val - m, by
          have := (v.invFun ⟨y.val - m, by omega⟩).isLt; omega⟩ : Fin k) = v.invFun ⟨y.val - m, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq, v.right_inv]
      dsimp; omega

theorem ContainsPattern.directSum {a b c d : Nat}
    {u1 : Perm a} {u2 : Perm b} {v1 : Perm c} {v2 : Perm d}
    (hu : ContainsPattern u1 u2) (hv : ContainsPattern v1 v2) :
    ContainsPattern (MinimalMF.directSum u1 v1) (MinimalMF.directSum u2 v2) := by
  rcases hu with ⟨f, hf_inc, hf_ord⟩
  rcases hv with ⟨g, hg_inc, hg_ord⟩
  refine ⟨fun i =>
    if h : i.val < a then
      ⟨(f ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (f ⟨i.val, h⟩).isLt (Nat.le_add_right b d)⟩
    else
      ⟨b + (g ⟨i.val - a, by omega⟩).val, by have := (g ⟨i.val - a, by omega⟩).isLt; omega⟩, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · simp only [dif_pos hi, dif_pos hj]
      exact hf_inc ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · simp only [dif_pos hi, dif_neg hj]
      have := (f ⟨i.val, hi⟩).isLt; omega
    · omega
    · simp only [dif_neg hi, dif_neg hj]
      have hsub : i.val - a < j.val - a := by omega
      have := hg_inc ⟨i.val - a, by omega⟩ ⟨j.val - a, by omega⟩ hsub
      omega
  · intro i j
    by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · simp only [MinimalMF.directSum, dif_pos hi, dif_pos hj]
      have hfi : (f ⟨i.val, hi⟩).val < b := (f ⟨i.val, hi⟩).isLt
      have hfj : (f ⟨j.val, hj⟩).val < b := (f ⟨j.val, hj⟩).isLt
      simp only [dif_pos hfi, dif_pos hfj]
      exact hf_ord ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · simp only [MinimalMF.directSum, dif_pos hi, dif_neg hj]
      have hfi : (f ⟨i.val, hi⟩).val < b := (f ⟨i.val, hi⟩).isLt
      have hgj : ¬ (b + (g ⟨j.val - a, by omega⟩).val < b) := by omega
      simp only [dif_pos hfi, dif_neg hgj]
      have hu1 : (u1 ⟨i.val, hi⟩).val < a := (u1 ⟨i.val, hi⟩).isLt
      have hu2 : (u2 (f ⟨i.val, hi⟩)).val < b := (u2 (f ⟨i.val, hi⟩)).isLt
      constructor <;> intro _ <;> omega
    · simp only [MinimalMF.directSum, dif_neg hi, dif_pos hj]
      have hgi : ¬ (b + (g ⟨i.val - a, by omega⟩).val < b) := by omega
      have hfj : (f ⟨j.val, hj⟩).val < b := (f ⟨j.val, hj⟩).isLt
      simp only [dif_neg hgi, dif_pos hfj]
      have hu1 : (u1 ⟨j.val, hj⟩).val < a := (u1 ⟨j.val, hj⟩).isLt
      have hu2 : (u2 (f ⟨j.val, hj⟩)).val < b := (u2 (f ⟨j.val, hj⟩)).isLt
      constructor <;> intro _ <;> omega
    · simp only [MinimalMF.directSum, dif_neg hi, dif_neg hj]
      have hgi : ¬ (b + (g ⟨i.val - a, by omega⟩).val < b) := by omega
      have hgj : ¬ (b + (g ⟨j.val - a, by omega⟩).val < b) := by omega
      simp only [dif_neg hgi, dif_neg hgj]
      have e1 : (⟨b + (g ⟨i.val - a, by omega⟩).val - b, by have := (g ⟨i.val - a, by omega⟩).isLt; omega⟩ : Fin d) =
                g ⟨i.val - a, by omega⟩ := Fin.ext (by dsimp; omega)
      have e2 : (⟨b + (g ⟨j.val - a, by omega⟩).val - b, by have := (g ⟨j.val - a, by omega⟩).isLt; omega⟩ : Fin d) =
                g ⟨j.val - a, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [e1, e2]
      have hord := hg_ord ⟨i.val - a, by omega⟩ ⟨j.val - a, by omega⟩
      constructor
      · intro hlt; have h1 : (v1 ⟨i.val - a, by omega⟩).val < (v1 ⟨j.val - a, by omega⟩).val := by omega
        have h2 := hord.mp h1; omega
      · intro hlt; have h1 : (v2 (g ⟨i.val - a, by omega⟩)).val < (v2 (g ⟨j.val - a, by omega⟩)).val := by omega
        have h2 := hord.mpr h1; omega

/-- Standard patterns `21`, `2143`, and `214365 = 21 ⊕ 2143`. -/
def perm21 : Perm 2 where
  toFun i := ⟨1 - i.val, by omega⟩
  invFun i := ⟨1 - i.val, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

def perm2143 : Perm 4 := directSum perm21 perm21
def perm214365 : Perm 6 := directSum perm21 perm2143

theorem contains_21_of_inversion {n : Nat} {w : Perm n}
    (i j : Fin n) (hij : i.val < j.val) (hinv : (w j).val < (w i).val) :
    ContainsPattern perm21 w := by
  refine ⟨fun x => if x.val = 0 then i else j, ?_, ?_⟩
  · intro x y hxy
    have hx : x.val = 0 := by omega
    have hy : y.val ≠ 0 := by omega
    simp only [if_pos hx, if_neg hy]
    exact hij
  · intro x y
    match x, y with
    | ⟨0, _⟩, ⟨0, _⟩ => simp [perm21]
    | ⟨0, _⟩, ⟨1, _⟩ =>
      simp only [perm21]; dsimp
      constructor <;> intro h <;> omega
    | ⟨1, _⟩, ⟨0, _⟩ =>
      simp only [perm21]; dsimp
      constructor <;> intro _ <;> omega
    | ⟨1, _⟩, ⟨1, _⟩ => simp [perm21]

theorem contains_2143_of_not_vexillary {n : Nat} {w : Perm n} (h : ¬ IsVexillary w) :
    ContainsPattern perm2143 w := by
  have hex : ∃ i j k l : Fin n,
      i.val < j.val ∧ j.val < k.val ∧ k.val < l.val ∧
      (w j).val < (w i).val ∧ (w i).val < (w l).val ∧ (w l).val < (w k).val := by
    apply Classical.byContradiction
    intro hne
    apply h
    intro i j k l hij hjk hkl hpat
    exact hne ⟨i, j, k, l, hij, hjk, hkl, hpat⟩
  rcases hex with ⟨i, j, k, l, hij, hjk, hkl, hji, hil, hlk⟩
  refine ⟨fun x => match x.val with | 0 => i | 1 => j | 2 => k | _ => l, ?_, ?_⟩
  · intro x y hxy
    rcases x with ⟨xv, hxv⟩; rcases y with ⟨yv, hyv⟩
    match xv, yv with
    | 0, 1 => exact hij
    | 0, 2 => exact Nat.lt_trans hij hjk
    | 0, 3 => exact Nat.lt_trans (Nat.lt_trans hij hjk) hkl
    | 1, 2 => exact hjk
    | 1, 3 => exact Nat.lt_trans hjk hkl
    | 2, 3 => exact hkl
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => simp at hxy
    | _ + 4, _ | _, _ + 4 => omega
  · intro x y
    rcases x with ⟨xv, hxv⟩; rcases y with ⟨yv, hyv⟩
    have hval : ∀ z : Fin 4, (perm2143 z).val = match z.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2 := by
      intro ⟨zv, hzv⟩
      match zv with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
    rw [hval ⟨xv, hxv⟩, hval ⟨yv, hyv⟩]
    match xv, yv with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => simp
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
      simp only []
      constructor <;> intro _ <;> omega
    | _ + 4, _ | _, _ + 4 => omega

/-- Key Theorem A reduction: non-identity ⊕ non-vexillary always contains `214365`. -/
theorem directSum_contains_214365_right {m k : Nat} {u : Perm m} {v : Perm k}
    (i j : Fin m) (hij : i.val < j.val) (hinv : (u j).val < (u i).val)
    (hnv : ¬ IsVexillary v) :
    ContainsPattern perm214365 (directSum u v) :=
  ContainsPattern.directSum (contains_21_of_inversion i j hij hinv) (contains_2143_of_not_vexillary hnv)

/-- Calibration blocks `A(a, b)` and `B(r, s, t)`. -/
def A_perm (a b : Nat) : Perm (a + b) where
  toFun i := if h : i.val < a then ⟨b + i.val, by omega⟩ else ⟨i.val - a, by omega⟩
  invFun y := if h : y.val < b then ⟨a + y.val, by omega⟩ else ⟨y.val - b, by omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val < a
    · have hge : ¬ (b + i.val < b) := by omega
      simp only [dif_pos h, dif_neg hge]; omega
    · have hlt : i.val - a < b := by omega
      simp only [dif_neg h, dif_pos hlt]; omega
  right_inv y := by
    apply Fin.ext
    by_cases h : y.val < b
    · have hge : ¬ (a + y.val < a) := by omega
      simp only [dif_pos h, dif_neg hge]; omega
    · have hlt : y.val - b < a := by omega
      simp only [dif_neg h, dif_pos hlt]; omega

def B_perm (r s t : Nat) : Perm (r + s + t) where
  toFun i :=
    if h1 : i.val < r then ⟨s + t + i.val, by omega⟩
    else if h2 : i.val < r + s then ⟨t + (i.val - r), by omega⟩
    else ⟨i.val - (r + s), by omega⟩
  invFun y :=
    if h1 : y.val < t then ⟨r + s + y.val, by omega⟩
    else if h2 : y.val < t + s then ⟨r + (y.val - t), by omega⟩
    else ⟨y.val - (t + s), by omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h1 : i.val < r
    · have g1 : ¬ (s + t + i.val < t) := by omega
      have g2 : ¬ (s + t + i.val < t + s) := by omega
      simp only [dif_pos h1, dif_neg g1, dif_neg g2]; omega
    · by_cases h2 : i.val < r + s
      · have g1 : ¬ (t + (i.val - r) < t) := by omega
        have g2 : t + (i.val - r) < t + s := by omega
        simp only [dif_neg h1, dif_pos h2, dif_neg g1, dif_pos g2]; omega
      · have g1 : i.val - (r + s) < t := by omega
        simp only [dif_neg h1, dif_neg h2, dif_pos g1]; omega
  right_inv y := by
    apply Fin.ext
    by_cases h1 : y.val < t
    · have g1 : ¬ (r + s + y.val < r) := by omega
      have g2 : ¬ (r + s + y.val < r + s) := by omega
      simp only [dif_pos h1, dif_neg g1, dif_neg g2]; omega
    · by_cases h2 : y.val < t + s
      · have g1 : ¬ (r + (y.val - t) < r) := by omega
        have g2 : r + (y.val - t) < r + s := by omega
        simp only [dif_neg h1, dif_pos h2, dif_neg g1, dif_pos g2]; omega
      · have g1 : y.val - (t + s) < r := by omega
        simp only [dif_neg h1, dif_neg h2, dif_pos g1]; omega

/-- Proposition 3.2(1a): Exact Ferrers Rothe diagram of `A(a, b)`. -/
theorem inRothe_A_perm (a b : Nat) (i c : Fin (a + b)) :
    inRothe (A_perm a b) i c ↔ i.val < a ∧ c.val < b := by
  unfold inRothe A_perm; dsimp
  by_cases hi : i.val < a <;> by_cases hc : c.val < b
  · simp only [dif_pos hi, dif_pos hc]; constructor <;> intro _ <;> omega
  · simp only [dif_pos hi, dif_neg hc]; constructor <;> intro _ <;> omega
  · simp only [dif_neg hi, dif_pos hc]; constructor <;> intro _ <;> omega
  · simp only [dif_neg hi, dif_neg hc]; constructor <;> intro _ <;> omega

/-- Proposition 3.2(1b): Exact Ferrers Rothe diagram of `B(r, s, t)`. -/
theorem inRothe_B_perm (r s t : Nat) (i c : Fin (r + s + t)) :
    inRothe (B_perm r s t) i c ↔
      (i.val < r ∧ c.val < s + t) ∨ (r ≤ i.val ∧ i.val < r + s ∧ c.val < t) := by
  unfold inRothe B_perm; dsimp
  by_cases hi1 : i.val < r
  · by_cases hc1 : c.val < t
    · simp only [dif_pos hi1, dif_pos hc1]; constructor <;> intro _ <;> omega
    · by_cases hc2 : c.val < t + s
      · simp only [dif_pos hi1, dif_neg hc1, dif_pos hc2]; constructor <;> intro _ <;> omega
      · simp only [dif_pos hi1, dif_neg hc1, dif_neg hc2]; constructor <;> intro _ <;> omega
  · by_cases hi2 : i.val < r + s
    · by_cases hc1 : c.val < t
      · simp only [dif_neg hi1, dif_pos hi2, dif_pos hc1]; constructor <;> intro _ <;> omega
      · by_cases hc2 : c.val < t + s
        · simp only [dif_neg hi1, dif_pos hi2, dif_neg hc1, dif_pos hc2]; constructor <;> intro _ <;> omega
        · simp only [dif_neg hi1, dif_pos hi2, dif_neg hc1, dif_neg hc2]; constructor <;> intro _ <;> omega
    · by_cases hc1 : c.val < t
      · simp only [dif_neg hi1, dif_neg hi2, dif_pos hc1]; constructor <;> intro _ <;> omega
      · by_cases hc2 : c.val < t + s
        · simp only [dif_neg hi1, dif_neg hi2, dif_neg hc1, dif_pos hc2]; constructor <;> intro _ <;> omega
        · simp only [dif_neg hi1, dif_neg hi2, dif_neg hc1, dif_neg hc2]; constructor <;> intro _ <;> omega

theorem A_perm_isDominant (a b : Nat) : IsDominant (A_perm a b) := by
  intro i j k hij hjk
  unfold A_perm; dsimp
  by_cases hi : i.val < a <;> by_cases hj : j.val < a <;> by_cases hk : k.val < a <;>
    simp [hi, hj, hk] <;> omega

theorem B_perm_isDominant (r s t : Nat) : IsDominant (B_perm r s t) := by
  intro i j k hij hjk
  unfold B_perm; dsimp
  by_cases hi1 : i.val < r <;> by_cases hi2 : i.val < r + s <;>
  by_cases hj1 : j.val < r <;> by_cases hj2 : j.val < r + s <;>
  by_cases hk1 : k.val < r <;> by_cases hk2 : k.val < r + s <;>
    simp [hi1, hi2, hj1, hj2, hk1, hk2] <;> omega

theorem A_perm_mono {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    ContainsPattern (A_perm a1 b1) (A_perm a2 b2) := by
  refine ⟨fun i =>
    if h : i.val < a1 then ⟨i.val, by omega⟩ else ⟨a2 + (i.val - a1), by omega⟩, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i.val < a1 <;> by_cases hj : j.val < a1
    · simp only [dif_pos hi, dif_pos hj]; omega
    · simp only [dif_pos hi, dif_neg hj]; omega
    · omega
    · simp only [dif_neg hi, dif_neg hj]; omega
  · intro i j
    unfold A_perm; dsimp
    by_cases hi : i.val < a1 <;> by_cases hj : j.val < a1
    · have hi2 : i.val < a2 := by omega
      have hj2 : j.val < a2 := by omega
      simp only [dif_pos hi, dif_pos hj, dif_pos hi2, dif_pos hj2]; constructor <;> intro _ <;> omega
    · have hi2 : i.val < a2 := by omega
      have hj2 : ¬ (a2 + (j.val - a1) < a2) := by omega
      simp only [dif_pos hi, dif_neg hj, dif_pos hi2, dif_neg hj2]; constructor <;> intro _ <;> omega
    · have hi2 : ¬ (a2 + (i.val - a1) < a2) := by omega
      have hj2 : j.val < a2 := by omega
      simp only [dif_neg hi, dif_pos hj, dif_neg hi2, dif_pos hj2]; constructor <;> intro _ <;> omega
    · have hi2 : ¬ (a2 + (i.val - a1) < a2) := by omega
      have hj2 : ¬ (a2 + (j.val - a1) < a2) := by omega
      simp only [dif_neg hi, dif_neg hj, dif_neg hi2, dif_neg hj2]; constructor <;> intro _ <;> omega

theorem B_perm_mono {r1 r2 s1 s2 t1 t2 : Nat} (hr : r1 ≤ r2) (hs : s1 ≤ s2) (ht : t1 ≤ t2) :
    ContainsPattern (B_perm r1 s1 t1) (B_perm r2 s2 t2) := by
  refine ⟨fun i =>
    if h1 : i.val < r1 then ⟨i.val, by omega⟩
    else if h2 : i.val < r1 + s1 then ⟨r2 + (i.val - r1), by omega⟩
    else ⟨r2 + s2 + (i.val - (r1 + s1)), by omega⟩, ?_, ?_⟩
  · intro i j hij
    by_cases hi1 : i.val < r1
    · by_cases hj1 : j.val < r1
      · simp only [dif_pos hi1, dif_pos hj1]; omega
      · by_cases hj2 : j.val < r1 + s1
        · simp only [dif_pos hi1, dif_neg hj1, dif_pos hj2]; omega
        · simp only [dif_pos hi1, dif_neg hj1, dif_neg hj2]; omega
    · by_cases hi2 : i.val < r1 + s1
      · by_cases hj1 : j.val < r1
        · omega
        · by_cases hj2 : j.val < r1 + s1
          · simp only [dif_neg hi1, dif_pos hi2, dif_neg hj1, dif_pos hj2]; omega
          · simp only [dif_neg hi1, dif_pos hi2, dif_neg hj1, dif_neg hj2]; omega
      · by_cases hj1 : j.val < r1
        · omega
        · by_cases hj2 : j.val < r1 + s1
          · omega
          · simp only [dif_neg hi1, dif_neg hi2, dif_neg hj1, dif_neg hj2]; omega
  · intro i j
    unfold B_perm; dsimp
    by_cases hi1 : i.val < r1
    · by_cases hj1 : j.val < r1
      · have a1 : i.val < r2 := by omega
        have b1 : j.val < r2 := by omega
        simp only [dif_pos hi1, dif_pos hj1, dif_pos a1, dif_pos b1]; constructor <;> intro _ <;> omega
      · by_cases hj2 : j.val < r1 + s1
        · have a1 : i.val < r2 := by omega
          have b1 : ¬ (r2 + (j.val - r1) < r2) := by omega
          have b2 : r2 + (j.val - r1) < r2 + s2 := by omega
          simp only [dif_pos hi1, dif_neg hj1, dif_pos hj2, dif_pos a1, dif_neg b1, dif_pos b2]
          constructor <;> intro _ <;> omega
        · have a1 : i.val < r2 := by omega
          have b1 : ¬ (r2 + s2 + (j.val - (r1 + s1)) < r2) := by omega
          have b2 : ¬ (r2 + s2 + (j.val - (r1 + s1)) < r2 + s2) := by omega
          simp only [dif_pos hi1, dif_neg hj1, dif_neg hj2, dif_pos a1, dif_neg b1, dif_neg b2]
          constructor <;> intro _ <;> omega
    · by_cases hi2 : i.val < r1 + s1
      · by_cases hj1 : j.val < r1
        · have a1 : ¬ (r2 + (i.val - r1) < r2) := by omega
          have a2 : r2 + (i.val - r1) < r2 + s2 := by omega
          have b1 : j.val < r2 := by omega
          simp only [dif_neg hi1, dif_pos hi2, dif_pos hj1, dif_neg a1, dif_pos a2, dif_pos b1]
          constructor <;> intro _ <;> omega
        · by_cases hj2 : j.val < r1 + s1
          · have a1 : ¬ (r2 + (i.val - r1) < r2) := by omega
            have a2 : r2 + (i.val - r1) < r2 + s2 := by omega
            have b1 : ¬ (r2 + (j.val - r1) < r2) := by omega
            have b2 : r2 + (j.val - r1) < r2 + s2 := by omega
            simp only [dif_neg hi1, dif_pos hi2, dif_neg hj1, dif_pos hj2, dif_neg a1, dif_pos a2, dif_neg b1, dif_pos b2]
            constructor <;> intro _ <;> omega
          · have a1 : ¬ (r2 + (i.val - r1) < r2) := by omega
            have a2 : r2 + (i.val - r1) < r2 + s2 := by omega
            have b1 : ¬ (r2 + s2 + (j.val - (r1 + s1)) < r2) := by omega
            have b2 : ¬ (r2 + s2 + (j.val - (r1 + s1)) < r2 + s2) := by omega
            simp only [dif_neg hi1, dif_pos hi2, dif_neg hj1, dif_neg hj2, dif_neg a1, dif_pos a2, dif_neg b1, dif_neg b2]
            constructor <;> intro _ <;> omega
      · by_cases hj1 : j.val < r1
        · have a1 : ¬ (r2 + s2 + (i.val - (r1 + s1)) < r2) := by omega
          have a2 : ¬ (r2 + s2 + (i.val - (r1 + s1)) < r2 + s2) := by omega
          have b1 : j.val < r2 := by omega
          simp only [dif_neg hi1, dif_neg hi2, dif_pos hj1, dif_neg a1, dif_neg a2, dif_pos b1]
          constructor <;> intro _ <;> omega
        · by_cases hj2 : j.val < r1 + s1
          · have a1 : ¬ (r2 + s2 + (i.val - (r1 + s1)) < r2) := by omega
            have a2 : ¬ (r2 + s2 + (i.val - (r1 + s1)) < r2 + s2) := by omega
            have b1 : ¬ (r2 + (j.val - r1) < r2) := by omega
            have b2 : r2 + (j.val - r1) < r2 + s2 := by omega
            simp only [dif_neg hi1, dif_neg hi2, dif_neg hj1, dif_pos hj2, dif_neg a1, dif_neg a2, dif_neg b1, dif_pos b2]
            constructor <;> intro _ <;> omega
          · have a1 : ¬ (r2 + s2 + (i.val - (r1 + s1)) < r2) := by omega
            have a2 : ¬ (r2 + s2 + (i.val - (r1 + s1)) < r2 + s2) := by omega
            have b1 : ¬ (r2 + s2 + (j.val - (r1 + s1)) < r2) := by omega
            have b2 : ¬ (r2 + s2 + (j.val - (r1 + s1)) < r2 + s2) := by omega
            simp only [dif_neg hi1, dif_neg hi2, dif_neg hj1, dif_neg hj2, dif_neg a1, dif_neg a2, dif_neg b1, dif_neg b2]
            constructor <;> intro _ <;> omega

end MinimalMF
