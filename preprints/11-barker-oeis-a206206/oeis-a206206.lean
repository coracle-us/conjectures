import Mathlib

/-!
# OEIS A206206: Rectangular `R × C` arrays over `{0, 1, 2, 3}` with every `2 × 3` and `3 × 2` subblock having `ups = 1`

Self-contained formalization in Lean v4.33.1 + Mathlib.
Zero `sorry`, zero `native_decide`, zero `bv_decide`; relies strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace OMA.S_oeis_a206206

/-! ## Section 0: Primary Definitions & Equivalences -/

/-- Number of clockwise increases along a 6-cycle `c 0, ..., c 5, c 0`. -/
def ups (c : ℕ → ℕ) : ℕ :=
  ((Finset.range 6).filter fun k => c k < c ((k + 1) % 6)).card

/-- Clockwise 6-cycle of the `2 × 3` subblock at `(i, j)`. -/
def cyc23 (g : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ → ℕ
  | 0 => g i j
  | 1 => g i (j + 1)
  | 2 => g i (j + 2)
  | 3 => g (i + 1) (j + 2)
  | 4 => g (i + 1) (j + 1)
  | _ => g (i + 1) j

/-- Clockwise 6-cycle of the `3 × 2` subblock at `(i, j)`. -/
def cyc32 (g : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ → ℕ
  | 0 => g i j
  | 1 => g i (j + 1)
  | 2 => g (i + 1) (j + 1)
  | 3 => g (i + 2) (j + 1)
  | 4 => g (i + 2) j
  | _ => g (i + 1) j

/-- Entries of an `R × C` array as a function of natural indices (`0` outside). -/
def ent {R C : ℕ} (v : Fin R → Fin C → Fin 4) (i j : ℕ) : ℕ :=
  if h : i < R ∧ j < C then (v ⟨i, h.1⟩ ⟨j, h.2⟩ : ℕ) else 0

/-- Primary OEIS A206206 validity predicate on `R × C` arrays over `Fin 4`. -/
abbrev Good {R C : ℕ} (v : Fin R → Fin C → Fin 4) : Prop :=
  ∀ i < R, ∀ j < C,
    (i + 1 < R → j + 2 < C → ups (cyc23 (ent v) i j) = 1) ∧
    (i + 2 < R → j + 1 < C → ups (cyc32 (ent v) i j) = 1)

open Classical in
/-- `T R C`: number of valid `R × C` arrays over `{0,1,2,3}` (A206206 with `R = k+1`, `C = n+1`). -/
noncomputable def T (R C : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin R → Fin C → Fin 4 => Good v).card

def lt1 (x y : ℕ) : ℕ := if x < y then 1 else 0

def ups6 (a b c d e f : ℕ) : Bool :=
  (lt1 a b + lt1 b c + lt1 c d + lt1 d e + lt1 e f + lt1 f a) == 1

lemma ups_eq_sum (c : ℕ → ℕ) :
    ups c =
      lt1 (c 0) (c 1) + lt1 (c 1) (c 2) + lt1 (c 2) (c 3) +
      lt1 (c 3) (c 4) + lt1 (c 4) (c 5) + lt1 (c 5) (c 0) := by
  unfold ups lt1
  have hr : Finset.range 6 = {0, 1, 2, 3, 4, 5} := by decide
  rw [hr]
  simp only [Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp

lemma ups_eq_one_iff_ups6 (c : ℕ → ℕ) :
    ups c = 1 ↔ ups6 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) = true := by
  rw [ups_eq_sum, ups6, beq_iff_eq]

structure GoodRect (H W : ℕ) (g : ℕ → ℕ → ℕ) : Prop where
  ups23 : ∀ {i j : ℕ}, i + 1 < H → j + 2 < W →
    ups6 (g i j) (g i (j + 1)) (g i (j + 2))
         (g (i + 1) (j + 2)) (g (i + 1) (j + 1)) (g (i + 1) j) = true
  ups32 : ∀ {i j : ℕ}, i + 2 < H → j + 1 < W →
    ups6 (g i j) (g i (j + 1)) (g (i + 1) (j + 1))
         (g (i + 2) (j + 1)) (g (i + 2) j) (g (i + 1) j) = true

lemma GoodRect.subgrid {H' W' H W i0 j0 : ℕ} {g : ℕ → ℕ → ℕ}
    (hg : GoodRect H' W' g) (hi : i0 + H ≤ H') (hj : j0 + W ≤ W') :
    GoodRect H W (fun i j => g (i0 + i) (j0 + j)) := by
  refine ⟨?_, ?_⟩
  · intro i j hi' hj'
    have h := hg.ups23 (i := i0 + i) (j := j0 + j) (by omega) (by omega)
    simpa only [Nat.add_assoc] using h
  · intro i j hi' hj'
    have h := hg.ups32 (i := i0 + i) (j := j0 + j) (by omega) (by omega)
    simpa only [Nat.add_assoc] using h

abbrev Rect (R C : ℕ) := Fin R → Fin C → Fin 4

lemma ent_val {R C : ℕ} (v : Rect R C) {i j : ℕ} (hi : i < R) (hj : j < C) :
    ent v i j = (v ⟨i, hi⟩ ⟨j, hj⟩).val := by
  simp [ent, hi, hj]

lemma ent_lt4 {R C : ℕ} (v : Rect R C) (i j : ℕ) : ent v i j < 4 := by
  dsimp [ent]
  split_ifs with h
  · exact (v ⟨i, h.1⟩ ⟨j, h.2⟩).isLt
  · omega

def GoodR (R C : ℕ) (v : Rect R C) : Prop := GoodRect R C (ent v)

lemma good_iff_goodR {R C : ℕ} (v : Rect R C) : Good v ↔ GoodR R C v := by
  constructor
  · intro hv
    refine ⟨?_, ?_⟩
    · intro i j hi hj
      have h := (hv i (by omega) j (by omega)).1 hi hj
      rw [ups_eq_one_iff_ups6] at h
      simpa only [cyc23] using h
    · intro i j hi hj
      have h := (hv i (by omega) j (by omega)).2 hi hj
      rw [ups_eq_one_iff_ups6] at h
      simpa only [cyc32] using h
  · intro hv i _ j _
    refine ⟨fun hi1 hj2 => ?_, fun hi2 hj1 => ?_⟩
    · rw [ups_eq_one_iff_ups6]
      simpa only [cyc23] using hv.ups23 hi1 hj2
    · rw [ups_eq_one_iff_ups6]
      simpa only [cyc32] using hv.ups32 hi2 hj1

open Classical in
lemma T_eq_card_goodR (R C : ℕ) : T R C = Fintype.card { v : Rect R C // GoodR R C v } := by
  rw [T, Fintype.card_subtype]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact good_iff_goodR v

/-- Anti-diagonal equality `v(i+1, j) = v(i, j+1)`. -/
def AD (g : ℕ → ℕ → ℕ) (i j : ℕ) : Prop := g (i + 1) j = g i (j + 1)

/-- Main-diagonal equality `v(i+1, j+1) = v(i, j)`. -/
def MD (g : ℕ → ℕ → ℕ) (i j : ℕ) : Prop := g (i + 1) (j + 1) = g i j

/-! ## Section 1: Rectangular Symmetries (`S1`–`S4`) -/

lemma ups6_cycle1 (a b c d e f : ℕ) : ups6 b c d e f a = ups6 a b c d e f := by
  unfold ups6
  congr 1
  omega

lemma ups6_rot180 (a b c d e f : ℕ) : ups6 d e f a b c = ups6 a b c d e f := by
  unfold ups6
  congr 1
  omega

lemma lt1_rev (a b : ℕ) (ha : a < 4) (hb : b < 4) : lt1 (3 - b) (3 - a) = lt1 a b := by
  unfold lt1
  split_ifs <;> omega

lemma ups6_rev (a b c d e f : ℕ) (ha : a < 4) (hb : b < 4) (hc : c < 4)
    (hd : d < 4) (he : e < 4) (hf : f < 4) :
    ups6 (3 - a) (3 - f) (3 - e) (3 - d) (3 - c) (3 - b) = ups6 a b c d e f := by
  unfold ups6
  rw [lt1_rev f a hf ha, lt1_rev e f he hf, lt1_rev d e hd he,
      lt1_rev c d hc hd, lt1_rev b c hb hc, lt1_rev a b ha hb]
  congr 1
  omega

lemma lt1_shift1 (x y : ℕ) (hx : x < 4) (hy : y < 4) :
    (lt1 ((x + 1) % 4) ((y + 1) % 4) : ℤ) - lt1 x y =
      (if x = 3 then 1 else 0) - (if y = 3 then 1 else 0) := by
  unfold lt1
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
  rcases ‹x = 0 ∨ _› with rfl | rfl | rfl | rfl <;>
    rcases ‹y = 0 ∨ _› with rfl | rfl | rfl | rfl <;> decide

lemma ups6_shift1 (a b c d e f : ℕ) (ha : a < 4) (hb : b < 4) (hc : c < 4)
    (hd : d < 4) (he : e < 4) (hf : f < 4) :
    ups6 ((a + 1) % 4) ((b + 1) % 4) ((c + 1) % 4)
         ((d + 1) % 4) ((e + 1) % 4) ((f + 1) % 4) = ups6 a b c d e f := by
  unfold ups6
  congr 1
  have h1 := lt1_shift1 a b ha hb
  have h2 := lt1_shift1 b c hb hc
  have h3 := lt1_shift1 c d hc hd
  have h4 := lt1_shift1 d e hd he
  have h5 := lt1_shift1 e f he hf
  have h6 := lt1_shift1 f a hf ha
  zify
  omega

def shiftK_fn (k : ℕ) (g : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ := (g i j + k) % 4

lemma shiftK_fn_step (k : ℕ) (g : ℕ → ℕ → ℕ) :
    shiftK_fn (k + 1) g = fun i j => (shiftK_fn k g i j + 1) % 4 := by
  ext i j
  dsimp [shiftK_fn]
  omega

lemma goodRect_shift1 {H W : ℕ} {g : ℕ → ℕ → ℕ}
    (hb : ∀ i < H, ∀ j < W, g i j < 4) (hg : GoodRect H W g) :
    GoodRect H W (fun i j => (g i j + 1) % 4) := by
  refine ⟨?_, ?_⟩
  · intro i j hi hj
    rw [ups6_shift1 _ _ _ _ _ _ (hb i (by omega) j (by omega))
      (hb i (by omega) (j+1) (by omega)) (hb i (by omega) (j+2) (by omega))
      (hb (i+1) hi (j+2) hj) (hb (i+1) hi (j+1) (by omega)) (hb (i+1) hi j (by omega))]
    exact hg.ups23 hi hj
  · intro i j hi hj
    rw [ups6_shift1 _ _ _ _ _ _ (hb i (by omega) j (by omega))
      (hb i (by omega) (j+1) (by omega)) (hb (i+1) (by omega) (j+1) hj)
      (hb (i+2) hi (j+1) hj) (hb (i+2) hi j (by omega)) (hb (i+1) (by omega) j (by omega))]
    exact hg.ups32 hi hj

lemma goodRect_shiftK {H W : ℕ} (k : ℕ) {g : ℕ → ℕ → ℕ}
    (hb : ∀ i < H, ∀ j < W, g i j < 4) (hg : GoodRect H W g) :
    GoodRect H W (shiftK_fn k g) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro i j hi hj
      have h := hg.ups23 hi hj
      simp only [shiftK_fn, Nat.add_zero,
        Nat.mod_eq_of_lt (hb i (by omega) j (by omega)),
        Nat.mod_eq_of_lt (hb i (by omega) (j + 1) (by omega)),
        Nat.mod_eq_of_lt (hb i (by omega) (j + 2) (by omega)),
        Nat.mod_eq_of_lt (hb (i + 1) hi (j + 2) hj),
        Nat.mod_eq_of_lt (hb (i + 1) hi (j + 1) (by omega)),
        Nat.mod_eq_of_lt (hb (i + 1) hi j (by omega))]
      exact h
    · intro i j hi hj
      have h := hg.ups32 hi hj
      simp only [shiftK_fn, Nat.add_zero,
        Nat.mod_eq_of_lt (hb i (by omega) j (by omega)),
        Nat.mod_eq_of_lt (hb i (by omega) (j + 1) (by omega)),
        Nat.mod_eq_of_lt (hb (i + 1) (by omega) (j + 1) hj),
        Nat.mod_eq_of_lt (hb (i + 2) hi (j + 1) hj),
        Nat.mod_eq_of_lt (hb (i + 2) hi j (by omega)),
        Nat.mod_eq_of_lt (hb (i + 1) (by omega) j (by omega))]
      exact h
  | succ k ih =>
    rw [shiftK_fn_step]
    exact goodRect_shift1 (fun i _ j _ => Nat.mod_lt _ (by omega)) ih

lemma shiftK_fn_AD {g : ℕ → ℕ → ℕ} (k i j : ℕ)
    (h1 : g (i + 1) j < 4) (h2 : g i (j + 1) < 4) :
    AD (shiftK_fn k g) i j ↔ AD g i j := by
  simp only [AD, shiftK_fn]
  omega

lemma shiftK_fn_MD {g : ℕ → ℕ → ℕ} (k i j : ℕ)
    (h1 : g (i + 1) (j + 1) < 4) (h2 : g i j < 4) :
    MD (shiftK_fn k g) i j ↔ MD g i j := by
  simp only [MD, shiftK_fn]
  omega

def shiftK {R C : ℕ} (k : Fin 4) (v : Rect R C) : Rect R C := fun i j => v i j + k

lemma ent_shiftK {R C : ℕ} (k : Fin 4) (v : Rect R C) {i j : ℕ} (hi : i < R) (hj : j < C) :
    ent (shiftK k v) i j = (ent v i j + k.val) % 4 := by
  simp [ent, shiftK, hi, hj, Fin.val_add]

lemma shiftK_goodR {R C : ℕ} (k : Fin 4) {v : Rect R C} (hv : GoodR R C v) :
    GoodR R C (shiftK k v) := by
  refine ⟨?_, ?_⟩
  · intro i j hi hj
    rw [ent_shiftK k v (by omega) (by omega), ent_shiftK k v (by omega) (by omega),
        ent_shiftK k v (by omega) (by omega), ent_shiftK k v hi hj,
        ent_shiftK k v hi (by omega), ent_shiftK k v hi (by omega)]
    exact (goodRect_shiftK k.val (fun a _ b _ => ent_lt4 v a b) hv).ups23 hi hj
  · intro i j hi hj
    rw [ent_shiftK k v (by omega) (by omega), ent_shiftK k v (by omega) (by omega),
        ent_shiftK k v (by omega) hj, ent_shiftK k v hi hj,
        ent_shiftK k v hi (by omega), ent_shiftK k v (by omega) (by omega)]
    exact (goodRect_shiftK k.val (fun a _ b _ => ent_lt4 v a b) hv).ups32 hi hj

/-- `S2`: Negated horizontal mirror on `Rect R C`. -/
def mirrorH_neg {R C : ℕ} (v : Rect R C) : Rect R C :=
  fun i j => ⟨3 - (v i ⟨C - 1 - j.val, by omega⟩).val, by
    have := (v i ⟨C - 1 - j.val, by omega⟩).isLt; omega⟩

lemma mirrorH_neg_invol {R C : ℕ} (v : Rect R C) : mirrorH_neg (mirrorH_neg v) = v := by
  ext i j
  dsimp [mirrorH_neg]
  have h1 : (⟨C - 1 - (C - 1 - j.val), by have := j.isLt; omega⟩ : Fin C) = j :=
    Fin.ext (by have := j.isLt; dsimp; omega)
  have hv : (v i ⟨C - 1 - (C - 1 - j.val), by have := j.isLt; omega⟩).val = (v i j).val := by
    rw [h1]
  rw [hv]
  have hlt : (v i j).val < 4 := (v i j).isLt
  omega

lemma ent_mirrorH_neg {R C : ℕ} (v : Rect R C) {i j : ℕ} (hi : i < R) (hj : j < C) :
    ent (mirrorH_neg v) i j = 3 - ent v i (C - 1 - j) := by
  simp [ent, mirrorH_neg, hi, hj, show C - 1 - j < C by omega]

lemma mirrorH_neg_goodR {R C : ℕ} {v : Rect R C} (hv : GoodR R C v) :
    GoodR R C (mirrorH_neg v) := by
  refine ⟨?_, ?_⟩
  · intro i j hi hj
    have hlt : ∀ a b, ent v a b < 4 := fun a b => ent_lt4 v a b
    rw [ent_mirrorH_neg v (by omega) (by omega), ent_mirrorH_neg v (by omega) (by omega),
        ent_mirrorH_neg v (by omega) (by omega), ent_mirrorH_neg v hi hj,
        ent_mirrorH_neg v hi (by omega), ent_mirrorH_neg v hi (by omega)]
    have hc0 : C - 1 - (j + 2) + 2 = C - 1 - j := by omega
    have hc1 : C - 1 - (j + 2) + 1 = C - 1 - (j + 1) := by omega
    have hu := hv.ups23 (i := i) (j := C - 1 - (j + 2)) hi (by omega)
    rw [hc0, hc1] at hu
    have hrev := ups6_rev (ent v i (C - 1 - (j + 2))) (ent v i (C - 1 - (j + 1)))
      (ent v i (C - 1 - j)) (ent v (i + 1) (C - 1 - j))
      (ent v (i + 1) (C - 1 - (j + 1))) (ent v (i + 1) (C - 1 - (j + 2)))
      (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _)
    rw [hu] at hrev
    rw [← ups6_cycle1, ← ups6_cycle1]
    exact hrev
  · intro i j hi hj
    have hlt : ∀ a b, ent v a b < 4 := fun a b => ent_lt4 v a b
    rw [ent_mirrorH_neg v (by omega) (by omega), ent_mirrorH_neg v (by omega) (by omega),
        ent_mirrorH_neg v (by omega) hj, ent_mirrorH_neg v hi hj,
        ent_mirrorH_neg v hi (by omega), ent_mirrorH_neg v (by omega) (by omega)]
    have hc1 : C - 1 - (j + 1) + 1 = C - 1 - j := by omega
    have hu := hv.ups32 (i := i) (j := C - 1 - (j + 1)) hi (by omega)
    rw [hc1] at hu
    have hrev := ups6_rev (ent v i (C - 1 - (j + 1))) (ent v i (C - 1 - j))
      (ent v (i + 1) (C - 1 - j)) (ent v (i + 2) (C - 1 - j))
      (ent v (i + 2) (C - 1 - (j + 1))) (ent v (i + 1) (C - 1 - (j + 1)))
      (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _)
    rw [hu] at hrev
    rw [← ups6_cycle1]
    exact hrev

lemma mirrorH_neg_AD_iff {R C : ℕ} (v : Rect R C) {i j : ℕ} (hi : i + 1 < R) (hj : j + 1 < C) :
    AD (ent (mirrorH_neg v)) i (C - 2 - j) ↔ MD (ent v) i j := by
  simp only [AD, MD]
  rw [ent_mirrorH_neg v (by omega) (by omega), ent_mirrorH_neg v (by omega) (by omega)]
  have h1 : C - 1 - (C - 2 - j) = j + 1 := by omega
  have h2 : C - 1 - (C - 2 - j + 1) = j := by omega
  rw [h1, h2]
  have ha := ent_lt4 v (i + 1) (j + 1)
  have hb := ent_lt4 v i j
  omega

lemma mirrorH_neg_MD_iff {R C : ℕ} (v : Rect R C) {i j : ℕ} (hi : i + 1 < R) (hj : j + 1 < C) :
    MD (ent (mirrorH_neg v)) i (C - 2 - j) ↔ AD (ent v) i j := by
  simp only [AD, MD]
  rw [ent_mirrorH_neg v (by omega) (by omega), ent_mirrorH_neg v (by omega) (by omega)]
  have h1 : C - 1 - (C - 2 - j + 1) = j := by omega
  have h2 : C - 1 - (C - 2 - j) = j + 1 := by omega
  rw [h1, h2]
  have ha := ent_lt4 v (i + 1) j
  have hb := ent_lt4 v i (j + 1)
  omega

/-- `S3`: 180-degree rotation on `Rect R C`. -/
def rot180 {R C : ℕ} (v : Rect R C) : Rect R C :=
  fun i j => v ⟨R - 1 - i.val, by omega⟩ ⟨C - 1 - j.val, by omega⟩

lemma rot180_invol {R C : ℕ} (v : Rect R C) : rot180 (rot180 v) = v := by
  ext i j
  dsimp [rot180]
  have e1 : R - 1 - (R - 1 - i.val) = i.val := by omega
  have e2 : C - 1 - (C - 1 - j.val) = j.val := by omega
  simp [e1, e2]

lemma ent_rot180 {R C : ℕ} (v : Rect R C) {i j : ℕ} (hi : i < R) (hj : j < C) :
    ent (rot180 v) i j = ent v (R - 1 - i) (C - 1 - j) := by
  simp [ent, rot180, hi, hj, show R - 1 - i < R by omega, show C - 1 - j < C by omega]

lemma rot180_goodR {R C : ℕ} {v : Rect R C} (hv : GoodR R C v) :
    GoodR R C (rot180 v) := by
  refine ⟨?_, ?_⟩
  · intro i j hi hj
    rw [ent_rot180 v (by omega) (by omega), ent_rot180 v (by omega) (by omega),
        ent_rot180 v (by omega) (by omega), ent_rot180 v hi hj,
        ent_rot180 v hi (by omega), ent_rot180 v hi (by omega)]
    have er : R - 1 - (i + 1) + 1 = R - 1 - i := by omega
    have ec1 : C - 1 - (j + 2) + 1 = C - 1 - (j + 1) := by omega
    have ec2 : C - 1 - (j + 2) + 2 = C - 1 - j := by omega
    have hu := hv.ups23 (i := R - 1 - (i + 1)) (j := C - 1 - (j + 2)) (by omega) (by omega)
    rw [er, ec1, ec2] at hu
    rwa [ups6_rot180]
  · intro i j hi hj
    rw [ent_rot180 v (by omega) (by omega), ent_rot180 v (by omega) (by omega),
        ent_rot180 v (by omega) hj, ent_rot180 v hi hj,
        ent_rot180 v hi (by omega), ent_rot180 v (by omega) (by omega)]
    have er1 : R - 1 - (i + 2) + 1 = R - 1 - (i + 1) := by omega
    have er2 : R - 1 - (i + 2) + 2 = R - 1 - i := by omega
    have ec1 : C - 1 - (j + 1) + 1 = C - 1 - j := by omega
    have hu := hv.ups32 (i := R - 1 - (i + 2)) (j := C - 1 - (j + 1)) (by omega) (by omega)
    rw [er1, er2, ec1] at hu
    rwa [ups6_rot180]

lemma rot180_AD_iff {R C : ℕ} (v : Rect R C) {i j : ℕ} (hi : i + 1 < R) (hj : j + 1 < C) :
    AD (ent (rot180 v)) (R - 2 - i) (C - 2 - j) ↔ AD (ent v) i j := by
  simp only [AD]
  rw [ent_rot180 v (by omega) (by omega), ent_rot180 v (by omega) (by omega)]
  have e1 : R - 1 - (R - 2 - i + 1) = i := by omega
  have e2 : C - 1 - (C - 2 - j) = j + 1 := by omega
  have e3 : R - 1 - (R - 2 - i) = i + 1 := by omega
  have e4 : C - 1 - (C - 2 - j + 1) = j := by omega
  rw [e1, e2, e3, e4]
  exact eq_comm

/-- `S4`: Negated transpose `Rect R C → Rect C R`. -/
def trans_neg {R C : ℕ} (v : Rect R C) : Rect C R :=
  fun i j => ⟨3 - (v j i).val, by have := (v j i).isLt; omega⟩

lemma trans_neg_invol {R C : ℕ} (v : Rect R C) : trans_neg (trans_neg v) = v := by
  ext i j
  dsimp [trans_neg]
  have := (v i j).isLt
  omega

lemma ent_trans_neg {R C : ℕ} (v : Rect R C) {i j : ℕ} (hi : i < C) (hj : j < R) :
    ent (trans_neg v) i j = 3 - ent v j i := by
  simp [ent, trans_neg, hi, hj]

lemma trans_neg_goodR {R C : ℕ} {v : Rect R C} (hv : GoodR R C v) :
    GoodR C R (trans_neg v) := by
  refine ⟨?_, ?_⟩
  · intro i j hi hj
    have hlt : ∀ a b, ent v a b < 4 := fun a b => ent_lt4 v a b
    rw [ent_trans_neg v (by omega) (by omega), ent_trans_neg v (by omega) (by omega),
        ent_trans_neg v (by omega) (by omega), ent_trans_neg v hi hj,
        ent_trans_neg v hi (by omega), ent_trans_neg v hi (by omega)]
    have hu := hv.ups32 (i := j) (j := i) (by omega) (by omega)
    have hrev := ups6_rev (ent v j i) (ent v j (i + 1)) (ent v (j + 1) (i + 1))
      (ent v (j + 2) (i + 1)) (ent v (j + 2) i) (ent v (j + 1) i)
      (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _)
    rw [hu] at hrev
    exact hrev
  · intro i j hi hj
    have hlt : ∀ a b, ent v a b < 4 := fun a b => ent_lt4 v a b
    rw [ent_trans_neg v (by omega) (by omega), ent_trans_neg v (by omega) (by omega),
        ent_trans_neg v (by omega) hj, ent_trans_neg v hi hj,
        ent_trans_neg v hi (by omega), ent_trans_neg v (by omega) (by omega)]
    have hu := hv.ups23 (i := j) (j := i) (by omega) (by omega)
    have hrev := ups6_rev (ent v j i) (ent v j (i + 1)) (ent v j (i + 2))
      (ent v (j + 1) (i + 2)) (ent v (j + 1) (i + 1)) (ent v (j + 1) i)
      (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _) (hlt _ _)
    rw [hu] at hrev
    exact hrev

lemma trans_neg_AD_iff {R C : ℕ} (v : Rect R C) {i j : ℕ} (hi : i + 1 < C) (hj : j + 1 < R) :
    AD (ent (trans_neg v)) i j ↔ AD (ent v) j i := by
  simp only [AD]
  rw [ent_trans_neg v (by omega) (by omega), ent_trans_neg v (by omega) (by omega)]
  have h1 := ent_lt4 v j (i + 1)
  have h2 := ent_lt4 v (j + 1) i
  omega

open Classical in
/-- `T R C = T C R` for all `R, C : ℕ` (transpose symmetry via `S4`). -/
theorem T_symm (R C : ℕ) : T R C = T C R := by
  rw [T_eq_card_goodR, T_eq_card_goodR]
  have e : { v : Rect R C // GoodR R C v } ≃ { v : Rect C R // GoodR C R v } :=
    { toFun := fun v => ⟨trans_neg v.1, trans_neg_goodR v.2⟩
      invFun := fun v => ⟨trans_neg v.1, trans_neg_goodR v.2⟩
      left_inv := fun v => Subtype.ext (trans_neg_invol v.1)
      right_inv := fun v => Subtype.ext (trans_neg_invol v.1) }
  exact Fintype.card_congr e


/-! ## Section 2: `R1` Local Rigidity & Period-3 `fDiag` -/

lemma rot180_MD_iff {R C : ℕ} (v : Rect R C) {i j : ℕ} (hi : i + 1 < R) (hj : j + 1 < C) :
    MD (ent (rot180 v)) (R - 2 - i) (C - 2 - j) ↔ MD (ent v) i j := by
  simp only [MD]
  rw [ent_rot180 v (by omega) (by omega), ent_rot180 v (by omega) (by omega)]
  have e1 : R - 1 - (R - 2 - i + 1) = i := by omega
  have e2 : C - 1 - (C - 2 - j + 1) = j := by omega
  have e3 : R - 1 - (R - 2 - i) = i + 1 := by omega
  have e4 : C - 1 - (C - 2 - j) = j + 1 := by omega
  rw [e1, e2, e3, e4]
  exact eq_comm

lemma trans_neg_MD_iff {R C : ℕ} (v : Rect R C) {i j : ℕ} (hi : i + 1 < C) (hj : j + 1 < R) :
    MD (ent (trans_neg v)) i j ↔ MD (ent v) j i := by
  simp only [MD]
  rw [ent_trans_neg v (by omega) (by omega), ent_trans_neg v (by omega) (by omega)]
  have h1 := ent_lt4 v (j + 1) (i + 1)
  have h2 := ent_lt4 v j i
  omega

def all4 (p:ℕ->Bool):Bool :=
 p 0 && p 1 && p 2 && p 3
def all3ne (x:ℕ) (p:ℕ->Bool):Bool :=
 (x == 0 || p 0) && (x == 1 || p 1) && (x == 2 || p 2) && (x == 3 || p 3)
def all2ne (x y:ℕ) (p:ℕ->Bool):Bool :=
 (x == 0 || y == 0 || p 0) && (x == 1 || y == 1 || p 1) &&
 (x == 2 || y == 2 || p 2) && (x == 3 || y == 3 || p 3)
lemma all4_elim {p:ℕ->Bool} (h:all4 p=true) {x:ℕ} (hx:x < 4):p x=true:=by
 simp only [all4,Bool.and_eq_true] at h
 rcases h with ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩
 match x with
 | 0=>exact h0
 | 1=>exact h1
 | 2=>exact h2
 | 3=>exact h3
 | _+4=>omega
lemma all3ne_elim {y:ℕ} {p:ℕ->Bool} (h:all3ne y p=true)
   {x:ℕ} (hx:x < 4) (hxy:x ≠ y):p x=true:=by
 simp only [all3ne,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
 rcases h with ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩
 match x with
 | 0=>exact h0.resolve_left hxy.symm
 | 1=>exact h1.resolve_left hxy.symm
 | 2=>exact h2.resolve_left hxy.symm
 | 3=>exact h3.resolve_left hxy.symm
 | _+4=>omega
lemma all2ne_elim {y z:ℕ} {p:ℕ->Bool} (h:all2ne y z p=true)
   {x:ℕ} (hx:x < 4) (hxy:x ≠ y) (hxz:x ≠ z):p x=true:=by
 simp only [all2ne,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
 rcases h with ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩
 match x with
 | 0=>rcases h0 with (rfl|rfl)|h0;exact absurd rfl hxy;exact absurd rfl hxz;exact h0
 | 1=>rcases h1 with (rfl|rfl)|h1;exact absurd rfl hxy;exact absurd rfl hxz;exact h1
 | 2=>rcases h2 with (rfl|rfl)|h2;exact absurd rfl hxy;exact absurd rfl hxz;exact h2
 | 3=>rcases h3 with (rfl|rfl)|h3;exact absurd rfl hxy;exact absurd rfl hxz;exact h3
 | _+4=>omega
lemma u2 {H W:ℕ} {g:ℕ->ℕ->ℕ} (hg:GoodRect H W g) (i j:ℕ)
   (hi:i+1 < H:=by omega) (hj:j+2 < W:=by omega) :
   ups6 (g i j) (g i (j+1)) (g i (j+2)) (g (i+1) (j+2)) (g (i+1) (j+1)) (g (i+1) j)=true :=
 hg.ups23 hi hj
lemma u3 {H W:ℕ} {g:ℕ->ℕ->ℕ} (hg:GoodRect H W g) (i j:ℕ)
   (hi:i+2 < H:=by omega) (hj:j+1 < W:=by omega) :
   ups6 (g i j) (g i (j+1)) (g (i+1) (j+1)) (g (i+2) (j+1)) (g (i+2) j) (g (i+1) j)=true :=
 hg.ups32 hi hj
lemma a4 {P:ℕ->Bool} (h:all4 P=true) {H W:ℕ} {g:ℕ->ℕ->ℕ}
   (hb : ∀ i < H,∀ j < W,g i j < 4) (r c:ℕ) (hr:r < H:=by omega) (hc:c < W:=by omega) :
   P (g r c)=true:=all4_elim h (hb r hr c hc)
lemma a3 {y:ℕ} {P:ℕ->Bool} (h:all3ne y P=true) {H W:ℕ} {g:ℕ->ℕ->ℕ}
   (hb : ∀ i < H,∀ j < W,g i j < 4) (r c:ℕ) (hne:g r c ≠ y)
   (hr:r < H:=by omega) (hc:c < W:=by omega) :
   P (g r c)=true:=all3ne_elim h (hb r hr c hc) hne
lemma a2 {y z:ℕ} {P:ℕ->Bool} (h:all2ne y z P=true) {H W:ℕ} {g:ℕ->ℕ->ℕ}
   (hb : ∀ i < H,∀ j < W,g i j < 4) (r c:ℕ) (h1:g r c ≠ y) (h2:g r c ≠ z)
   (hr:r < H:=by omega) (hc:c < W:=by omega) :
   P (g r c)=true:=all2ne_elim h (hb r hr c hc) h1 h2
lemma step_cond {c b:Bool} (h:(if !c then true else b)=true) (hc:c=true):b=true:=by
 rw [hc] at h;exact h
lemma step_c2 {c1 c2 b:Bool} (h:(if !(c1 && c2) then true else b)=true)
   (h1:c1=true) (h2:c2=true):b=true:=by
 rw [h1,h2] at h;exact h
lemma step_c3 {c1 c2 c3 b:Bool} (h:(if !(c1 && c2 && c3) then true else b)=true)
   (h1:c1=true) (h2:c2=true) (h3:c3=true):b=true:=by
 rw [h1,h2,h3] at h;exact h
lemma s1 {c b:Bool} (h:(if !c then true else b)=true) (hc:c=true):b=true:=step_cond h hc
lemma s2 {c1 c2 b:Bool} (h:(if !(c1 && c2) then true else b)=true) (h1:c1=true) (h2:c2=true):b=true:=step_c2 h h1 h2
lemma s3 {c1 c2 c3 b:Bool} (h:(if !(c1 && c2 && c3) then true else b)=true) (h1:c1=true) (h2:c2=true) (h3:c3=true):b=true:=step_c3 h h1 h2 h3
def L1_kernel:Bool :=
 let c2_2:=0
 all4 fun c2_3 =>
 all3ne c2_3 fun c3_2 =>
 all3ne 0 fun c3_3 =>
 all4 fun c2_1 =>
 all4 fun c3_1 =>
 if !(ups6 c2_1 c2_2 c2_3 c3_3 c3_2 c3_1) then true else
 all4 fun c2_4 =>
 all4 fun c3_4 =>
 if !(ups6 c2_2 c2_3 c2_4 c3_4 c3_3 c3_2) then true else
 all4 fun c1_2 =>
 all4 fun c1_3 =>
 if !(ups6 c1_2 c1_3 c2_3 c3_3 c3_2 c2_2) then true else
 all4 fun c1_1 =>
 if !(ups6 c1_1 c1_2 c1_3 c2_3 c2_2 c2_1 && ups6 c1_1 c1_2 c2_2 c3_2 c3_1 c2_1) then true else
 all4 fun c1_4 =>
 if !(ups6 c1_2 c1_3 c1_4 c2_4 c2_3 c2_2 && ups6 c1_3 c1_4 c2_4 c3_4 c3_3 c2_3) then true else
 all4 fun c4_2 =>
 all4 fun c4_3 =>
 if !(ups6 c2_2 c2_3 c3_3 c4_3 c4_2 c3_2) then true else
 all4 fun c4_1 =>
 if !(ups6 c3_1 c3_2 c3_3 c4_3 c4_2 c4_1 && ups6 c2_1 c2_2 c3_2 c4_2 c4_1 c3_1) then true else
 all4 fun c4_4 =>
 if !(ups6 c3_2 c3_3 c3_4 c4_4 c4_3 c4_2 && ups6 c2_3 c2_4 c3_4 c4_4 c4_3 c3_3) then true else
 all4 fun c2_0 =>
 all4 fun c3_0 =>
 if !(ups6 c2_0 c2_1 c2_2 c3_2 c3_1 c3_0) then true else
 all4 fun c1_0 =>
 if !(ups6 c1_0 c1_1 c1_2 c2_2 c2_1 c2_0 && ups6 c1_0 c1_1 c2_1 c3_1 c3_0 c2_0) then true else
 all4 fun c4_0 =>
 if !(ups6 c3_0 c3_1 c3_2 c4_2 c4_1 c4_0 && ups6 c2_0 c2_1 c3_1 c4_1 c4_0 c3_0) then true else
 all4 fun c2_5 =>
 all4 fun c3_5 =>
 if !(ups6 c2_3 c2_4 c2_5 c3_5 c3_4 c3_3) then true else
 all4 fun c1_5 =>
 if !(ups6 c1_3 c1_4 c1_5 c2_5 c2_4 c2_3 && ups6 c1_4 c1_5 c2_5 c3_5 c3_4 c2_4) then true else
 all4 fun c4_5 =>
 if !(ups6 c3_3 c3_4 c3_5 c4_5 c4_4 c4_3 && ups6 c2_4 c2_5 c3_5 c4_5 c4_4 c3_4) then true else
 all4 fun c0_2 =>
 all4 fun c0_3 =>
 if !(ups6 c0_2 c0_3 c1_3 c2_3 c2_2 c1_2) then true else
 all4 fun c0_1 =>
 if !(ups6 c0_1 c0_2 c0_3 c1_3 c1_2 c1_1 && ups6 c0_1 c0_2 c1_2 c2_2 c2_1 c1_1) then true else
 all4 fun c0_4 =>
 if !(ups6 c0_2 c0_3 c0_4 c1_4 c1_3 c1_2 && ups6 c0_3 c0_4 c1_4 c2_4 c2_3 c1_3) then true else
 all4 fun c0_0 =>
 if !(ups6 c0_0 c0_1 c0_2 c1_2 c1_1 c1_0 && ups6 c0_0 c0_1 c1_1 c2_1 c2_0 c1_0) then true else
 all4 fun c0_5 =>
 if !(ups6 c0_3 c0_4 c0_5 c1_5 c1_4 c1_3 && ups6 c0_4 c0_5 c1_5 c2_5 c2_4 c1_4) then true else
 all4 fun c5_2 =>
 all4 fun c5_3 =>
 if !(ups6 c3_2 c3_3 c4_3 c5_3 c5_2 c4_2) then true else
 all4 fun c5_1 =>
 if !(ups6 c4_1 c4_2 c4_3 c5_3 c5_2 c5_1 && ups6 c3_1 c3_2 c4_2 c5_2 c5_1 c4_1) then true else
 all4 fun c5_4 =>
 if !(ups6 c4_2 c4_3 c4_4 c5_4 c5_3 c5_2 && ups6 c3_3 c3_4 c4_4 c5_4 c5_3 c4_3) then true else
 all4 fun c5_0 =>
 if !(ups6 c4_0 c4_1 c4_2 c5_2 c5_1 c5_0 && ups6 c3_0 c3_1 c4_1 c5_1 c5_0 c4_0) then true else
 all4 fun c5_5 =>
 !(ups6 c4_3 c4_4 c4_5 c5_5 c5_4 c5_3 && ups6 c3_4 c3_5 c4_5 c5_5 c5_4 c4_4)
lemma L1_kernel_true:L1_kernel=true:=by decide
lemma L1_rect_zero {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 6,g i j < 4)
   (hg:GoodRect 6 6 g) (h22:g 2 2=0) (hnAD : ¬ AD g 2 2) (hnMD : ¬ MD g 2 2):False:=by
 have hnMD0:g 3 3 ≠ 0:=by simpa [MD,h22] using hnMD
 have h:=L1_kernel_true
 unfold L1_kernel at h
 dsimp only at h
 have h:=a4 h hb 2 3
 have h:=a3 h hb 3 2 hnAD
 have h:=a3 h hb 3 3 hnMD0
 have h:=a4 h hb 2 1
 have h:=a4 h hb 3 1
 have h:=s1 h (by have t:=u2 hg (2) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 2 4
 have h:=a4 h hb 3 4
 have h:=s1 h (by have t:=u2 hg (2) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 1 2
 have h:=a4 h hb 1 3
 have h:=s1 h (by have t:=u3 hg (1) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 1 1
 have h:=s2 h (by have t:=u2 hg (1) (1);simp only [h22] at t;exact t) (by have t:=u3 hg (1) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 1 4
 have h:=s2 h (by have t:=u2 hg (1) (2);simp only [h22] at t;exact t) (u3 hg (1) (3))
 have h:=a4 h hb 4 2
 have h:=a4 h hb 4 3
 have h:=s1 h (by have t:=u3 hg (2) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 4 1
 have h:=s2 h (u2 hg (3) (1)) (by have t:=u3 hg (2) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 4 4
 have h:=s2 h (u2 hg (3) (2)) (u3 hg (2) (3))
 have h:=a4 h hb 2 0
 have h:=a4 h hb 3 0
 have h:=s1 h (by have t:=u2 hg (2) (0);simp only [h22] at t;exact t)
 have h:=a4 h hb 1 0
 have h:=s2 h (by have t:=u2 hg (1) (0);simp only [h22] at t;exact t) (u3 hg (1) (0))
 have h:=a4 h hb 4 0
 have h:=s2 h (u2 hg (3) (0)) (u3 hg (2) (0))
 have h:=a4 h hb 2 5
 have h:=a4 h hb 3 5
 have h:=s1 h (u2 hg (2) (3))
 have h:=a4 h hb 1 5
 have h:=s2 h (u2 hg (1) (3)) (u3 hg (1) (4))
 have h:=a4 h hb 4 5
 have h:=s2 h (u2 hg (3) (3)) (u3 hg (2) (4))
 have h:=a4 h hb 0 2
 have h:=a4 h hb 0 3
 have h:=s1 h (by have t:=u3 hg (0) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 1
 have h:=s2 h (u2 hg (0) (1)) (by have t:=u3 hg (0) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 4
 have h:=s2 h (u2 hg (0) (2)) (u3 hg (0) (3))
 have h:=a4 h hb 0 0
 have h:=s2 h (u2 hg (0) (0)) (u3 hg (0) (0))
 have h:=a4 h hb 0 5
 have h:=s2 h (u2 hg (0) (3)) (u3 hg (0) (4))
 have h:=a4 h hb 5 2
 have h:=a4 h hb 5 3
 have h:=s1 h (u3 hg (3) (2))
 have h:=a4 h hb 5 1
 have h:=s2 h (u2 hg (4) (1)) (u3 hg (3) (1))
 have h:=a4 h hb 5 4
 have h:=s2 h (u2 hg (4) (2)) (u3 hg (3) (3))
 have h:=a4 h hb 5 0
 have h:=s2 h (u2 hg (4) (0)) (u3 hg (3) (0))
 have h:=a4 h hb 5 5
 have hc_23_4_3:=(u2 hg (4) (3))
 have hc_32_3_4:=(u3 hg (3) (4))
 rw [hc_23_4_3,hc_32_3_4] at h
 exact Bool.false_ne_true h
def L2_kernel:Bool :=
 let c2_2:=0
 all4 fun c2_3 =>
 let c3_2:=c2_3
 let c3_4:=c2_3
 all4 fun c2_4 =>
 all2ne 0 c2_4 fun c3_3 =>
 if !(ups6 c2_2 c2_3 c2_4 c3_4 c3_3 c3_2) then true else
 all4 fun c2_1 =>
 all4 fun c3_1 =>
 if !(ups6 c2_1 c2_2 c2_3 c3_3 c3_2 c3_1) then true else
 all4 fun c2_5 =>
 all4 fun c3_5 =>
 if !(ups6 c2_3 c2_4 c2_5 c3_5 c3_4 c3_3) then true else
 all4 fun c2_0 =>
 all4 fun c3_0 =>
 if !(ups6 c2_0 c2_1 c2_2 c3_2 c3_1 c3_0) then true else
 all4 fun c2_6 =>
 all4 fun c3_6 =>
 if !(ups6 c2_4 c2_5 c2_6 c3_6 c3_5 c3_4) then true else
 all4 fun c1_2 =>
 all4 fun c1_3 =>
 if !(ups6 c1_2 c1_3 c2_3 c3_3 c3_2 c2_2) then true else
 all4 fun c1_4 =>
 if !(ups6 c1_2 c1_3 c1_4 c2_4 c2_3 c2_2 && ups6 c1_3 c1_4 c2_4 c3_4 c3_3 c2_3) then true else
 all4 fun c1_1 =>
 if !(ups6 c1_1 c1_2 c1_3 c2_3 c2_2 c2_1 && ups6 c1_1 c1_2 c2_2 c3_2 c3_1 c2_1) then true else
 all4 fun c1_5 =>
 if !(ups6 c1_3 c1_4 c1_5 c2_5 c2_4 c2_3 && ups6 c1_4 c1_5 c2_5 c3_5 c3_4 c2_4) then true else
 all4 fun c1_0 =>
 if !(ups6 c1_0 c1_1 c1_2 c2_2 c2_1 c2_0 && ups6 c1_0 c1_1 c2_1 c3_1 c3_0 c2_0) then true else
 all4 fun c1_6 =>
 if !(ups6 c1_4 c1_5 c1_6 c2_6 c2_5 c2_4 && ups6 c1_5 c1_6 c2_6 c3_6 c3_5 c2_5) then true else
 all4 fun c4_2 =>
 all4 fun c4_3 =>
 if !(ups6 c2_2 c2_3 c3_3 c4_3 c4_2 c3_2) then true else
 all4 fun c4_4 =>
 if !(ups6 c3_2 c3_3 c3_4 c4_4 c4_3 c4_2 && ups6 c2_3 c2_4 c3_4 c4_4 c4_3 c3_3) then true else
 all4 fun c4_1 =>
 if !(ups6 c3_1 c3_2 c3_3 c4_3 c4_2 c4_1 && ups6 c2_1 c2_2 c3_2 c4_2 c4_1 c3_1) then true else
 all4 fun c4_5 =>
 if !(ups6 c3_3 c3_4 c3_5 c4_5 c4_4 c4_3 && ups6 c2_4 c2_5 c3_5 c4_5 c4_4 c3_4) then true else
 all4 fun c4_0 =>
 if !(ups6 c3_0 c3_1 c3_2 c4_2 c4_1 c4_0 && ups6 c2_0 c2_1 c3_1 c4_1 c4_0 c3_0) then true else
 all4 fun c4_6 =>
 if !(ups6 c3_4 c3_5 c3_6 c4_6 c4_5 c4_4 && ups6 c2_5 c2_6 c3_6 c4_6 c4_5 c3_5) then true else
 all4 fun c0_2 =>
 all4 fun c0_3 =>
 if !(ups6 c0_2 c0_3 c1_3 c2_3 c2_2 c1_2) then true else
 all4 fun c0_4 =>
 if !(ups6 c0_2 c0_3 c0_4 c1_4 c1_3 c1_2 && ups6 c0_3 c0_4 c1_4 c2_4 c2_3 c1_3) then true else
 all4 fun c0_1 =>
 if !(ups6 c0_1 c0_2 c0_3 c1_3 c1_2 c1_1 && ups6 c0_1 c0_2 c1_2 c2_2 c2_1 c1_1) then true else
 all4 fun c0_5 =>
 if !(ups6 c0_3 c0_4 c0_5 c1_5 c1_4 c1_3 && ups6 c0_4 c0_5 c1_5 c2_5 c2_4 c1_4) then true else
 all4 fun c0_0 =>
 if !(ups6 c0_0 c0_1 c0_2 c1_2 c1_1 c1_0 && ups6 c0_0 c0_1 c1_1 c2_1 c2_0 c1_0) then true else
 all4 fun c0_6 =>
 if !(ups6 c0_4 c0_5 c0_6 c1_6 c1_5 c1_4 && ups6 c0_5 c0_6 c1_6 c2_6 c2_5 c1_5) then true else
 all4 fun c5_2 =>
 all4 fun c5_3 =>
 if !(ups6 c3_2 c3_3 c4_3 c5_3 c5_2 c4_2) then true else
 all4 fun c5_4 =>
 if !(ups6 c4_2 c4_3 c4_4 c5_4 c5_3 c5_2 && ups6 c3_3 c3_4 c4_4 c5_4 c5_3 c4_3) then true else
 all4 fun c5_1 =>
 if !(ups6 c4_1 c4_2 c4_3 c5_3 c5_2 c5_1 && ups6 c3_1 c3_2 c4_2 c5_2 c5_1 c4_1) then true else
 all4 fun c5_5 =>
 if !(ups6 c4_3 c4_4 c4_5 c5_5 c5_4 c5_3 && ups6 c3_4 c3_5 c4_5 c5_5 c5_4 c4_4) then true else
 all4 fun c5_0 =>
 if !(ups6 c4_0 c4_1 c4_2 c5_2 c5_1 c5_0 && ups6 c3_0 c3_1 c4_1 c5_1 c5_0 c4_0) then true else
 all4 fun c5_6 =>
 !(ups6 c4_4 c4_5 c4_6 c5_6 c5_5 c5_4 && ups6 c3_5 c3_6 c4_6 c5_6 c5_5 c4_5)
lemma L2_kernel_true:L2_kernel=true:=by decide
lemma L2_rect_zero {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 7,g i j < 4)
   (hg:GoodRect 6 7 g) (h22:g 2 2=0)
   (hAD22:AD g 2 2) (hnMD22 : ¬ MD g 2 2)
   (hMD23:MD g 2 3) (hnAD23 : ¬ AD g 2 3):False:=by
 have hnMD0:g 3 3 ≠ 0:=by simpa [MD,h22] using hnMD22
 have h32:g 3 2=g 2 3:=hAD22
 have h34:g 3 4=g 2 3:=hMD23
 have h:=L2_kernel_true
 unfold L2_kernel at h
 dsimp only at h
 have h:=a4 h hb 2 3
 have h:=a4 h hb 2 4
 have h:=a2 h hb 3 3 hnMD0 hnAD23
 have h:=s1 h (by have t:=u2 hg (2) (2);simp only [h22,h34,h32] at t;exact t)
 have h:=a4 h hb 2 1
 have h:=a4 h hb 3 1
 have h:=s1 h (by have t:=u2 hg (2) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 2 5
 have h:=a4 h hb 3 5
 have h:=s1 h (by have t:=u2 hg (2) (3);simp only [h34] at t;exact t)
 have h:=a4 h hb 2 0
 have h:=a4 h hb 3 0
 have h:=s1 h (by have t:=u2 hg (2) (0);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 2 6
 have h:=a4 h hb 3 6
 have h:=s1 h (by have t:=u2 hg (2) (4);simp only [h34] at t;exact t)
 have h:=a4 h hb 1 2
 have h:=a4 h hb 1 3
 have h:=s1 h (by have t:=u3 hg (1) (2);simp only [h32,h22] at t;exact t)
 have h:=a4 h hb 1 4
 have h:=s2 h (by have t:=u2 hg (1) (2);simp only [h22] at t;exact t) (by have t:=u3 hg (1) (3);simp only [h34] at t;exact t)
 have h:=a4 h hb 1 1
 have h:=s2 h (by have t:=u2 hg (1) (1);simp only [h22] at t;exact t) (by have t:=u3 hg (1) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 1 5
 have h:=s2 h (u2 hg (1) (3)) (by have t:=u3 hg (1) (4);simp only [h34] at t;exact t)
 have h:=a4 h hb 1 0
 have h:=s2 h (by have t:=u2 hg (1) (0);simp only [h22] at t;exact t) (u3 hg (1) (0))
 have h:=a4 h hb 1 6
 have h:=s2 h (u2 hg (1) (4)) (u3 hg (1) (5))
 have h:=a4 h hb 4 2
 have h:=a4 h hb 4 3
 have h:=s1 h (by have t:=u3 hg (2) (2);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 4
 have h:=s2 h (by have t:=u2 hg (3) (2);simp only [h32,h34] at t;exact t) (by have t:=u3 hg (2) (3);simp only [h34] at t;exact t)
 have h:=a4 h hb 4 1
 have h:=s2 h (by have t:=u2 hg (3) (1);simp only [h32] at t;exact t) (by have t:=u3 hg (2) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 5
 have h:=s2 h (by have t:=u2 hg (3) (3);simp only [h34] at t;exact t) (by have t:=u3 hg (2) (4);simp only [h34] at t;exact t)
 have h:=a4 h hb 4 0
 have h:=s2 h (by have t:=u2 hg (3) (0);simp only [h32] at t;exact t) (u3 hg (2) (0))
 have h:=a4 h hb 4 6
 have h:=s2 h (by have t:=u2 hg (3) (4);simp only [h34] at t;exact t) (u3 hg (2) (5))
 have h:=a4 h hb 0 2
 have h:=a4 h hb 0 3
 have h:=s1 h (by have t:=u3 hg (0) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 4
 have h:=s2 h (u2 hg (0) (2)) (u3 hg (0) (3))
 have h:=a4 h hb 0 1
 have h:=s2 h (u2 hg (0) (1)) (by have t:=u3 hg (0) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 5
 have h:=s2 h (u2 hg (0) (3)) (u3 hg (0) (4))
 have h:=a4 h hb 0 0
 have h:=s2 h (u2 hg (0) (0)) (u3 hg (0) (0))
 have h:=a4 h hb 0 6
 have h:=s2 h (u2 hg (0) (4)) (u3 hg (0) (5))
 have h:=a4 h hb 5 2
 have h:=a4 h hb 5 3
 have h:=s1 h (by have t:=u3 hg (3) (2);simp only [h32] at t;exact t)
 have h:=a4 h hb 5 4
 have h:=s2 h (u2 hg (4) (2)) (by have t:=u3 hg (3) (3);simp only [h34] at t;exact t)
 have h:=a4 h hb 5 1
 have h:=s2 h (u2 hg (4) (1)) (by have t:=u3 hg (3) (1);simp only [h32] at t;exact t)
 have h:=a4 h hb 5 5
 have h:=s2 h (u2 hg (4) (3)) (by have t:=u3 hg (3) (4);simp only [h34] at t;exact t)
 have h:=a4 h hb 5 0
 have h:=s2 h (u2 hg (4) (0)) (u3 hg (3) (0))
 have h:=a4 h hb 5 6
 have hc_23_4_4:=(u2 hg (4) (4))
 have hc_32_3_5:=(u3 hg (3) (5))
 rw [hc_23_4_4,hc_32_3_5] at h
 exact Bool.false_ne_true h
def L2p_kernel:Bool :=
 let c2_2:=0
 all4 fun c2_3 =>
 all3ne 0 fun c2_4 =>
 let c3_2:=c2_3
 let c3_3:=c2_4
 let c3_4:=c2_3
 if !(ups6 c2_2 c2_3 c2_4 c3_4 c3_3 c3_2) then true else
 all3ne c2_3 fun c2_5 =>
 let c3_5:=c2_4
 if !(ups6 c2_3 c2_4 c2_5 c3_5 c3_4 c3_3) then true else
 all4 fun c2_1 =>
 all4 fun c3_1 =>
 if !(ups6 c2_1 c2_2 c2_3 c3_3 c3_2 c3_1) then true else
 all4 fun c2_6 =>
 all4 fun c3_6 =>
 if !(ups6 c2_4 c2_5 c2_6 c3_6 c3_5 c3_4) then true else
 all4 fun c2_0 =>
 all4 fun c3_0 =>
 if !(ups6 c2_0 c2_1 c2_2 c3_2 c3_1 c3_0) then true else
 all4 fun c2_7 =>
 all4 fun c3_7 =>
 if !(ups6 c2_5 c2_6 c2_7 c3_7 c3_6 c3_5) then true else
 all4 fun c1_2 =>
 all4 fun c1_3 =>
 if !(ups6 c1_2 c1_3 c2_3 c3_3 c3_2 c2_2) then true else
 all4 fun c1_4 =>
 if !(ups6 c1_2 c1_3 c1_4 c2_4 c2_3 c2_2 && ups6 c1_3 c1_4 c2_4 c3_4 c3_3 c2_3) then true else
 all4 fun c1_5 =>
 if !(ups6 c1_3 c1_4 c1_5 c2_5 c2_4 c2_3 && ups6 c1_4 c1_5 c2_5 c3_5 c3_4 c2_4) then true else
 all4 fun c1_1 =>
 if !(ups6 c1_1 c1_2 c1_3 c2_3 c2_2 c2_1 && ups6 c1_1 c1_2 c2_2 c3_2 c3_1 c2_1) then true else
 all4 fun c1_6 =>
 if !(ups6 c1_4 c1_5 c1_6 c2_6 c2_5 c2_4 && ups6 c1_5 c1_6 c2_6 c3_6 c3_5 c2_5) then true else
 all4 fun c1_0 =>
 if !(ups6 c1_0 c1_1 c1_2 c2_2 c2_1 c2_0 && ups6 c1_0 c1_1 c2_1 c3_1 c3_0 c2_0) then true else
 all4 fun c1_7 =>
 if !(ups6 c1_5 c1_6 c1_7 c2_7 c2_6 c2_5 && ups6 c1_6 c1_7 c2_7 c3_7 c3_6 c2_6) then true else
 all4 fun c4_2 =>
 all4 fun c4_3 =>
 if !(ups6 c2_2 c2_3 c3_3 c4_3 c4_2 c3_2) then true else
 all4 fun c4_4 =>
 if !(ups6 c3_2 c3_3 c3_4 c4_4 c4_3 c4_2 && ups6 c2_3 c2_4 c3_4 c4_4 c4_3 c3_3) then true else
 all4 fun c4_5 =>
 if !(ups6 c3_3 c3_4 c3_5 c4_5 c4_4 c4_3 && ups6 c2_4 c2_5 c3_5 c4_5 c4_4 c3_4) then true else
 all4 fun c4_1 =>
 if !(ups6 c3_1 c3_2 c3_3 c4_3 c4_2 c4_1 && ups6 c2_1 c2_2 c3_2 c4_2 c4_1 c3_1) then true else
 all4 fun c4_6 =>
 if !(ups6 c3_4 c3_5 c3_6 c4_6 c4_5 c4_4 && ups6 c2_5 c2_6 c3_6 c4_6 c4_5 c3_5) then true else
 all4 fun c4_0 =>
 if !(ups6 c3_0 c3_1 c3_2 c4_2 c4_1 c4_0 && ups6 c2_0 c2_1 c3_1 c4_1 c4_0 c3_0) then true else
 all4 fun c4_7 =>
 if !(ups6 c3_5 c3_6 c3_7 c4_7 c4_6 c4_5 && ups6 c2_6 c2_7 c3_7 c4_7 c4_6 c3_6) then true else
 all4 fun c0_2 =>
 all4 fun c0_3 =>
 if !(ups6 c0_2 c0_3 c1_3 c2_3 c2_2 c1_2) then true else
 all4 fun c0_4 =>
 if !(ups6 c0_2 c0_3 c0_4 c1_4 c1_3 c1_2 && ups6 c0_3 c0_4 c1_4 c2_4 c2_3 c1_3) then true else
 all4 fun c0_5 =>
 if !(ups6 c0_3 c0_4 c0_5 c1_5 c1_4 c1_3 && ups6 c0_4 c0_5 c1_5 c2_5 c2_4 c1_4) then true else
 all4 fun c0_1 =>
 if !(ups6 c0_1 c0_2 c0_3 c1_3 c1_2 c1_1 && ups6 c0_1 c0_2 c1_2 c2_2 c2_1 c1_1) then true else
 all4 fun c0_6 =>
 if !(ups6 c0_4 c0_5 c0_6 c1_6 c1_5 c1_4 && ups6 c0_5 c0_6 c1_6 c2_6 c2_5 c1_5) then true else
 all4 fun c0_0 =>
 if !(ups6 c0_0 c0_1 c0_2 c1_2 c1_1 c1_0 && ups6 c0_0 c0_1 c1_1 c2_1 c2_0 c1_0) then true else
 all4 fun c0_7 =>
 if !(ups6 c0_5 c0_6 c0_7 c1_7 c1_6 c1_5 && ups6 c0_6 c0_7 c1_7 c2_7 c2_6 c1_6) then true else
 all4 fun c5_2 =>
 all4 fun c5_3 =>
 if !(ups6 c3_2 c3_3 c4_3 c5_3 c5_2 c4_2) then true else
 all4 fun c5_4 =>
 if !(ups6 c4_2 c4_3 c4_4 c5_4 c5_3 c5_2 && ups6 c3_3 c3_4 c4_4 c5_4 c5_3 c4_3) then true else
 all4 fun c5_5 =>
 if !(ups6 c4_3 c4_4 c4_5 c5_5 c5_4 c5_3 && ups6 c3_4 c3_5 c4_5 c5_5 c5_4 c4_4) then true else
 all4 fun c5_1 =>
 if !(ups6 c4_1 c4_2 c4_3 c5_3 c5_2 c5_1 && ups6 c3_1 c3_2 c4_2 c5_2 c5_1 c4_1) then true else
 all4 fun c5_6 =>
 if !(ups6 c4_4 c4_5 c4_6 c5_6 c5_5 c5_4 && ups6 c3_5 c3_6 c4_6 c5_6 c5_5 c4_5) then true else
 all4 fun c5_0 =>
 if !(ups6 c4_0 c4_1 c4_2 c5_2 c5_1 c5_0 && ups6 c3_0 c3_1 c4_1 c5_1 c5_0 c4_0) then true else
 all4 fun c5_7 =>
 !(ups6 c4_5 c4_6 c4_7 c5_7 c5_6 c5_5 && ups6 c3_6 c3_7 c4_7 c5_7 c5_6 c4_6)
lemma L2p_kernel_true:L2p_kernel=true:=by decide
lemma L2p_rect_zero {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 8,g i j < 4)
   (hg:GoodRect 6 8 g) (h22:g 2 2=0)
   (hAD22:AD g 2 2) (hnMD22 : ¬ MD g 2 2)
   (hAD23:AD g 2 3) (hMD23:MD g 2 3)
   (hMD24:MD g 2 4) (hnAD24 : ¬ AD g 2 4):False:=by
 have hn24:g 2 4 ≠ 0:=by intro heq;apply hnMD22;rw [MD,h22,hAD23];exact heq
 have hn25:g 2 5 ≠ g 2 3:=by intro heq;apply hnAD24;rw [AD,hMD23];exact heq.symm
 have h32:g 3 2=g 2 3:=hAD22
 have h33:g 3 3=g 2 4:=hAD23
 have h34:g 3 4=g 2 3:=hMD23
 have h35:g 3 5=g 2 4:=hMD24
 have h:=L2p_kernel_true
 unfold L2p_kernel at h
 dsimp only at h
 have h:=a4 h hb 2 3
 have h:=a3 h hb 2 4 hn24
 have h:=s1 h (by have t:=u2 hg (2) (2);simp only [h22,h34,h33,h32] at t;exact t)
 have h:=a3 h hb 2 5 hn25
 have h:=s1 h (by have t:=u2 hg (2) (3);simp only [h35,h34,h33] at t;exact t)
 have h:=a4 h hb 2 1
 have h:=a4 h hb 3 1
 have h:=s1 h (by have t:=u2 hg (2) (1);simp only [h22,h33,h32] at t;exact t)
 have h:=a4 h hb 2 6
 have h:=a4 h hb 3 6
 have h:=s1 h (by have t:=u2 hg (2) (4);simp only [h35,h34] at t;exact t)
 have h:=a4 h hb 2 0
 have h:=a4 h hb 3 0
 have h:=s1 h (by have t:=u2 hg (2) (0);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 2 7
 have h:=a4 h hb 3 7
 have h:=s1 h (by have t:=u2 hg (2) (5);simp only [h35] at t;exact t)
 have h:=a4 h hb 1 2
 have h:=a4 h hb 1 3
 have h:=s1 h (by have t:=u3 hg (1) (2);simp only [h33,h32,h22] at t;exact t)
 have h:=a4 h hb 1 4
 have h:=s2 h (by have t:=u2 hg (1) (2);simp only [h22] at t;exact t) (by have t:=u3 hg (1) (3);simp only [h34,h33] at t;exact t)
 have h:=a4 h hb 1 5
 have h:=s2 h (u2 hg (1) (3)) (by have t:=u3 hg (1) (4);simp only [h35,h34] at t;exact t)
 have h:=a4 h hb 1 1
 have h:=s2 h (by have t:=u2 hg (1) (1);simp only [h22] at t;exact t) (by have t:=u3 hg (1) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 1 6
 have h:=s2 h (u2 hg (1) (4)) (by have t:=u3 hg (1) (5);simp only [h35] at t;exact t)
 have h:=a4 h hb 1 0
 have h:=s2 h (by have t:=u2 hg (1) (0);simp only [h22] at t;exact t) (u3 hg (1) (0))
 have h:=a4 h hb 1 7
 have h:=s2 h (u2 hg (1) (5)) (u3 hg (1) (6))
 have h:=a4 h hb 4 2
 have h:=a4 h hb 4 3
 have h:=s1 h (by have t:=u3 hg (2) (2);simp only [h22,h33,h32] at t;exact t)
 have h:=a4 h hb 4 4
 have h:=s2 h (by have t:=u2 hg (3) (2);simp only [h32,h33,h34] at t;exact t) (by have t:=u3 hg (2) (3);simp only [h34,h33] at t;exact t)
 have h:=a4 h hb 4 5
 have h:=s2 h (by have t:=u2 hg (3) (3);simp only [h33,h34,h35] at t;exact t) (by have t:=u3 hg (2) (4);simp only [h35,h34] at t;exact t)
 have h:=a4 h hb 4 1
 have h:=s2 h (by have t:=u2 hg (3) (1);simp only [h32,h33] at t;exact t) (by have t:=u3 hg (2) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 6
 have h:=s2 h (by have t:=u2 hg (3) (4);simp only [h34,h35] at t;exact t) (by have t:=u3 hg (2) (5);simp only [h35] at t;exact t)
 have h:=a4 h hb 4 0
 have h:=s2 h (by have t:=u2 hg (3) (0);simp only [h32] at t;exact t) (u3 hg (2) (0))
 have h:=a4 h hb 4 7
 have h:=s2 h (by have t:=u2 hg (3) (5);simp only [h35] at t;exact t) (u3 hg (2) (6))
 have h:=a4 h hb 0 2
 have h:=a4 h hb 0 3
 have h:=s1 h (by have t:=u3 hg (0) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 4
 have h:=s2 h (u2 hg (0) (2)) (u3 hg (0) (3))
 have h:=a4 h hb 0 5
 have h:=s2 h (u2 hg (0) (3)) (u3 hg (0) (4))
 have h:=a4 h hb 0 1
 have h:=s2 h (u2 hg (0) (1)) (by have t:=u3 hg (0) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 6
 have h:=s2 h (u2 hg (0) (4)) (u3 hg (0) (5))
 have h:=a4 h hb 0 0
 have h:=s2 h (u2 hg (0) (0)) (u3 hg (0) (0))
 have h:=a4 h hb 0 7
 have h:=s2 h (u2 hg (0) (5)) (u3 hg (0) (6))
 have h:=a4 h hb 5 2
 have h:=a4 h hb 5 3
 have h:=s1 h (by have t:=u3 hg (3) (2);simp only [h32,h33] at t;exact t)
 have h:=a4 h hb 5 4
 have h:=s2 h (u2 hg (4) (2)) (by have t:=u3 hg (3) (3);simp only [h33,h34] at t;exact t)
 have h:=a4 h hb 5 5
 have h:=s2 h (u2 hg (4) (3)) (by have t:=u3 hg (3) (4);simp only [h34,h35] at t;exact t)
 have h:=a4 h hb 5 1
 have h:=s2 h (u2 hg (4) (1)) (by have t:=u3 hg (3) (1);simp only [h32] at t;exact t)
 have h:=a4 h hb 5 6
 have h:=s2 h (u2 hg (4) (4)) (by have t:=u3 hg (3) (5);simp only [h35] at t;exact t)
 have h:=a4 h hb 5 0
 have h:=s2 h (u2 hg (4) (0)) (u3 hg (3) (0))
 have h:=a4 h hb 5 7
 have hc_23_4_5:=(u2 hg (4) (5))
 have hc_32_3_6:=(u3 hg (3) (6))
 rw [hc_23_4_5,hc_32_3_6] at h
 exact Bool.false_ne_true h
def L2b_kernel:Bool :=
 let c2_2:=0
 all4 fun c2_3 =>
 let c3_2:=c2_3
 all3ne 0 fun c3_3 =>
 let c4_2:=c3_3
 let c4_3:=c3_2
 if !(ups6 c2_2 c2_3 c3_3 c4_3 c4_2 c3_2) then true else
 all3ne c4_3 fun c3_4 =>
 let c4_4:=c3_3
 if !(ups6 c3_2 c3_3 c3_4 c4_4 c4_3 c4_2) then true else
 all4 fun c2_4 =>
 if !(ups6 c2_2 c2_3 c2_4 c3_4 c3_3 c3_2 && ups6 c2_3 c2_4 c3_4 c4_4 c4_3 c3_3) then true else
 all4 fun c2_1 =>
 all4 fun c3_1 =>
 if !(ups6 c2_1 c2_2 c2_3 c3_3 c3_2 c3_1) then true else
 all4 fun c4_1 =>
 if !(ups6 c3_1 c3_2 c3_3 c4_3 c4_2 c4_1 && ups6 c2_1 c2_2 c3_2 c4_2 c4_1 c3_1) then true else
 all4 fun c2_5 =>
 all4 fun c3_5 =>
 if !(ups6 c2_3 c2_4 c2_5 c3_5 c3_4 c3_3) then true else
 all4 fun c4_5 =>
 if !(ups6 c3_3 c3_4 c3_5 c4_5 c4_4 c4_3 && ups6 c2_4 c2_5 c3_5 c4_5 c4_4 c3_4) then true else
 all4 fun c1_2 =>
 all4 fun c1_3 =>
 if !(ups6 c1_2 c1_3 c2_3 c3_3 c3_2 c2_2) then true else
 all4 fun c1_4 =>
 if !(ups6 c1_2 c1_3 c1_4 c2_4 c2_3 c2_2 && ups6 c1_3 c1_4 c2_4 c3_4 c3_3 c2_3) then true else
 all4 fun c1_1 =>
 if !(ups6 c1_1 c1_2 c1_3 c2_3 c2_2 c2_1 && ups6 c1_1 c1_2 c2_2 c3_2 c3_1 c2_1) then true else
 all4 fun c1_5 =>
 if !(ups6 c1_3 c1_4 c1_5 c2_5 c2_4 c2_3 && ups6 c1_4 c1_5 c2_5 c3_5 c3_4 c2_4) then true else
 all4 fun c5_2 =>
 all4 fun c5_3 =>
 if !(ups6 c3_2 c3_3 c4_3 c5_3 c5_2 c4_2) then true else
 all4 fun c5_4 =>
 if !(ups6 c4_2 c4_3 c4_4 c5_4 c5_3 c5_2 && ups6 c3_3 c3_4 c4_4 c5_4 c5_3 c4_3) then true else
 all4 fun c5_1 =>
 if !(ups6 c4_1 c4_2 c4_3 c5_3 c5_2 c5_1 && ups6 c3_1 c3_2 c4_2 c5_2 c5_1 c4_1) then true else
 all4 fun c5_5 =>
 if !(ups6 c4_3 c4_4 c4_5 c5_5 c5_4 c5_3 && ups6 c3_4 c3_5 c4_5 c5_5 c5_4 c4_4) then true else
 all4 fun c2_0 =>
 all4 fun c3_0 =>
 if !(ups6 c2_0 c2_1 c2_2 c3_2 c3_1 c3_0) then true else
 all4 fun c4_0 =>
 if !(ups6 c3_0 c3_1 c3_2 c4_2 c4_1 c4_0 && ups6 c2_0 c2_1 c3_1 c4_1 c4_0 c3_0) then true else
 all4 fun c1_0 =>
 if !(ups6 c1_0 c1_1 c1_2 c2_2 c2_1 c2_0 && ups6 c1_0 c1_1 c2_1 c3_1 c3_0 c2_0) then true else
 all4 fun c5_0 =>
 if !(ups6 c4_0 c4_1 c4_2 c5_2 c5_1 c5_0 && ups6 c3_0 c3_1 c4_1 c5_1 c5_0 c4_0) then true else
 all4 fun c2_6 =>
 all4 fun c3_6 =>
 if !(ups6 c2_4 c2_5 c2_6 c3_6 c3_5 c3_4) then true else
 all4 fun c4_6 =>
 if !(ups6 c3_4 c3_5 c3_6 c4_6 c4_5 c4_4 && ups6 c2_5 c2_6 c3_6 c4_6 c4_5 c3_5) then true else
 all4 fun c1_6 =>
 if !(ups6 c1_4 c1_5 c1_6 c2_6 c2_5 c2_4 && ups6 c1_5 c1_6 c2_6 c3_6 c3_5 c2_5) then true else
 all4 fun c5_6 =>
 if !(ups6 c4_4 c4_5 c4_6 c5_6 c5_5 c5_4 && ups6 c3_5 c3_6 c4_6 c5_6 c5_5 c4_5) then true else
 all4 fun c0_2 =>
 all4 fun c0_3 =>
 if !(ups6 c0_2 c0_3 c1_3 c2_3 c2_2 c1_2) then true else
 all4 fun c0_4 =>
 if !(ups6 c0_2 c0_3 c0_4 c1_4 c1_3 c1_2 && ups6 c0_3 c0_4 c1_4 c2_4 c2_3 c1_3) then true else
 all4 fun c0_1 =>
 if !(ups6 c0_1 c0_2 c0_3 c1_3 c1_2 c1_1 && ups6 c0_1 c0_2 c1_2 c2_2 c2_1 c1_1) then true else
 all4 fun c0_5 =>
 if !(ups6 c0_3 c0_4 c0_5 c1_5 c1_4 c1_3 && ups6 c0_4 c0_5 c1_5 c2_5 c2_4 c1_4) then true else
 all4 fun c0_0 =>
 if !(ups6 c0_0 c0_1 c0_2 c1_2 c1_1 c1_0 && ups6 c0_0 c0_1 c1_1 c2_1 c2_0 c1_0) then true else
 all4 fun c0_6 =>
 if !(ups6 c0_4 c0_5 c0_6 c1_6 c1_5 c1_4 && ups6 c0_5 c0_6 c1_6 c2_6 c2_5 c1_5) then true else
 all4 fun c6_2 =>
 all4 fun c6_3 =>
 if !(ups6 c4_2 c4_3 c5_3 c6_3 c6_2 c5_2) then true else
 all4 fun c6_4 =>
 if !(ups6 c5_2 c5_3 c5_4 c6_4 c6_3 c6_2 && ups6 c4_3 c4_4 c5_4 c6_4 c6_3 c5_3) then true else
 all4 fun c6_1 =>
 if !(ups6 c5_1 c5_2 c5_3 c6_3 c6_2 c6_1 && ups6 c4_1 c4_2 c5_2 c6_2 c6_1 c5_1) then true else
 all4 fun c6_5 =>
 if !(ups6 c5_3 c5_4 c5_5 c6_5 c6_4 c6_3 && ups6 c4_4 c4_5 c5_5 c6_5 c6_4 c5_4) then true else
 all4 fun c6_0 =>
 if !(ups6 c5_0 c5_1 c5_2 c6_2 c6_1 c6_0 && ups6 c4_0 c4_1 c5_1 c6_1 c6_0 c5_0) then true else
 all4 fun c6_6 =>
 !(ups6 c5_4 c5_5 c5_6 c6_6 c6_5 c6_4 && ups6 c4_5 c4_6 c5_6 c6_6 c6_5 c5_5)
lemma L2b_kernel_true:L2b_kernel=true:=by decide
lemma L2b_rect_zero {g:ℕ->ℕ->ℕ} (hb : ∀ i < 7,∀ j < 7,g i j < 4)
   (hg:GoodRect 7 7 g) (h22:g 2 2=0)
   (hAD22:AD g 2 2) (hnMD22 : ¬ MD g 2 2)
   (hAD32:AD g 3 2) (hMD32:MD g 3 2)
   (hMD33:MD g 3 3) (hnAD33 : ¬ AD g 3 3):False:=by
 have hn33:g 3 3 ≠ 0:=by simpa [MD,h22] using hnMD22
 have h32:g 3 2=g 2 3:=hAD22
 have h42:g 4 2=g 3 3:=hAD32
 have h43:g 4 3=g 2 3:=hMD32.trans h32
 have h44:g 4 4=g 3 3:=hMD33
 have hn34:g 3 4 ≠ g 2 3:=by intro heq;apply hnAD33;rw [AD,h43,heq]
 have h:=L2b_kernel_true
 unfold L2b_kernel at h
 dsimp only at h
 have h:=a4 h hb 2 3
 have h:=a3 h hb 3 3 hn33
 have h:=s1 h (by have t:=u3 hg (2) (2);simp only [h22,h43,h42,h32] at t;exact t)
 have h:=a3 h hb 3 4 hn34
 have h:=s1 h (by have t:=u2 hg (3) (2);simp only [h32,h44,h43,h42] at t;exact t)
 have h:=a4 h hb 2 4
 have h:=s2 h (by have t:=u2 hg (2) (2);simp only [h22,h32] at t;exact t) (by have t:=u3 hg (2) (3);simp only [h44,h43] at t;exact t)
 have h:=a4 h hb 2 1
 have h:=a4 h hb 3 1
 have h:=s1 h (by have t:=u2 hg (2) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 1
 have h:=s2 h (by have t:=u2 hg (3) (1);simp only [h32,h43,h42] at t;exact t) (by have t:=u3 hg (2) (1);simp only [h22,h32,h42] at t;exact t)
 have h:=a4 h hb 2 5
 have h:=a4 h hb 3 5
 have h:=s1 h (u2 hg (2) (3))
 have h:=a4 h hb 4 5
 have h:=s2 h (by have t:=u2 hg (3) (3);simp only [h44,h43] at t;exact t) (by have t:=u3 hg (2) (4);simp only [h44] at t;exact t)
 have h:=a4 h hb 1 2
 have h:=a4 h hb 1 3
 have h:=s1 h (by have t:=u3 hg (1) (2);simp only [h32,h22] at t;exact t)
 have h:=a4 h hb 1 4
 have h:=s2 h (by have t:=u2 hg (1) (2);simp only [h22] at t;exact t) (u3 hg (1) (3))
 have h:=a4 h hb 1 1
 have h:=s2 h (by have t:=u2 hg (1) (1);simp only [h22] at t;exact t) (by have t:=u3 hg (1) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 1 5
 have h:=s2 h (u2 hg (1) (3)) (u3 hg (1) (4))
 have h:=a4 h hb 5 2
 have h:=a4 h hb 5 3
 have h:=s1 h (by have t:=u3 hg (3) (2);simp only [h32,h43,h42] at t;exact t)
 have h:=a4 h hb 5 4
 have h:=s2 h (by have t:=u2 hg (4) (2);simp only [h42,h43,h44] at t;exact t) (by have t:=u3 hg (3) (3);simp only [h44,h43] at t;exact t)
 have h:=a4 h hb 5 1
 have h:=s2 h (by have t:=u2 hg (4) (1);simp only [h42,h43] at t;exact t) (by have t:=u3 hg (3) (1);simp only [h32,h42] at t;exact t)
 have h:=a4 h hb 5 5
 have h:=s2 h (by have t:=u2 hg (4) (3);simp only [h43,h44] at t;exact t) (by have t:=u3 hg (3) (4);simp only [h44] at t;exact t)
 have h:=a4 h hb 2 0
 have h:=a4 h hb 3 0
 have h:=s1 h (by have t:=u2 hg (2) (0);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 0
 have h:=s2 h (by have t:=u2 hg (3) (0);simp only [h32,h42] at t;exact t) (u3 hg (2) (0))
 have h:=a4 h hb 1 0
 have h:=s2 h (by have t:=u2 hg (1) (0);simp only [h22] at t;exact t) (u3 hg (1) (0))
 have h:=a4 h hb 5 0
 have h:=s2 h (by have t:=u2 hg (4) (0);simp only [h42] at t;exact t) (u3 hg (3) (0))
 have h:=a4 h hb 2 6
 have h:=a4 h hb 3 6
 have h:=s1 h (u2 hg (2) (4))
 have h:=a4 h hb 4 6
 have h:=s2 h (by have t:=u2 hg (3) (4);simp only [h44] at t;exact t) (u3 hg (2) (5))
 have h:=a4 h hb 1 6
 have h:=s2 h (u2 hg (1) (4)) (u3 hg (1) (5))
 have h:=a4 h hb 5 6
 have h:=s2 h (by have t:=u2 hg (4) (4);simp only [h44] at t;exact t) (u3 hg (3) (5))
 have h:=a4 h hb 0 2
 have h:=a4 h hb 0 3
 have h:=s1 h (by have t:=u3 hg (0) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 4
 have h:=s2 h (u2 hg (0) (2)) (u3 hg (0) (3))
 have h:=a4 h hb 0 1
 have h:=s2 h (u2 hg (0) (1)) (by have t:=u3 hg (0) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 5
 have h:=s2 h (u2 hg (0) (3)) (u3 hg (0) (4))
 have h:=a4 h hb 0 0
 have h:=s2 h (u2 hg (0) (0)) (u3 hg (0) (0))
 have h:=a4 h hb 0 6
 have h:=s2 h (u2 hg (0) (4)) (u3 hg (0) (5))
 have h:=a4 h hb 6 2
 have h:=a4 h hb 6 3
 have h:=s1 h (by have t:=u3 hg (4) (2);simp only [h42,h43] at t;exact t)
 have h:=a4 h hb 6 4
 have h:=s2 h (u2 hg (5) (2)) (by have t:=u3 hg (4) (3);simp only [h43,h44] at t;exact t)
 have h:=a4 h hb 6 1
 have h:=s2 h (u2 hg (5) (1)) (by have t:=u3 hg (4) (1);simp only [h42] at t;exact t)
 have h:=a4 h hb 6 5
 have h:=s2 h (u2 hg (5) (3)) (by have t:=u3 hg (4) (4);simp only [h44] at t;exact t)
 have h:=a4 h hb 6 0
 have h:=s2 h (u2 hg (5) (0)) (u3 hg (4) (0))
 have h:=a4 h hb 6 6
 have hc_23_5_4:=(u2 hg (5) (4))
 have hc_32_4_5:=(u3 hg (4) (5))
 rw [hc_23_5_4,hc_32_4_5] at h
 exact Bool.false_ne_true h
def L2bm_kernel:Bool :=
 let c2_3:=0
 all4 fun c2_4 =>
 let c3_3:=c2_4
 all3ne 0 fun c3_4 =>
 let c4_3:=c3_4
 let c3_2:=c4_3
 let c4_4:=c3_3
 if !(ups6 c2_3 c2_4 c3_4 c4_4 c4_3 c3_3) then true else
 all3ne c3_3 fun c4_2 =>
 if !(ups6 c3_2 c3_3 c3_4 c4_4 c4_3 c4_2) then true else
 all4 fun c2_2 =>
 if !(ups6 c2_2 c2_3 c2_4 c3_4 c3_3 c3_2 && ups6 c2_2 c2_3 c3_3 c4_3 c4_2 c3_2) then true else
 all4 fun c2_5 =>
 all4 fun c3_5 =>
 if !(ups6 c2_3 c2_4 c2_5 c3_5 c3_4 c3_3) then true else
 all4 fun c4_5 =>
 if !(ups6 c3_3 c3_4 c3_5 c4_5 c4_4 c4_3 && ups6 c2_4 c2_5 c3_5 c4_5 c4_4 c3_4) then true else
 all4 fun c2_1 =>
 all4 fun c3_1 =>
 if !(ups6 c2_1 c2_2 c2_3 c3_3 c3_2 c3_1) then true else
 all4 fun c4_1 =>
 if !(ups6 c3_1 c3_2 c3_3 c4_3 c4_2 c4_1 && ups6 c2_1 c2_2 c3_2 c4_2 c4_1 c3_1) then true else
 all4 fun c1_3 =>
 all4 fun c1_4 =>
 if !(ups6 c1_3 c1_4 c2_4 c3_4 c3_3 c2_3) then true else
 all4 fun c1_2 =>
 if !(ups6 c1_2 c1_3 c1_4 c2_4 c2_3 c2_2 && ups6 c1_2 c1_3 c2_3 c3_3 c3_2 c2_2) then true else
 all4 fun c1_5 =>
 if !(ups6 c1_3 c1_4 c1_5 c2_5 c2_4 c2_3 && ups6 c1_4 c1_5 c2_5 c3_5 c3_4 c2_4) then true else
 all4 fun c1_1 =>
 if !(ups6 c1_1 c1_2 c1_3 c2_3 c2_2 c2_1 && ups6 c1_1 c1_2 c2_2 c3_2 c3_1 c2_1) then true else
 all4 fun c5_3 =>
 all4 fun c5_4 =>
 if !(ups6 c3_3 c3_4 c4_4 c5_4 c5_3 c4_3) then true else
 all4 fun c5_2 =>
 if !(ups6 c4_2 c4_3 c4_4 c5_4 c5_3 c5_2 && ups6 c3_2 c3_3 c4_3 c5_3 c5_2 c4_2) then true else
 all4 fun c5_5 =>
 if !(ups6 c4_3 c4_4 c4_5 c5_5 c5_4 c5_3 && ups6 c3_4 c3_5 c4_5 c5_5 c5_4 c4_4) then true else
 all4 fun c5_1 =>
 if !(ups6 c4_1 c4_2 c4_3 c5_3 c5_2 c5_1 && ups6 c3_1 c3_2 c4_2 c5_2 c5_1 c4_1) then true else
 all4 fun c2_0 =>
 all4 fun c3_0 =>
 if !(ups6 c2_0 c2_1 c2_2 c3_2 c3_1 c3_0) then true else
 all4 fun c4_0 =>
 if !(ups6 c3_0 c3_1 c3_2 c4_2 c4_1 c4_0 && ups6 c2_0 c2_1 c3_1 c4_1 c4_0 c3_0) then true else
 all4 fun c1_0 =>
 if !(ups6 c1_0 c1_1 c1_2 c2_2 c2_1 c2_0 && ups6 c1_0 c1_1 c2_1 c3_1 c3_0 c2_0) then true else
 all4 fun c5_0 =>
 if !(ups6 c4_0 c4_1 c4_2 c5_2 c5_1 c5_0 && ups6 c3_0 c3_1 c4_1 c5_1 c5_0 c4_0) then true else
 all4 fun c2_6 =>
 all4 fun c3_6 =>
 if !(ups6 c2_4 c2_5 c2_6 c3_6 c3_5 c3_4) then true else
 all4 fun c4_6 =>
 if !(ups6 c3_4 c3_5 c3_6 c4_6 c4_5 c4_4 && ups6 c2_5 c2_6 c3_6 c4_6 c4_5 c3_5) then true else
 all4 fun c1_6 =>
 if !(ups6 c1_4 c1_5 c1_6 c2_6 c2_5 c2_4 && ups6 c1_5 c1_6 c2_6 c3_6 c3_5 c2_5) then true else
 all4 fun c5_6 =>
 if !(ups6 c4_4 c4_5 c4_6 c5_6 c5_5 c5_4 && ups6 c3_5 c3_6 c4_6 c5_6 c5_5 c4_5) then true else
 all4 fun c0_2 =>
 all4 fun c0_3 =>
 if !(ups6 c0_2 c0_3 c1_3 c2_3 c2_2 c1_2) then true else
 all4 fun c0_4 =>
 if !(ups6 c0_2 c0_3 c0_4 c1_4 c1_3 c1_2 && ups6 c0_3 c0_4 c1_4 c2_4 c2_3 c1_3) then true else
 all4 fun c0_1 =>
 if !(ups6 c0_1 c0_2 c0_3 c1_3 c1_2 c1_1 && ups6 c0_1 c0_2 c1_2 c2_2 c2_1 c1_1) then true else
 all4 fun c0_5 =>
 if !(ups6 c0_3 c0_4 c0_5 c1_5 c1_4 c1_3 && ups6 c0_4 c0_5 c1_5 c2_5 c2_4 c1_4) then true else
 all4 fun c0_0 =>
 if !(ups6 c0_0 c0_1 c0_2 c1_2 c1_1 c1_0 && ups6 c0_0 c0_1 c1_1 c2_1 c2_0 c1_0) then true else
 all4 fun c0_6 =>
 if !(ups6 c0_4 c0_5 c0_6 c1_6 c1_5 c1_4 && ups6 c0_5 c0_6 c1_6 c2_6 c2_5 c1_5) then true else
 all4 fun c6_2 =>
 all4 fun c6_3 =>
 if !(ups6 c4_2 c4_3 c5_3 c6_3 c6_2 c5_2) then true else
 all4 fun c6_4 =>
 if !(ups6 c5_2 c5_3 c5_4 c6_4 c6_3 c6_2 && ups6 c4_3 c4_4 c5_4 c6_4 c6_3 c5_3) then true else
 all4 fun c6_1 =>
 if !(ups6 c5_1 c5_2 c5_3 c6_3 c6_2 c6_1 && ups6 c4_1 c4_2 c5_2 c6_2 c6_1 c5_1) then true else
 all4 fun c6_5 =>
 if !(ups6 c5_3 c5_4 c5_5 c6_5 c6_4 c6_3 && ups6 c4_4 c4_5 c5_5 c6_5 c6_4 c5_4) then true else
 all4 fun c6_0 =>
 if !(ups6 c5_0 c5_1 c5_2 c6_2 c6_1 c6_0 && ups6 c4_0 c4_1 c5_1 c6_1 c6_0 c5_0) then true else
 all4 fun c6_6 =>
 !(ups6 c5_4 c5_5 c5_6 c6_6 c6_5 c6_4 && ups6 c4_5 c4_6 c5_6 c6_6 c6_5 c5_5)
lemma L2bm_kernel_true:L2bm_kernel=true:=by decide
lemma L2bm_rect_zero {g:ℕ->ℕ->ℕ} (hb : ∀ i < 7,∀ j < 7,g i j < 4)
   (hg:GoodRect 7 7 g) (h23:g 2 3=0)
   (hAD23:AD g 2 3) (hnMD23 : ¬ MD g 2 3)
   (hAD33:AD g 3 3) (hMD33:MD g 3 3)
   (hMD32:MD g 3 2) (hnAD32 : ¬ AD g 3 2):False:=by
 have hn34:g 3 4 ≠ 0:=by simpa [MD,h23] using hnMD23
 have h33:g 3 3=g 2 4:=hAD23
 have h43:g 4 3=g 3 4:=hAD33
 have h32:g 3 2=g 3 4:=hMD32.symm.trans h43
 have h44:g 4 4=g 2 4:=hMD33.trans h33
 have hn42:g 4 2 ≠ g 2 4:=by intro heq;apply hnAD32;rw [AD,heq,h33]
 have h:=L2bm_kernel_true
 unfold L2bm_kernel at h
 dsimp only at h
 have h:=a4 h hb 2 4
 have h:=a3 h hb 3 4 hn34
 have h:=s1 h (by have t:=u3 hg (2) (3);simp only [h23,h44,h43,h33] at t;exact t)
 have h:=a3 h hb 4 2 hn42
 have h:=s1 h (by have t:=u2 hg (3) (2);simp only [h32,h33,h44,h43] at t;exact t)
 have h:=a4 h hb 2 2
 have h:=s2 h (by have t:=u2 hg (2) (2);simp only [h23,h33,h32] at t;exact t) (by have t:=u3 hg (2) (2);simp only [h23,h33,h43,h32] at t;exact t)
 have h:=a4 h hb 2 5
 have h:=a4 h hb 3 5
 have h:=s1 h (by have t:=u2 hg (2) (3);simp only [h23,h33] at t;exact t)
 have h:=a4 h hb 4 5
 have h:=s2 h (by have t:=u2 hg (3) (3);simp only [h33,h44,h43] at t;exact t) (by have t:=u3 hg (2) (4);simp only [h44] at t;exact t)
 have h:=a4 h hb 2 1
 have h:=a4 h hb 3 1
 have h:=s1 h (by have t:=u2 hg (2) (1);simp only [h23,h33,h32] at t;exact t)
 have h:=a4 h hb 4 1
 have h:=s2 h (by have t:=u2 hg (3) (1);simp only [h32,h33,h43] at t;exact t) (by have t:=u3 hg (2) (1);simp only [h32] at t;exact t)
 have h:=a4 h hb 1 3
 have h:=a4 h hb 1 4
 have h:=s1 h (by have t:=u3 hg (1) (3);simp only [h33,h23] at t;exact t)
 have h:=a4 h hb 1 2
 have h:=s2 h (by have t:=u2 hg (1) (2);simp only [h23] at t;exact t) (by have t:=u3 hg (1) (2);simp only [h23,h33,h32] at t;exact t)
 have h:=a4 h hb 1 5
 have h:=s2 h (by have t:=u2 hg (1) (3);simp only [h23] at t;exact t) (u3 hg (1) (4))
 have h:=a4 h hb 1 1
 have h:=s2 h (by have t:=u2 hg (1) (1);simp only [h23] at t;exact t) (by have t:=u3 hg (1) (1);simp only [h32] at t;exact t)
 have h:=a4 h hb 5 3
 have h:=a4 h hb 5 4
 have h:=s1 h (by have t:=u3 hg (3) (3);simp only [h33,h44,h43] at t;exact t)
 have h:=a4 h hb 5 2
 have h:=s2 h (by have t:=u2 hg (4) (2);simp only [h43,h44] at t;exact t) (by have t:=u3 hg (3) (2);simp only [h32,h33,h43] at t;exact t)
 have h:=a4 h hb 5 5
 have h:=s2 h (by have t:=u2 hg (4) (3);simp only [h43,h44] at t;exact t) (by have t:=u3 hg (3) (4);simp only [h44] at t;exact t)
 have h:=a4 h hb 5 1
 have h:=s2 h (by have t:=u2 hg (4) (1);simp only [h43] at t;exact t) (by have t:=u3 hg (3) (1);simp only [h32] at t;exact t)
 have h:=a4 h hb 2 0
 have h:=a4 h hb 3 0
 have h:=s1 h (by have t:=u2 hg (2) (0);simp only [h32] at t;exact t)
 have h:=a4 h hb 4 0
 have h:=s2 h (by have t:=u2 hg (3) (0);simp only [h32] at t;exact t) (u3 hg (2) (0))
 have h:=a4 h hb 1 0
 have h:=s2 h (u2 hg (1) (0)) (u3 hg (1) (0))
 have h:=a4 h hb 5 0
 have h:=s2 h (u2 hg (4) (0)) (u3 hg (3) (0))
 have h:=a4 h hb 2 6
 have h:=a4 h hb 3 6
 have h:=s1 h (u2 hg (2) (4))
 have h:=a4 h hb 4 6
 have h:=s2 h (by have t:=u2 hg (3) (4);simp only [h44] at t;exact t) (u3 hg (2) (5))
 have h:=a4 h hb 1 6
 have h:=s2 h (u2 hg (1) (4)) (u3 hg (1) (5))
 have h:=a4 h hb 5 6
 have h:=s2 h (by have t:=u2 hg (4) (4);simp only [h44] at t;exact t) (u3 hg (3) (5))
 have h:=a4 h hb 0 2
 have h:=a4 h hb 0 3
 have h:=s1 h (by have t:=u3 hg (0) (2);simp only [h23] at t;exact t)
 have h:=a4 h hb 0 4
 have h:=s2 h (u2 hg (0) (2)) (by have t:=u3 hg (0) (3);simp only [h23] at t;exact t)
 have h:=a4 h hb 0 1
 have h:=s2 h (u2 hg (0) (1)) (u3 hg (0) (1))
 have h:=a4 h hb 0 5
 have h:=s2 h (u2 hg (0) (3)) (u3 hg (0) (4))
 have h:=a4 h hb 0 0
 have h:=s2 h (u2 hg (0) (0)) (u3 hg (0) (0))
 have h:=a4 h hb 0 6
 have h:=s2 h (u2 hg (0) (4)) (u3 hg (0) (5))
 have h:=a4 h hb 6 2
 have h:=a4 h hb 6 3
 have h:=s1 h (by have t:=u3 hg (4) (2);simp only [h43] at t;exact t)
 have h:=a4 h hb 6 4
 have h:=s2 h (u2 hg (5) (2)) (by have t:=u3 hg (4) (3);simp only [h43,h44] at t;exact t)
 have h:=a4 h hb 6 1
 have h:=s2 h (u2 hg (5) (1)) (u3 hg (4) (1))
 have h:=a4 h hb 6 5
 have h:=s2 h (u2 hg (5) (3)) (by have t:=u3 hg (4) (4);simp only [h44] at t;exact t)
 have h:=a4 h hb 6 0
 have h:=s2 h (u2 hg (5) (0)) (u3 hg (4) (0))
 have h:=a4 h hb 6 6
 have hc_23_5_4:=(u2 hg (5) (4))
 have hc_32_4_5:=(u3 hg (4) (5))
 rw [hc_23_5_4,hc_32_4_5] at h
 exact Bool.false_ne_true h
def L5a_kernel:Bool :=
 let c2_2:=0
 all4 fun c2_3 =>
 all4 fun c2_4 =>
 all4 fun c3_4 =>
 all4 fun c4_4 =>
 let c3_2:=c2_3
 let c3_3:=c2_4
 if !(ups6 c2_2 c2_3 c2_4 c3_4 c3_3 c3_2) then true else
 let c4_2:=c2_4
 let c4_3:=c3_4
 if !(ups6 c3_2 c3_3 c3_4 c4_4 c4_3 c4_2 && ups6 c2_2 c2_3 c3_3 c4_3 c4_2 c3_2 && ups6 c2_3 c2_4 c3_4 c4_4 c4_3 c3_3) then true else
 all3ne 0 fun c1_3 =>
 all4 fun c1_2 =>
 if !(ups6 c1_2 c1_3 c2_3 c3_3 c3_2 c2_2) then true else
 all4 fun c1_4 =>
 if !(ups6 c1_2 c1_3 c1_4 c2_4 c2_3 c2_2 && ups6 c1_3 c1_4 c2_4 c3_4 c3_3 c2_3) then true else
 all4 fun c1_1 =>
 all4 fun c1_5 =>
 all4 fun c2_1 =>
 if !(ups6 c1_1 c1_2 c1_3 c2_3 c2_2 c2_1) then true else
 all4 fun c3_1 =>
 if !(ups6 c2_1 c2_2 c2_3 c3_3 c3_2 c3_1 && ups6 c1_1 c1_2 c2_2 c3_2 c3_1 c2_1) then true else
 all4 fun c4_1 =>
 if !(ups6 c3_1 c3_2 c3_3 c4_3 c4_2 c4_1 && ups6 c2_1 c2_2 c3_2 c4_2 c4_1 c3_1) then true else
 all4 fun c2_5 =>
 if !(ups6 c1_3 c1_4 c1_5 c2_5 c2_4 c2_3) then true else
 all4 fun c3_5 =>
 if !(ups6 c2_3 c2_4 c2_5 c3_5 c3_4 c3_3 && ups6 c1_4 c1_5 c2_5 c3_5 c3_4 c2_4) then true else
 all4 fun c4_5 =>
 if !(ups6 c3_3 c3_4 c3_5 c4_5 c4_4 c4_3 && ups6 c2_4 c2_5 c3_5 c4_5 c4_4 c3_4) then true else
 all4 fun c2_0 =>
 all4 fun c3_0 =>
 if !(ups6 c2_0 c2_1 c2_2 c3_2 c3_1 c3_0) then true else
 all4 fun c4_0 =>
 if !(ups6 c3_0 c3_1 c3_2 c4_2 c4_1 c4_0 && ups6 c2_0 c2_1 c3_1 c4_1 c4_0 c3_0) then true else
 all4 fun c1_0 =>
 if !(ups6 c1_0 c1_1 c1_2 c2_2 c2_1 c2_0 && ups6 c1_0 c1_1 c2_1 c3_1 c3_0 c2_0) then true else
 all4 fun c2_6 =>
 all4 fun c3_6 =>
 if !(ups6 c2_4 c2_5 c2_6 c3_6 c3_5 c3_4) then true else
 all4 fun c4_6 =>
 if !(ups6 c3_4 c3_5 c3_6 c4_6 c4_5 c4_4 && ups6 c2_5 c2_6 c3_6 c4_6 c4_5 c3_5) then true else
 all4 fun c1_6 =>
 if !(ups6 c1_4 c1_5 c1_6 c2_6 c2_5 c2_4 && ups6 c1_5 c1_6 c2_6 c3_6 c3_5 c2_5) then true else
 all4 fun c0_2 =>
 all4 fun c0_3 =>
 if !(ups6 c0_2 c0_3 c1_3 c2_3 c2_2 c1_2) then true else
 all4 fun c0_4 =>
 if !(ups6 c0_2 c0_3 c0_4 c1_4 c1_3 c1_2 && ups6 c0_3 c0_4 c1_4 c2_4 c2_3 c1_3) then true else
 all4 fun c0_1 =>
 if !(ups6 c0_1 c0_2 c0_3 c1_3 c1_2 c1_1 && ups6 c0_1 c0_2 c1_2 c2_2 c2_1 c1_1) then true else
 all4 fun c0_5 =>
 if !(ups6 c0_3 c0_4 c0_5 c1_5 c1_4 c1_3 && ups6 c0_4 c0_5 c1_5 c2_5 c2_4 c1_4) then true else
 all4 fun c0_0 =>
 if !(ups6 c0_0 c0_1 c0_2 c1_2 c1_1 c1_0 && ups6 c0_0 c0_1 c1_1 c2_1 c2_0 c1_0) then true else
 all4 fun c0_6 =>
 !(ups6 c0_4 c0_5 c0_6 c1_6 c1_5 c1_4 && ups6 c0_5 c0_6 c1_6 c2_6 c2_5 c1_5)
lemma L5a_kernel_true:L5a_kernel=true:=by decide
lemma L5a_rect_zero {g:ℕ->ℕ->ℕ} (hb : ∀ i < 5,∀ j < 7,g i j < 4)
   (hg:GoodRect 5 7 g) (h22:g 2 2=0)
   (hAD22:AD g 2 2) (hAD23:AD g 2 3) (hAD32:AD g 3 2) (hAD33:AD g 3 3)
   (hnAD12 : ¬ AD g 1 2):False:=by
 have h32:g 3 2=g 2 3:=hAD22
 have h33:g 3 3=g 2 4:=hAD23
 have h42:g 4 2=g 2 4:=hAD32.trans hAD23
 have h43:g 4 3=g 3 4:=hAD33
 have hn13:g 1 3 ≠ 0:=by intro heq;apply hnAD12;rw [AD,h22,heq]
 have h:=L5a_kernel_true
 unfold L5a_kernel at h
 dsimp only at h
 have h:=a4 h hb 2 3
 have h:=a4 h hb 2 4
 have h:=a4 h hb 3 4
 have h:=a4 h hb 4 4
 have h:=s1 h (by have t:=u2 hg (2) (2);simp only [h22,h33,h32] at t;exact t)
 have h:=s3 h (by have t:=u2 hg (3) (2);simp only [h32,h33,h43,h42] at t;exact t) (by have t:=u3 hg (2) (2);simp only [h22,h33,h43,h42,h32] at t;exact t) (by have t:=u3 hg (2) (3);simp only [h43,h33] at t;exact t)
 have h:=a3 h hb 1 3 hn13
 have h:=a4 h hb 1 2
 have h:=s1 h (by have t:=u3 hg (1) (2);simp only [h33,h32,h22] at t;exact t)
 have h:=a4 h hb 1 4
 have h:=s2 h (by have t:=u2 hg (1) (2);simp only [h22] at t;exact t) (by have t:=u3 hg (1) (3);simp only [h33] at t;exact t)
 have h:=a4 h hb 1 1
 have h:=a4 h hb 1 5
 have h:=a4 h hb 2 1
 have h:=s1 h (by have t:=u2 hg (1) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 3 1
 have h:=s2 h (by have t:=u2 hg (2) (1);simp only [h22,h33,h32] at t;exact t) (by have t:=u3 hg (1) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 1
 have h:=s2 h (by have t:=u2 hg (3) (1);simp only [h32,h33,h43,h42] at t;exact t) (by have t:=u3 hg (2) (1);simp only [h22,h32,h42] at t;exact t)
 have h:=a4 h hb 2 5
 have h:=s1 h (u2 hg (1) (3))
 have h:=a4 h hb 3 5
 have h:=s2 h (by have t:=u2 hg (2) (3);simp only [h33] at t;exact t) (u3 hg (1) (4))
 have h:=a4 h hb 4 5
 have h:=s2 h (by have t:=u2 hg (3) (3);simp only [h33,h43] at t;exact t) (u3 hg (2) (4))
 have h:=a4 h hb 2 0
 have h:=a4 h hb 3 0
 have h:=s1 h (by have t:=u2 hg (2) (0);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 0
 have h:=s2 h (by have t:=u2 hg (3) (0);simp only [h32,h42] at t;exact t) (u3 hg (2) (0))
 have h:=a4 h hb 1 0
 have h:=s2 h (by have t:=u2 hg (1) (0);simp only [h22] at t;exact t) (u3 hg (1) (0))
 have h:=a4 h hb 2 6
 have h:=a4 h hb 3 6
 have h:=s1 h (u2 hg (2) (4))
 have h:=a4 h hb 4 6
 have h:=s2 h (u2 hg (3) (4)) (u3 hg (2) (5))
 have h:=a4 h hb 1 6
 have h:=s2 h (u2 hg (1) (4)) (u3 hg (1) (5))
 have h:=a4 h hb 0 2
 have h:=a4 h hb 0 3
 have h:=s1 h (by have t:=u3 hg (0) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 4
 have h:=s2 h (u2 hg (0) (2)) (u3 hg (0) (3))
 have h:=a4 h hb 0 1
 have h:=s2 h (u2 hg (0) (1)) (by have t:=u3 hg (0) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 5
 have h:=s2 h (u2 hg (0) (3)) (u3 hg (0) (4))
 have h:=a4 h hb 0 0
 have h:=s2 h (u2 hg (0) (0)) (u3 hg (0) (0))
 have h:=a4 h hb 0 6
 have hc_23_0_4:=(u2 hg (0) (4))
 have hc_32_0_5:=(u3 hg (0) (5))
 rw [hc_23_0_4,hc_32_0_5] at h
 exact Bool.false_ne_true h
def L5b_kernel:Bool :=
 let c2_2:=0
 all4 fun c2_3 =>
 all4 fun c2_4 =>
 all4 fun c3_4 =>
 all4 fun c4_4 =>
 let c3_2:=c2_3
 let c3_3:=c2_4
 if !(ups6 c2_2 c2_3 c2_4 c3_4 c3_3 c3_2) then true else
 let c4_2:=c2_4
 let c4_3:=c3_4
 if !(ups6 c3_2 c3_3 c3_4 c4_4 c4_3 c4_2 && ups6 c2_2 c2_3 c3_3 c4_3 c4_2 c3_2 && ups6 c2_3 c2_4 c3_4 c4_4 c4_3 c3_3) then true else
 all4 fun c1_3 =>
 all4 fun c2_1 =>
 all3ne c2_1 fun c1_2 =>
 if !(ups6 c1_2 c1_3 c2_3 c3_3 c3_2 c2_2) then true else
 all4 fun c1_4 =>
 if !(ups6 c1_2 c1_3 c1_4 c2_4 c2_3 c2_2 && ups6 c1_3 c1_4 c2_4 c3_4 c3_3 c2_3) then true else
 all4 fun c1_1 =>
 if !(ups6 c1_1 c1_2 c1_3 c2_3 c2_2 c2_1) then true else
 all4 fun c1_5 =>
 all4 fun c3_1 =>
 if !(ups6 c2_1 c2_2 c2_3 c3_3 c3_2 c3_1 && ups6 c1_1 c1_2 c2_2 c3_2 c3_1 c2_1) then true else
 all4 fun c4_1 =>
 if !(ups6 c3_1 c3_2 c3_3 c4_3 c4_2 c4_1 && ups6 c2_1 c2_2 c3_2 c4_2 c4_1 c3_1) then true else
 all4 fun c2_5 =>
 if !(ups6 c1_3 c1_4 c1_5 c2_5 c2_4 c2_3) then true else
 all4 fun c3_5 =>
 if !(ups6 c2_3 c2_4 c2_5 c3_5 c3_4 c3_3 && ups6 c1_4 c1_5 c2_5 c3_5 c3_4 c2_4) then true else
 all4 fun c4_5 =>
 if !(ups6 c3_3 c3_4 c3_5 c4_5 c4_4 c4_3 && ups6 c2_4 c2_5 c3_5 c4_5 c4_4 c3_4) then true else
 all4 fun c2_0 =>
 all4 fun c3_0 =>
 if !(ups6 c2_0 c2_1 c2_2 c3_2 c3_1 c3_0) then true else
 all4 fun c4_0 =>
 if !(ups6 c3_0 c3_1 c3_2 c4_2 c4_1 c4_0 && ups6 c2_0 c2_1 c3_1 c4_1 c4_0 c3_0) then true else
 all4 fun c1_0 =>
 if !(ups6 c1_0 c1_1 c1_2 c2_2 c2_1 c2_0 && ups6 c1_0 c1_1 c2_1 c3_1 c3_0 c2_0) then true else
 all4 fun c2_6 =>
 all4 fun c3_6 =>
 if !(ups6 c2_4 c2_5 c2_6 c3_6 c3_5 c3_4) then true else
 all4 fun c4_6 =>
 if !(ups6 c3_4 c3_5 c3_6 c4_6 c4_5 c4_4 && ups6 c2_5 c2_6 c3_6 c4_6 c4_5 c3_5) then true else
 all4 fun c1_6 =>
 if !(ups6 c1_4 c1_5 c1_6 c2_6 c2_5 c2_4 && ups6 c1_5 c1_6 c2_6 c3_6 c3_5 c2_5) then true else
 all4 fun c0_2 =>
 all4 fun c0_3 =>
 if !(ups6 c0_2 c0_3 c1_3 c2_3 c2_2 c1_2) then true else
 all4 fun c0_4 =>
 if !(ups6 c0_2 c0_3 c0_4 c1_4 c1_3 c1_2 && ups6 c0_3 c0_4 c1_4 c2_4 c2_3 c1_3) then true else
 all4 fun c0_1 =>
 if !(ups6 c0_1 c0_2 c0_3 c1_3 c1_2 c1_1 && ups6 c0_1 c0_2 c1_2 c2_2 c2_1 c1_1) then true else
 all4 fun c0_5 =>
 if !(ups6 c0_3 c0_4 c0_5 c1_5 c1_4 c1_3 && ups6 c0_4 c0_5 c1_5 c2_5 c2_4 c1_4) then true else
 all4 fun c0_0 =>
 if !(ups6 c0_0 c0_1 c0_2 c1_2 c1_1 c1_0 && ups6 c0_0 c0_1 c1_1 c2_1 c2_0 c1_0) then true else
 all4 fun c0_6 =>
 !(ups6 c0_4 c0_5 c0_6 c1_6 c1_5 c1_4 && ups6 c0_5 c0_6 c1_6 c2_6 c2_5 c1_5)
lemma L5b_kernel_true:L5b_kernel=true:=by decide
lemma L5b_rect_zero {g:ℕ->ℕ->ℕ} (hb : ∀ i < 5,∀ j < 7,g i j < 4)
   (hg:GoodRect 5 7 g) (h22:g 2 2=0)
   (hAD22:AD g 2 2) (hAD23:AD g 2 3) (hAD32:AD g 3 2) (hAD33:AD g 3 3)
   (hnAD11 : ¬ AD g 1 1):False:=by
 have h32:g 3 2=g 2 3:=hAD22
 have h33:g 3 3=g 2 4:=hAD23
 have h42:g 4 2=g 2 4:=hAD32.trans hAD23
 have h43:g 4 3=g 3 4:=hAD33
 have hn12:g 1 2 ≠ g 2 1:=fun heq=>hnAD11 heq.symm
 have h:=L5b_kernel_true
 unfold L5b_kernel at h
 dsimp only at h
 have h:=a4 h hb 2 3
 have h:=a4 h hb 2 4
 have h:=a4 h hb 3 4
 have h:=a4 h hb 4 4
 have h:=s1 h (by have t:=u2 hg (2) (2);simp only [h22,h33,h32] at t;exact t)
 have h:=s3 h (by have t:=u2 hg (3) (2);simp only [h32,h33,h43,h42] at t;exact t) (by have t:=u3 hg (2) (2);simp only [h22,h33,h43,h42,h32] at t;exact t) (by have t:=u3 hg (2) (3);simp only [h43,h33] at t;exact t)
 have h:=a4 h hb 1 3
 have h:=a4 h hb 2 1
 have h:=a3 h hb 1 2 hn12
 have h:=s1 h (by have t:=u3 hg (1) (2);simp only [h33,h32,h22] at t;exact t)
 have h:=a4 h hb 1 4
 have h:=s2 h (by have t:=u2 hg (1) (2);simp only [h22] at t;exact t) (by have t:=u3 hg (1) (3);simp only [h33] at t;exact t)
 have h:=a4 h hb 1 1
 have h:=s1 h (by have t:=u2 hg (1) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 1 5
 have h:=a4 h hb 3 1
 have h:=s2 h (by have t:=u2 hg (2) (1);simp only [h22,h33,h32] at t;exact t) (by have t:=u3 hg (1) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 1
 have h:=s2 h (by have t:=u2 hg (3) (1);simp only [h32,h33,h43,h42] at t;exact t) (by have t:=u3 hg (2) (1);simp only [h22,h32,h42] at t;exact t)
 have h:=a4 h hb 2 5
 have h:=s1 h (u2 hg (1) (3))
 have h:=a4 h hb 3 5
 have h:=s2 h (by have t:=u2 hg (2) (3);simp only [h33] at t;exact t) (u3 hg (1) (4))
 have h:=a4 h hb 4 5
 have h:=s2 h (by have t:=u2 hg (3) (3);simp only [h33,h43] at t;exact t) (u3 hg (2) (4))
 have h:=a4 h hb 2 0
 have h:=a4 h hb 3 0
 have h:=s1 h (by have t:=u2 hg (2) (0);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 0
 have h:=s2 h (by have t:=u2 hg (3) (0);simp only [h32,h42] at t;exact t) (u3 hg (2) (0))
 have h:=a4 h hb 1 0
 have h:=s2 h (by have t:=u2 hg (1) (0);simp only [h22] at t;exact t) (u3 hg (1) (0))
 have h:=a4 h hb 2 6
 have h:=a4 h hb 3 6
 have h:=s1 h (u2 hg (2) (4))
 have h:=a4 h hb 4 6
 have h:=s2 h (u2 hg (3) (4)) (u3 hg (2) (5))
 have h:=a4 h hb 1 6
 have h:=s2 h (u2 hg (1) (4)) (u3 hg (1) (5))
 have h:=a4 h hb 0 2
 have h:=a4 h hb 0 3
 have h:=s1 h (by have t:=u3 hg (0) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 4
 have h:=s2 h (u2 hg (0) (2)) (u3 hg (0) (3))
 have h:=a4 h hb 0 1
 have h:=s2 h (u2 hg (0) (1)) (by have t:=u3 hg (0) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 5
 have h:=s2 h (u2 hg (0) (3)) (u3 hg (0) (4))
 have h:=a4 h hb 0 0
 have h:=s2 h (u2 hg (0) (0)) (u3 hg (0) (0))
 have h:=a4 h hb 0 6
 have hc_23_0_4:=(u2 hg (0) (4))
 have hc_32_0_5:=(u3 hg (0) (5))
 rw [hc_23_0_4,hc_32_0_5] at h
 exact Bool.false_ne_true h
lemma L1_rect {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 6,g i j < 4)
   (hg:GoodRect 6 6 g):AD g 2 2\/MD g 2 2:=by
 by_contra hnot
 push Not at hnot
 let k:=(4-g 2 2) % 4
 let g':=shiftK_fn k g
 have hb' : ∀ i < 6,∀ j < 6,g' i j < 4:=fun i _ j _=>Nat.mod_lt _ (by omega)
 have hg':GoodRect 6 6 g':=goodRect_shiftK k hb hg
 have h22:g' 2 2=0:=by have:=hb 2 (by omega) 2 (by omega);simp only [g',shiftK_fn,k];omega
 exact L1_rect_zero hb' hg' h22
   (by rw [shiftK_fn_AD k 2 2 (hb 3 (by omega) 2 (by omega)) (hb 2 (by omega) 3 (by omega))];exact hnot.1)
   (by rw [shiftK_fn_MD k 2 2 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 2 (by omega))];exact hnot.2)
lemma L2_rect {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 7,g i j < 4)
   (hg:GoodRect 6 7 g) (hAD:AD g 2 2) (hnMD : ¬ MD g 2 2):AD g 2 3:=by
 by_contra hnAD23
 have hl1:AD (fun i j=>g (0+i) (1+j)) 2 2\/MD (fun i j=>g (0+i) (1+j)) 2 2 :=
   L1_rect (fun i hi j hj=>hb (0+i) (by omega) (1+j) (by omega))
     (hg.subgrid (H:=6) (W:=6) (i0:=0) (j0:=1) (by omega) (by omega))
 have hMD23:MD g 2 3:=by
   rcases hl1 with h|h
   · exact False.elim (hnAD23 (by simpa [AD] using h))
   · simpa [MD] using h
 let k:=(4-g 2 2) % 4
 let g':=shiftK_fn k g
 have hb' : ∀ i < 6,∀ j < 7,g' i j < 4:=fun i _ j _=>Nat.mod_lt _ (by omega)
 have hg':GoodRect 6 7 g':=goodRect_shiftK k hb hg
 have h22:g' 2 2=0:=by have:=hb 2 (by omega) 2 (by omega);simp only [g',shiftK_fn,k];omega
 exact L2_rect_zero hb' hg' h22
   ((shiftK_fn_AD k 2 2 (hb 3 (by omega) 2 (by omega)) (hb 2 (by omega) 3 (by omega))).mpr hAD)
   (by rw [shiftK_fn_MD k 2 2 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 2 (by omega))];exact hnMD)
   ((shiftK_fn_MD k 2 3 (hb 3 (by omega) 4 (by omega)) (hb 2 (by omega) 3 (by omega))).mpr hMD23)
   (by rw [shiftK_fn_AD k 2 3 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 4 (by omega))];exact hnAD23)
lemma L2p_rect {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 8,g i j < 4)
   (hg:GoodRect 6 8 g)
   (hAD22:AD g 2 2) (hnMD22 : ¬ MD g 2 2)
   (hAD23:AD g 2 3) (hMD23:MD g 2 3)
   (hMD24:MD g 2 4) (hnAD24 : ¬ AD g 2 4):False:=by
 let k:=(4-g 2 2) % 4
 let g':=shiftK_fn k g
 have hb' : ∀ i < 6,∀ j < 8,g' i j < 4:=fun i _ j _=>Nat.mod_lt _ (by omega)
 have hg':GoodRect 6 8 g':=goodRect_shiftK k hb hg
 have h22:g' 2 2=0:=by have:=hb 2 (by omega) 2 (by omega);simp only [g',shiftK_fn,k];omega
 exact L2p_rect_zero hb' hg' h22
   ((shiftK_fn_AD k 2 2 (hb 3 (by omega) 2 (by omega)) (hb 2 (by omega) 3 (by omega))).mpr hAD22)
   (by rw [shiftK_fn_MD k 2 2 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 2 (by omega))];exact hnMD22)
   ((shiftK_fn_AD k 2 3 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 4 (by omega))).mpr hAD23)
   ((shiftK_fn_MD k 2 3 (hb 3 (by omega) 4 (by omega)) (hb 2 (by omega) 3 (by omega))).mpr hMD23)
   ((shiftK_fn_MD k 2 4 (hb 3 (by omega) 5 (by omega)) (hb 2 (by omega) 4 (by omega))).mpr hMD24)
   (by rw [shiftK_fn_AD k 2 4 (hb 3 (by omega) 4 (by omega)) (hb 2 (by omega) 5 (by omega))];exact hnAD24)
lemma L2b_rect {g:ℕ->ℕ->ℕ} (hb : ∀ i < 7,∀ j < 7,g i j < 4)
   (hg:GoodRect 7 7 g)
   (hAD22:AD g 2 2) (hnMD22 : ¬ MD g 2 2)
   (hAD32:AD g 3 2) (hMD32:MD g 3 2)
   (hMD33:MD g 3 3) (hnAD33 : ¬ AD g 3 3):False:=by
 let k:=(4-g 2 2) % 4
 let g':=shiftK_fn k g
 have hb' : ∀ i < 7,∀ j < 7,g' i j < 4:=fun i _ j _=>Nat.mod_lt _ (by omega)
 have hg':GoodRect 7 7 g':=goodRect_shiftK k hb hg
 have h22:g' 2 2=0:=by have:=hb 2 (by omega) 2 (by omega);simp only [g',shiftK_fn,k];omega
 exact L2b_rect_zero hb' hg' h22
   ((shiftK_fn_AD k 2 2 (hb 3 (by omega) 2 (by omega)) (hb 2 (by omega) 3 (by omega))).mpr hAD22)
   (by rw [shiftK_fn_MD k 2 2 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 2 (by omega))];exact hnMD22)
   ((shiftK_fn_AD k 3 2 (hb 4 (by omega) 2 (by omega)) (hb 3 (by omega) 3 (by omega))).mpr hAD32)
   ((shiftK_fn_MD k 3 2 (hb 4 (by omega) 3 (by omega)) (hb 3 (by omega) 2 (by omega))).mpr hMD32)
   ((shiftK_fn_MD k 3 3 (hb 4 (by omega) 4 (by omega)) (hb 3 (by omega) 3 (by omega))).mpr hMD33)
   (by rw [shiftK_fn_AD k 3 3 (hb 4 (by omega) 3 (by omega)) (hb 3 (by omega) 4 (by omega))];exact hnAD33)
lemma L2bm_rect {g:ℕ->ℕ->ℕ} (hb : ∀ i < 7,∀ j < 7,g i j < 4)
   (hg:GoodRect 7 7 g)
   (hAD23:AD g 2 3) (hnMD23 : ¬ MD g 2 3)
   (hAD33:AD g 3 3) (hMD33:MD g 3 3)
   (hMD32:MD g 3 2) (hnAD32 : ¬ AD g 3 2):False:=by
 let k:=(4-g 2 3) % 4
 let g':=shiftK_fn k g
 have hb' : ∀ i < 7,∀ j < 7,g' i j < 4:=fun i _ j _=>Nat.mod_lt _ (by omega)
 have hg':GoodRect 7 7 g':=goodRect_shiftK k hb hg
 have h23:g' 2 3=0:=by have:=hb 2 (by omega) 3 (by omega);simp only [g',shiftK_fn,k];omega
 exact L2bm_rect_zero hb' hg' h23
   ((shiftK_fn_AD k 2 3 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 4 (by omega))).mpr hAD23)
   (by rw [shiftK_fn_MD k 2 3 (hb 3 (by omega) 4 (by omega)) (hb 2 (by omega) 3 (by omega))];exact hnMD23)
   ((shiftK_fn_AD k 3 3 (hb 4 (by omega) 3 (by omega)) (hb 3 (by omega) 4 (by omega))).mpr hAD33)
   ((shiftK_fn_MD k 3 3 (hb 4 (by omega) 4 (by omega)) (hb 3 (by omega) 3 (by omega))).mpr hMD33)
   ((shiftK_fn_MD k 3 2 (hb 4 (by omega) 3 (by omega)) (hb 3 (by omega) 2 (by omega))).mpr hMD32)
   (by rw [shiftK_fn_AD k 3 2 (hb 4 (by omega) 2 (by omega)) (hb 3 (by omega) 3 (by omega))];exact hnAD32)
lemma L5_rect {g:ℕ->ℕ->ℕ} (hb : ∀ i < 5,∀ j < 7,g i j < 4)
   (hg:GoodRect 5 7 g)
   (hAD22:AD g 2 2) (hAD23:AD g 2 3) (hAD32:AD g 3 2) (hAD33:AD g 3 3) :
   AD g 1 2/\AD g 1 1:=by
 let k:=(4-g 2 2) % 4
 let g':=shiftK_fn k g
 have hb' : ∀ i < 5,∀ j < 7,g' i j < 4:=fun i _ j _=>Nat.mod_lt _ (by omega)
 have hg':GoodRect 5 7 g':=goodRect_shiftK k hb hg
 have h22:g' 2 2=0:=by have:=hb 2 (by omega) 2 (by omega);simp only [g',shiftK_fn,k];omega
 have ha22:=(shiftK_fn_AD k 2 2 (hb 3 (by omega) 2 (by omega)) (hb 2 (by omega) 3 (by omega))).mpr hAD22
 have ha23:=(shiftK_fn_AD k 2 3 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 4 (by omega))).mpr hAD23
 have ha32:=(shiftK_fn_AD k 3 2 (hb 4 (by omega) 2 (by omega)) (hb 3 (by omega) 3 (by omega))).mpr hAD32
 have ha33:=(shiftK_fn_AD k 3 3 (hb 4 (by omega) 3 (by omega)) (hb 3 (by omega) 4 (by omega))).mpr hAD33
 constructor
 · by_contra hn12
   have hn12' : ¬ AD g' 1 2:=by
     rw [shiftK_fn_AD k 1 2 (hb 2 (by omega) 2 (by omega)) (hb 1 (by omega) 3 (by omega))];exact hn12
   exact L5a_rect_zero hb' hg' h22 ha22 ha23 ha32 ha33 hn12'
 · by_contra hn11
   have hn11' : ¬ AD g' 1 1:=by
     rw [shiftK_fn_AD k 1 1 (hb 2 (by omega) 1 (by omega)) (hb 1 (by omega) 2 (by omega))];exact hn11
   exact L5b_rect_zero hb' hg' h22 ha22 ha23 ha32 ha33 hn11'
lemma no_adj_AD_MD_H {H W r c:ℕ} {g:ℕ->ℕ->ℕ} (hg:GoodRect H W g)
   (hr:r+1 < H) (hc:c+2 < W) :
   ¬ (AD g r c/\MD g r c/\AD g r (c+1)/\MD g r (c+1)):=by
 rintro ⟨h1,h2,h3,h4⟩
 have hu:=hg.ups23 hr hc
 simp only [AD,MD] at h1 h2 h3 h4
 have e1:g (r+1) c=g r (c+1):=h1
 have e2:g (r+1) (c+1)=g r c:=h2
 have e3:g r (c+2)=g r c:=h3.symm.trans h2
 have e4:g (r+1) (c+2)=g r (c+1):=h4
 rw [e1,e2,e3,e4] at hu
 simp only [ups6,lt1,beq_iff_eq] at hu
 omega
lemma no_adj_AD_MD_V {H W r c:ℕ} {g:ℕ->ℕ->ℕ} (hg:GoodRect H W g)
   (hr:r+2 < H) (hc:c+1 < W) :
   ¬ (AD g r c/\MD g r c/\AD g (r+1) c/\MD g (r+1) c):=by
 rintro ⟨h1,h2,h3,h4⟩
 have hu:=hg.ups32 hr hc
 simp only [AD,MD] at h1 h2 h3 h4
 have e1:g r (c+1)=g (r+1) c:=h1.symm
 have e2:g (r+1) (c+1)=g r c:=h2
 have e3:g (r+2) c=g r c:=h3.trans h2
 have e4:g (r+2) (c+1)=g (r+1) c:=h4
 rw [e1,e2,e3,e4] at hu
 simp only [ups6,lt1,beq_iff_eq] at hu
 omega


def L5_6x7_with (c2_3 c2_4 : ℕ) : Bool :=
  let c2_2 := 0
  all4 fun c3_4 =>
  if !(ups6 0 c2_3 c2_4 c3_4 c2_4 c2_3) then true else
  all4 fun c2_1 =>
  all4 fun c3_1 =>
  if !(ups6 c2_1 0 c2_3 c2_4 c2_3 c3_1) then true else
  all4 fun c1_2 =>
  all4 fun c1_3 =>
  if !(ups6 c1_2 c1_3 c2_3 c2_4 c2_3 0) then true else
  all4 fun c1_1 =>
  if !(ups6 c1_1 c1_2 c1_3 c2_3 0 c2_1 && ups6 c1_1 c1_2 0 c2_3 c3_1 c2_1) then true else
  all4 fun c1_4 =>
  if !(ups6 c1_2 c1_3 c1_4 c2_4 c2_3 0 && ups6 c1_3 c1_4 c2_4 c3_4 c2_4 c2_3) then true else
  all4 fun c4_2 =>
  all4 fun c4_3 =>
  if !(ups6 0 c2_3 c2_4 c4_3 c4_2 c2_3) then true else
  all4 fun c4_1 =>
  if !(ups6 c3_1 c2_3 c2_4 c4_3 c4_2 c4_1 && ups6 c2_1 0 c2_3 c4_2 c4_1 c3_1) then true else
  all4 fun c4_4 =>
  if !(ups6 c2_3 c2_4 c3_4 c4_4 c4_3 c4_2 && ups6 c2_3 c2_4 c3_4 c4_4 c4_3 c2_4) then true else
  all4 fun c2_0 =>
  all4 fun c3_0 =>
  if !(ups6 c2_0 c2_1 0 c2_3 c3_1 c3_0) then true else
  all4 fun c1_0 =>
  if !(ups6 c1_0 c1_1 c1_2 0 c2_1 c2_0 && ups6 c1_0 c1_1 c2_1 c3_1 c3_0 c2_0) then true else
  all4 fun c4_0 =>
  if !(ups6 c3_0 c3_1 c2_3 c4_2 c4_1 c4_0 && ups6 c2_0 c2_1 c3_1 c4_1 c4_0 c3_0) then true else
  all4 fun c2_5 =>
  all4 fun c3_5 =>
  if !(ups6 c2_3 c2_4 c2_5 c3_5 c3_4 c2_4) then true else
  all4 fun c1_5 =>
  if !(ups6 c1_3 c1_4 c1_5 c2_5 c2_4 c2_3 && ups6 c1_4 c1_5 c2_5 c3_5 c3_4 c2_4) then true else
  all4 fun c4_5 =>
  if !(ups6 c2_4 c3_4 c3_5 c4_5 c4_4 c4_3 && ups6 c2_4 c2_5 c3_5 c4_5 c4_4 c3_4) then true else
  all4 fun c2_6 =>
  all4 fun c3_6 =>
  if !(ups6 c2_4 c2_5 c2_6 c3_6 c3_5 c3_4) then true else
  all4 fun c1_6 =>
  if !(ups6 c1_4 c1_5 c1_6 c2_6 c2_5 c2_4 && ups6 c1_5 c1_6 c2_6 c3_6 c3_5 c2_5) then true else
  all4 fun c4_6 =>
  if !(ups6 c3_4 c3_5 c3_6 c4_6 c4_5 c4_4 && ups6 c2_5 c2_6 c3_6 c4_6 c4_5 c3_5) then true else
  all4 fun c0_2 =>
  all4 fun c0_3 =>
  if !(ups6 c0_2 c0_3 c1_3 c2_3 0 c1_2) then true else
  all4 fun c0_1 =>
  if !(ups6 c0_1 c0_2 c0_3 c1_3 c1_2 c1_1 && ups6 c0_1 c0_2 c1_2 0 c2_1 c1_1) then true else
  all4 fun c0_4 =>
  if !(ups6 c0_2 c0_3 c0_4 c1_4 c1_3 c1_2 && ups6 c0_3 c0_4 c1_4 c2_4 c2_3 c1_3) then true else
  all4 fun c0_0 =>
  if !(ups6 c0_0 c0_1 c0_2 c1_2 c1_1 c1_0 && ups6 c0_0 c0_1 c1_1 c2_1 c2_0 c1_0) then true else
  all4 fun c0_5 =>
  if !(ups6 c0_3 c0_4 c0_5 c1_5 c1_4 c1_3 && ups6 c0_4 c0_5 c1_5 c2_5 c2_4 c1_4) then true else
  all4 fun c0_6 =>
  if !(ups6 c0_4 c0_5 c0_6 c1_6 c1_5 c1_4 && ups6 c0_5 c0_6 c1_6 c2_6 c2_5 c1_5) then true else
  all4 fun c5_2 =>
  all4 fun c5_3 =>
  if !(ups6 c2_3 c2_4 c4_3 c5_3 c5_2 c4_2) then true else
  all4 fun c5_1 =>
  if !(ups6 c4_1 c4_2 c4_3 c5_3 c5_2 c5_1 && ups6 c3_1 c2_3 c4_2 c5_2 c5_1 c4_1) then true else
  all4 fun c5_4 =>
  if !(ups6 c4_2 c4_3 c4_4 c5_4 c5_3 c5_2 && ups6 c2_4 c3_4 c4_4 c5_4 c5_3 c4_3) then true else
  all4 fun c5_0 =>
  if !(ups6 c4_0 c4_1 c4_2 c5_2 c5_1 c5_0 && ups6 c3_0 c3_1 c4_1 c5_1 c5_0 c4_0) then true else
  all4 fun c5_5 =>
  if !(ups6 c4_3 c4_4 c4_5 c5_5 c5_4 c5_3 && ups6 c3_4 c3_5 c4_5 c5_5 c5_4 c4_4) then true else
  all4 fun c5_6 =>
  if !(ups6 c4_4 c4_5 c4_6 c5_6 c5_5 c5_4 && ups6 c3_5 c3_6 c4_6 c5_6 c5_5 c4_5) then true else (c2_1 == c1_2 && c2_2 == c1_3 && c4_3 == c3_4 && c4_4 == c3_5)


lemma L5_6x7_0_0 : L5_6x7_with 0 0 = true := by decide
lemma L5_6x7_0_1 : L5_6x7_with 0 1 = true := by decide
lemma L5_6x7_0_2 : L5_6x7_with 0 2 = true := by decide
lemma L5_6x7_0_3 : L5_6x7_with 0 3 = true := by decide
lemma L5_6x7_1_0 : L5_6x7_with 1 0 = true := by decide
lemma L5_6x7_1_1 : L5_6x7_with 1 1 = true := by decide
lemma L5_6x7_1_2 : L5_6x7_with 1 2 = true := by decide
lemma L5_6x7_1_3 : L5_6x7_with 1 3 = true := by decide
lemma L5_6x7_2_0 : L5_6x7_with 2 0 = true := by decide
lemma L5_6x7_2_1 : L5_6x7_with 2 1 = true := by decide
lemma L5_6x7_2_2 : L5_6x7_with 2 2 = true := by decide
lemma L5_6x7_2_3 : L5_6x7_with 2 3 = true := by decide
lemma L5_6x7_3_0 : L5_6x7_with 3 0 = true := by decide
lemma L5_6x7_3_1 : L5_6x7_with 3 1 = true := by decide
lemma L5_6x7_3_2 : L5_6x7_with 3 2 = true := by decide
lemma L5_6x7_3_3 : L5_6x7_with 3 3 = true := by decide

lemma L5_6x7_with_all : ∀ a < 4, ∀ b < 4, L5_6x7_with a b = true := by
  intro a ha b hb
  match a, b with
  | 0, 0 => exact L5_6x7_0_0
  | 0, 1 => exact L5_6x7_0_1
  | 0, 2 => exact L5_6x7_0_2
  | 0, 3 => exact L5_6x7_0_3
  | 1, 0 => exact L5_6x7_1_0
  | 1, 1 => exact L5_6x7_1_1
  | 1, 2 => exact L5_6x7_1_2
  | 1, 3 => exact L5_6x7_1_3
  | 2, 0 => exact L5_6x7_2_0
  | 2, 1 => exact L5_6x7_2_1
  | 2, 2 => exact L5_6x7_2_2
  | 2, 3 => exact L5_6x7_2_3
  | 3, 0 => exact L5_6x7_3_0
  | 3, 1 => exact L5_6x7_3_1
  | 3, 2 => exact L5_6x7_3_2
  | 3, 3 => exact L5_6x7_3_3
  | _ + 4, _ => omega
  | _, _ + 4 => omega

lemma L5_6x7_rect_zero {g : ℕ → ℕ → ℕ} (hb : ∀ i < 6, ∀ j < 7, g i j < 4)
    (hg : GoodRect 6 7 g) (h22 : g 2 2 = 0)
    (hAD22 : AD g 2 2) (hAD23 : AD g 2 3) :
    AD g 1 1 ∧ AD g 1 2 ∧ AD g 3 3 ∧ AD g 3 4 := by
  have h32 : g 3 2 = g 2 3 := hAD22
  have h33 : g 3 3 = g 2 4 := hAD23
  have h := L5_6x7_with_all (g 2 3) (hb 2 (by omega) 3 (by omega)) (g 2 4) (hb 2 (by omega) 4 (by omega))
  unfold L5_6x7_with at h
  dsimp only at h
  have h := a4 h hb 3 4
  have h := s1 h (by have t := u2 hg 2 2; simp only [h22, h33, h32] at t; exact t)
  have h := a4 h hb 2 1
  have h := a4 h hb 3 1
  have h := s1 h (by have t := u2 hg 2 1; simp only [h22, h33, h32] at t; exact t)
  have h := a4 h hb 1 2
  have h := a4 h hb 1 3
  have h := s1 h (by have t := u3 hg 1 2; simp only [h33, h32, h22] at t; exact t)
  have h := a4 h hb 1 1
  have h := s2 h (by have t := u2 hg 1 1; simp only [h22] at t; exact t)
    (by have t := u3 hg 1 1; simp only [h22, h32] at t; exact t)
  have h := a4 h hb 1 4
  have h := s2 h (by have t := u2 hg 1 2; simp only [h22] at t; exact t)
    (by have t := u3 hg 1 3; simp only [h33] at t; exact t)
  have h := a4 h hb 4 2
  have h := a4 h hb 4 3
  have h := s1 h (by have t := u3 hg 2 2; simp only [h22, h33, h32] at t; exact t)
  have h := a4 h hb 4 1
  have h := s2 h (by have t := u2 hg 3 1; simp only [h32, h33] at t; exact t)
    (by have t := u3 hg 2 1; simp only [h22, h32] at t; exact t)
  have h := a4 h hb 4 4
  have h := s2 h (by have t := u2 hg 3 2; simp only [h32, h33] at t; exact t)
    (by have t := u3 hg 2 3; simp only [h33] at t; exact t)
  have h := a4 h hb 2 0
  have h := a4 h hb 3 0
  have h := s1 h (by have t := u2 hg 2 0; simp only [h22, h32] at t; exact t)
  have h := a4 h hb 1 0
  have h := s2 h (by have t := u2 hg 1 0; simp only [h22] at t; exact t) (u3 hg 1 0)
  have h := a4 h hb 4 0
  have h := s2 h (by have t := u2 hg 3 0; simp only [h32] at t; exact t) (u3 hg 2 0)
  have h := a4 h hb 2 5
  have h := a4 h hb 3 5
  have h := s1 h (by have t := u2 hg 2 3; simp only [h33] at t; exact t)
  have h := a4 h hb 1 5
  have h := s2 h (u2 hg 1 3) (u3 hg 1 4)
  have h := a4 h hb 4 5
  have h := s2 h (by have t := u2 hg 3 3; simp only [h33] at t; exact t) (u3 hg 2 4)
  have h := a4 h hb 2 6
  have h := a4 h hb 3 6
  have h := s1 h (u2 hg 2 4)
  have h := a4 h hb 1 6
  have h := s2 h (u2 hg 1 4) (u3 hg 1 5)
  have h := a4 h hb 4 6
  have h := s2 h (u2 hg 3 4) (u3 hg 2 5)
  have h := a4 h hb 0 2
  have h := a4 h hb 0 3
  have h := s1 h (by have t := u3 hg 0 2; simp only [h22] at t; exact t)
  have h := a4 h hb 0 1
  have h := s2 h (u2 hg 0 1) (by have t := u3 hg 0 1; simp only [h22] at t; exact t)
  have h := a4 h hb 0 4
  have h := s2 h (u2 hg 0 2) (u3 hg 0 3)
  have h := a4 h hb 0 0
  have h := s2 h (u2 hg 0 0) (u3 hg 0 0)
  have h := a4 h hb 0 5
  have h := s2 h (u2 hg 0 3) (u3 hg 0 4)
  have h := a4 h hb 0 6
  have h := s2 h (u2 hg 0 4) (u3 hg 0 5)
  have h := a4 h hb 5 2
  have h := a4 h hb 5 3
  have h := s1 h (by have t := u3 hg 3 2; simp only [h32, h33] at t; exact t)
  have h := a4 h hb 5 1
  have h := s2 h (u2 hg 4 1) (by have t := u3 hg 3 1; simp only [h32] at t; exact t)
  have h := a4 h hb 5 4
  have h := s2 h (u2 hg 4 2) (by have t := u3 hg 3 3; simp only [h33] at t; exact t)
  have h := a4 h hb 5 0
  have h := s2 h (u2 hg 4 0) (u3 hg 3 0)
  have h := a4 h hb 5 5
  have h := s2 h (u2 hg 4 3) (u3 hg 3 4)
  have h := a4 h hb 5 6
  have h := s2 h (u2 hg 4 4) (u3 hg 3 5)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact e1
  · rw [AD, h22]; exact e2
  · exact e3
  · exact e4

lemma L5_6x7_rect {g : ℕ → ℕ → ℕ} (hb : ∀ i < 6, ∀ j < 7, g i j < 4)
    (hg : GoodRect 6 7 g) (hAD22 : AD g 2 2) (hAD23 : AD g 2 3) :
    AD g 1 1 ∧ AD g 1 2 ∧ AD g 3 3 ∧ AD g 3 4 := by
  let k := (4 - g 2 2) % 4
  let g' := shiftK_fn k g
  have hb' : ∀ i < 6, ∀ j < 7, g' i j < 4 := fun i _ j _ => Nat.mod_lt _ (by omega)
  have hg' : GoodRect 6 7 g' := goodRect_shiftK k hb hg
  have h22 : g' 2 2 = 0 := by have := hb 2 (by omega) 2 (by omega); simp only [g', shiftK_fn, k]; omega
  have ha22 := (shiftK_fn_AD k 2 2 (hb 3 (by omega) 2 (by omega)) (hb 2 (by omega) 3 (by omega))).mpr hAD22
  have ha23 := (shiftK_fn_AD k 2 3 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 4 (by omega))).mpr hAD23
  have hr := L5_6x7_rect_zero hb' hg' h22 ha22 ha23
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (shiftK_fn_AD k 1 1 (hb 2 (by omega) 1 (by omega)) (hb 1 (by omega) 2 (by omega))).mp hr.1
  · exact (shiftK_fn_AD k 1 2 (hb 2 (by omega) 2 (by omega)) (hb 1 (by omega) 3 (by omega))).mp hr.2.1
  · exact (shiftK_fn_AD k 3 3 (hb 4 (by omega) 3 (by omega)) (hb 3 (by omega) 4 (by omega))).mp hr.2.2.1
  · exact (shiftK_fn_AD k 3 4 (hb 4 (by omega) 4 (by omega)) (hb 3 (by omega) 5 (by omega))).mp hr.2.2.2

lemma L1_on_C {R C r c : ℕ} {v : Rect R C} (hv : GoodR R C v)
    (hr1 : 2 ≤ r) (hr2 : r + 4 ≤ R) (hc1 : 2 ≤ c) (hc2 : c + 4 ≤ C) :
    AD (ent v) r c ∨ MD (ent v) r c := by
  have hsub := hv.subgrid (H := 6) (W := 6) (i0 := r - 2) (j0 := c - 2) (by omega) (by omega)
  have hl1 := L1_rect (fun i _ j _ => ent_lt4 v (r - 2 + i) (c - 2 + j)) hsub
  have e1 : r - 2 + 2 = r := by omega
  have e2 : r - 2 + 3 = r + 1 := by omega
  have e3 : c - 2 + 2 = c := by omega
  have e4 : c - 2 + 3 = c + 1 := by omega
  simpa [AD, MD, e1, e2, e3, e4] using hl1

lemma row_prop_right {R C r c0 : ℕ} {v : Rect R C} (hv : GoodR R C v)
    (hr1 : 2 ≤ r) (hr2 : r + 4 ≤ R) (hc1 : 2 ≤ c0) (_hc2 : c0 + 4 ≤ C)
    (hAD0 : AD (ent v) r c0) (hnMD0 : ¬ MD (ent v) r c0) :
    ∀ k, c0 + k + 4 ≤ C →
      AD (ent v) r (c0 + k) ∧
        (MD (ent v) r (c0 + k) → ∃ k', k = k' + 1 ∧ AD (ent v) r (c0 + k') ∧ ¬ MD (ent v) r (c0 + k')) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨hAD0, fun hmd => False.elim (hnMD0 hmd)⟩
  | succ k ih =>
    intro hkm
    have ihk := ih (by omega)
    have hADc := ihk.1
    by_cases hMDc : MD (ent v) r (c0 + k)
    · rcases ihk.2 hMDc with ⟨k', rfl, hADp, hnMDp⟩
      have hl1 : AD (ent v) r (c0 + (k' + 1) + 1) ∨ MD (ent v) r (c0 + (k' + 1) + 1) :=
        L1_on_C hv hr1 hr2 (by omega) (by omega)
      have hADn : AD (ent v) r (c0 + (k' + 1) + 1) := by
        rcases hl1 with h | h
        · exact h
        · exfalso
          have hsub := hv.subgrid (H := 6) (W := 8) (i0 := r - 2) (j0 := c0 + k' - 2) (by omega) (by omega)
          have e1 : r - 2 + 2 = r := by omega
          have e2 : r - 2 + 3 = r + 1 := by omega
          have e3 : c0 + k' - 2 + 2 = c0 + k' := by omega
          have e4 : c0 + k' - 2 + 3 = c0 + (k' + 1) := by omega
          have e5 : c0 + k' - 2 + 4 = c0 + (k' + 1) + 1 := by omega
          have e6 : c0 + k' - 2 + 5 = c0 + (k' + 1) + 2 := by omega
          have hADp' : ent v (r + 1) (c0 + k') = ent v r (c0 + (k' + 1)) := by
            simpa [AD, Nat.add_assoc] using hADp
          have hnMDp' : ent v (r + 1) (c0 + (k' + 1)) ≠ ent v r (c0 + k') := by
            simpa [MD, Nat.add_assoc] using hnMDp
          exact L2p_rect (fun i _ j _ => ent_lt4 v (r - 2 + i) (c0 + k' - 2 + j)) hsub
            (by simpa [AD, e1, e2, e3, e4] using hADp')
            (by simpa [MD, e1, e2, e3, e4] using hnMDp')
            (by simpa [AD, e1, e2, e4, e5] using hADc)
            (by simpa [MD, e1, e2, e4, e5] using hMDc)
            (by simpa [MD, e1, e2, e5, e6] using h)
            (by
              intro hcon
              have hcon' : AD (ent v) r (c0 + (k' + 1) + 1) := by
                simpa [AD, e1, e2, e5, e6] using hcon
              exact no_adj_AD_MD_H hv (by omega) (by omega) ⟨hADc, hMDc, hcon', h⟩)
      refine ⟨hADn, fun hMDn => False.elim ?_⟩
      exact no_adj_AD_MD_H hv (by omega) (by omega) ⟨hADc, hMDc, hADn, hMDn⟩
    · have hsub := hv.subgrid (H := 6) (W := 7) (i0 := r - 2) (j0 := c0 + k - 2) (by omega) (by omega)
      have e1 : r - 2 + 2 = r := by omega
      have e2 : r - 2 + 3 = r + 1 := by omega
      have e3 : c0 + k - 2 + 2 = c0 + k := by omega
      have e4 : c0 + k - 2 + 3 = c0 + k + 1 := by omega
      have e5 : c0 + k - 2 + 4 = c0 + k + 2 := by omega
      have hADn : AD (ent v) r (c0 + (k + 1)) := by
        have hl2 := L2_rect (fun i _ j _ => ent_lt4 v (r - 2 + i) (c0 + k - 2 + j)) hsub
          (by simpa [AD, e1, e2, e3, e4] using hADc)
          (by simpa [MD, e1, e2, e3, e4] using hMDc)
        simpa [AD, e1, e2, e4, e5, Nat.add_assoc] using hl2
      exact ⟨hADn, fun _ => ⟨k, rfl, hADc, hMDc⟩⟩

lemma row_prop_all {R C r c0 : ℕ} {v : Rect R C} (hv : GoodR R C v)
    (hr1 : 2 ≤ r) (hr2 : r + 4 ≤ R) (hc1 : 2 ≤ c0) (hc2 : c0 + 4 ≤ C)
    (hAD0 : AD (ent v) r c0) (hnMD0 : ¬ MD (ent v) r c0) :
    ∀ c, 2 ≤ c → c + 4 ≤ C → AD (ent v) r c := by
  intro c hc3 hc4
  by_cases hle : c0 ≤ c
  · have h := (row_prop_right hv hr1 hr2 hc1 hc2 hAD0 hnMD0 (c - c0) (by omega)).1
    have ec : c0 + (c - c0) = c := by omega
    rwa [ec] at h
  · have hv' : GoodR R C (rot180 v) := rot180_goodR hv
    have hAD' : AD (ent (rot180 v)) (R - 2 - r) (C - 2 - c0) := by
      rw [rot180_AD_iff v (by omega) (by omega)]
      exact hAD0
    have hnMD' : ¬ MD (ent (rot180 v)) (R - 2 - r) (C - 2 - c0) := by
      rw [rot180_MD_iff v (by omega) (by omega)]
      exact hnMD0
    have h := (row_prop_right hv' (by omega) (by omega) (by omega) (by omega) hAD' hnMD' (c0 - c) (by omega)).1
    have ec : C - 2 - c0 + (c0 - c) = C - 2 - c := by omega
    rw [ec, rot180_AD_iff v (by omega) (by omega)] at h
    exact h

lemma col_prop_all {R C r0 c : ℕ} {v : Rect R C} (hv : GoodR R C v)
    (hr1 : 2 ≤ r0) (hr2 : r0 + 4 ≤ R) (hc1 : 2 ≤ c) (hc2 : c + 4 ≤ C)
    (hAD0 : AD (ent v) r0 c) (hnMD0 : ¬ MD (ent v) r0 c) :
    ∀ r, 2 ≤ r → r + 4 ≤ R → AD (ent v) r c := by
  intro r hr3 hr4
  have hv' : GoodR C R (trans_neg v) := trans_neg_goodR hv
  have hAD' : AD (ent (trans_neg v)) c r0 := (trans_neg_AD_iff v (by omega) (by omega)).mpr hAD0
  have hnMD' : ¬ MD (ent (trans_neg v)) c r0 := by
    rw [trans_neg_MD_iff v (by omega) (by omega)]
    exact hnMD0
  have h := row_prop_all hv' hc1 hc2 hr1 hr2 hAD' hnMD' r hr3 hr4
  exact (trans_neg_AD_iff v (by omega) (by omega)).mp h

lemma full_C_prop_above {R C r0 c0 : ℕ} (_hR : 7 ≤ R) (hC : 7 ≤ C) {v : Rect R C} (hv : GoodR R C v)
    (hr1 : 2 ≤ r0) (hr2 : r0 + 4 ≤ R) (hc1 : 2 ≤ c0) (hc2 : c0 + 4 ≤ C)
    (hAD0 : AD (ent v) r0 c0) (hnMD0 : ¬ MD (ent v) r0 c0) :
    ∀ r, r0 ≤ r → r + 4 ≤ R → ∀ c, 2 ≤ c → c + 4 ≤ C → AD (ent v) r c := by
  intro r hle hr4
  by_cases heq : r = r0
  · subst heq
    exact row_prop_all hv hr1 hr2 hc1 hc2 hAD0 hnMD0
  · have hlt : r0 < r := by omega
    have hAD_r_c0 : AD (ent v) r c0 := col_prop_all hv hr1 hr2 hc1 hc2 hAD0 hnMD0 r (by omega) hr4
    by_cases hMDr : MD (ent v) r c0
    · have hAD_rm1 : AD (ent v) (r - 1) c0 := col_prop_all hv hr1 hr2 hc1 hc2 hAD0 hnMD0 (r - 1) (by omega) (by omega)
      have hnMD_rm1 : ¬ MD (ent v) (r - 1) c0 := by
        intro hcon
        have e : (r - 1) + 1 = r := by omega
        exact no_adj_AD_MD_V hv (by omega) (by omega) ⟨hAD_rm1, hcon, by simpa [e] using hAD_r_c0, by simpa [e] using hMDr⟩
      have hAD_rm1' : ent v r c0 = ent v (r - 1) (c0 + 1) := by
        have e : (r - 1) + 1 = r := by omega
        have t := hAD_rm1; rw [AD, e] at t; exact t
      have hnMD_rm1' : ent v r (c0 + 1) ≠ ent v (r - 1) c0 := by
        have e : (r - 1) + 1 = r := by omega
        have t := hnMD_rm1; rw [MD, e] at t; exact t
      by_cases hc_right : c0 + 5 ≤ C
      · have hl1 := L1_on_C hv (r := r) (c := c0 + 1) (by omega) hr4 (by omega) hc_right
        have hAD_rc1 : AD (ent v) r (c0 + 1) := by
          rcases hl1 with h | h
          · exact h
          · exfalso
            have hsub := hv.subgrid (H := 7) (W := 7) (i0 := r - 3) (j0 := c0 - 2) (by omega) (by omega)
            have er1 : r - 3 + 2 = r - 1 := by omega
            have er2 : r - 3 + 3 = r := by omega
            have er3 : r - 3 + 4 = r + 1 := by omega
            have ec1 : c0 - 2 + 2 = c0 := by omega
            have ec2 : c0 - 2 + 3 = c0 + 1 := by omega
            have ec3 : c0 - 2 + 4 = c0 + 2 := by omega
            exact L2b_rect (fun i _ j _ => ent_lt4 v (r - 3 + i) (c0 - 2 + j)) hsub
              (by simpa [AD, er1, er2, ec1, ec2] using hAD_rm1')
              (by simpa [MD, er1, er2, ec1, ec2] using hnMD_rm1')
              (by simpa [AD, er2, er3, ec1, ec2] using hAD_r_c0)
              (by simpa [MD, er2, er3, ec1, ec2] using hMDr)
              (by simpa [MD, er2, er3, ec2, ec3] using h)
              (by
                intro hcon
                have hcon' : AD (ent v) r (c0 + 1) := by simpa [AD, er2, er3, ec2, ec3] using hcon
                exact no_adj_AD_MD_H hv (by omega) (by omega) ⟨hAD_r_c0, hMDr, hcon', h⟩)
        have hnMD_rc1 : ¬ MD (ent v) r (c0 + 1) :=
          fun hcon => no_adj_AD_MD_H hv (by omega) (by omega) ⟨hAD_r_c0, hMDr, hAD_rc1, hcon⟩
        exact row_prop_all hv (by omega) hr4 (by omega) hc_right hAD_rc1 hnMD_rc1
      · have hc_left : 3 ≤ c0 := by omega
        have hl1 := L1_on_C hv (r := r) (c := c0 - 1) (by omega) hr4 (by omega) (by omega)
        have hAD_rcl : AD (ent v) r (c0 - 1) := by
          rcases hl1 with h | h
          · exact h
          · exfalso
            have hsub := hv.subgrid (H := 7) (W := 7) (i0 := r - 3) (j0 := c0 - 3) (by omega) (by omega)
            have er1 : r - 3 + 2 = r - 1 := by omega
            have er2 : r - 3 + 3 = r := by omega
            have er3 : r - 3 + 4 = r + 1 := by omega
            have ec1 : c0 - 3 + 2 = c0 - 1 := by omega
            have ec2 : c0 - 3 + 3 = c0 := by omega
            have ec3 : c0 - 3 + 4 = c0 + 1 := by omega
            have e_add : (c0 - 1) + 1 = c0 := by omega
            exact L2bm_rect (fun i _ j _ => ent_lt4 v (r - 3 + i) (c0 - 3 + j)) hsub
              (by simpa [AD, er1, er2, ec2, ec3] using hAD_rm1')
              (by simpa [MD, er1, er2, ec2, ec3] using hnMD_rm1')
              (by simpa [AD, er2, er3, ec2, ec3] using hAD_r_c0)
              (by simpa [MD, er2, er3, ec2, ec3] using hMDr)
              (by simpa [MD, er2, er3, ec1, ec2, e_add] using h)
              (by
                intro hcon
                have hcon' : AD (ent v) r (c0 - 1) := by simpa [AD, er2, er3, ec1, ec2, e_add] using hcon
                have hcon'' : ent v (r + 1) (c0 - 1) = ent v r c0 := by rwa [AD, e_add] at hcon'
                have hh : ent v (r + 1) c0 = ent v r (c0 - 1) := by rwa [MD, e_add] at h
                exact no_adj_AD_MD_H hv (r := r) (c := c0 - 1) (by omega) (by omega)
                  ⟨by simpa [AD, e_add] using hcon'', by simpa [MD, e_add] using hh,
                   by simpa [AD, e_add] using hAD_r_c0, by simpa [MD, e_add] using hMDr⟩)
        have hnMD_rcl : ¬ MD (ent v) r (c0 - 1) := by
          intro hcon
          have e_add : (c0 - 1) + 1 = c0 := by omega
          exact no_adj_AD_MD_H hv (r := r) (c := c0 - 1) (by omega) (by omega)
            ⟨hAD_rcl, hcon, by simpa [e_add] using hAD_r_c0, by simpa [e_add] using hMDr⟩
        exact row_prop_all hv (by omega) hr4 (by omega) (by omega) hAD_rcl hnMD_rcl
    · exact row_prop_all hv (by omega) hr4 hc1 hc2 hAD_r_c0 hMDr

lemma full_C_prop {R C r0 c0 : ℕ} (hR : 6 ≤ R) (hC : 7 ≤ C) {v : Rect R C} (hv : GoodR R C v)
    (hr1 : 2 ≤ r0) (hr2 : r0 + 4 ≤ R) (hc1 : 2 ≤ c0) (hc2 : c0 + 4 ≤ C)
    (hAD0 : AD (ent v) r0 c0) (hnMD0 : ¬ MD (ent v) r0 c0) :
    ∀ r c, 2 ≤ r → r + 4 ≤ R → 2 ≤ c → c + 4 ≤ C → AD (ent v) r c := by
  intro r c hr3 hr4 hc3 hc4
  by_cases hR6 : R = 6
  · have er : r = r0 := by omega
    subst er
    exact row_prop_all hv hr1 hr2 hc1 hc2 hAD0 hnMD0 c hc3 hc4
  · have hR7 : 7 ≤ R := by omega
    by_cases hle : r0 ≤ r
    · exact full_C_prop_above hR7 hC hv hr1 hr2 hc1 hc2 hAD0 hnMD0 r hle hr4 c hc3 hc4
    · have hv' : GoodR R C (rot180 v) := rot180_goodR hv
      have hAD' : AD (ent (rot180 v)) (R - 2 - r0) (C - 2 - c0) := by
        rw [rot180_AD_iff v (by omega) (by omega)]
        exact hAD0
      have hnMD' : ¬ MD (ent (rot180 v)) (R - 2 - r0) (C - 2 - c0) := by
        rw [rot180_MD_iff v (by omega) (by omega)]
        exact hnMD0
      have h := full_C_prop_above hR7 hC hv' (by omega) (by omega) (by omega) (by omega)
        hAD' hnMD' (R - 2 - r) (by omega) (by omega) (C - 2 - c) (by omega) (by omega)
      rw [rot180_AD_iff v (by omega) (by omega)] at h
      exact h

def Good_AD (R C : ℕ) (v : Rect R C) : Prop :=
  GoodR R C v ∧ ∀ r c, 2 ≤ r → r + 4 ≤ R → 2 ≤ c → c + 4 ≤ C → AD (ent v) r c

def Good_MD (R C : ℕ) (v : Rect R C) : Prop :=
  GoodR R C v ∧ ∀ r c, 2 ≤ r → r + 4 ≤ R → 2 ≤ c → c + 4 ≤ C → MD (ent v) r c

lemma good_AD_iff_mirror_MD {R C : ℕ} (v : Rect R C) :
    Good_AD R C (mirrorH_neg v) ↔ Good_MD R C v := by
  constructor
  · rintro ⟨hg, had⟩
    refine ⟨by simpa [mirrorH_neg_invol] using mirrorH_neg_goodR hg, fun r c hr1 hr2 hc1 hc2 => ?_⟩
    have h := had r (C - 2 - c) hr1 hr2 (by omega) (by omega)
    rw [mirrorH_neg_AD_iff v (by omega) (by omega)] at h
    exact h
  · rintro ⟨hg, hmd⟩
    refine ⟨mirrorH_neg_goodR hg, fun r c hr1 hr2 hc1 hc2 => ?_⟩
    have e : c = C - 2 - (C - 2 - c) := by omega
    rw [e, mirrorH_neg_AD_iff v (by omega) (by omega)]
    exact hmd r (C - 2 - c) hr1 hr2 (by omega) (by omega)

lemma goodR_dichotomy {R C : ℕ} (hR : 6 ≤ R) (hC : 7 ≤ C) {v : Rect R C} (hv : GoodR R C v) :
    Good_AD R C v ∨ Good_MD R C v := by
  have h22 := L1_on_C hv (r := 2) (c := 2) (by omega) (by omega) (by omega) (by omega)
  have h23 := L1_on_C hv (r := 2) (c := 3) (by omega) (by omega) (by omega) (by omega)
  by_cases had22 : AD (ent v) 2 2
  · by_cases hmd22 : MD (ent v) 2 2
    · by_cases had23 : AD (ent v) 2 3
      · have hnmd23 : ¬ MD (ent v) 2 3 :=
          fun hmd23 => no_adj_AD_MD_H hv (by omega) (by omega) ⟨had22, hmd22, had23, hmd23⟩
        left
        exact ⟨hv, full_C_prop hR hC hv (by omega) (by omega) (by omega) (by omega) had23 hnmd23⟩
      · have hmd23 : MD (ent v) 2 3 := h23.resolve_left had23
        right
        rw [← good_AD_iff_mirror_MD]
        have hv' := mirrorH_neg_goodR hv
        have hAD' : AD (ent (mirrorH_neg v)) 2 (C - 5) := by
          have ec : C - 5 = C - 2 - 3 := by omega
          rw [ec, mirrorH_neg_AD_iff v (by omega) (by omega)]
          exact hmd23
        have hnMD' : ¬ MD (ent (mirrorH_neg v)) 2 (C - 5) := by
          have ec : C - 5 = C - 2 - 3 := by omega
          rw [ec, mirrorH_neg_MD_iff v (by omega) (by omega)]
          exact had23
        exact ⟨hv', full_C_prop hR hC hv' (by omega) (by omega) (by omega) (by omega) hAD' hnMD'⟩
    · left
      exact ⟨hv, full_C_prop hR hC hv (by omega) (by omega) (by omega) (by omega) had22 hmd22⟩
  · have hmd22 : MD (ent v) 2 2 := h22.resolve_left had22
    right
    rw [← good_AD_iff_mirror_MD]
    have hv' := mirrorH_neg_goodR hv
    have hAD' : AD (ent (mirrorH_neg v)) 2 (C - 4) := by
      have ec : C - 4 = C - 2 - 2 := by omega
      rw [ec, mirrorH_neg_AD_iff v (by omega) (by omega)]
      exact hmd22
    have hnMD' : ¬ MD (ent (mirrorH_neg v)) 2 (C - 4) := by
      have ec : C - 4 = C - 2 - 2 := by omega
      rw [ec, mirrorH_neg_MD_iff v (by omega) (by omega)]
      exact had22
    exact ⟨hv', full_C_prop hR hC hv' (by omega) (by omega) (by omega) (by omega) hAD' hnMD'⟩

lemma good_AD_MD_disjoint {R C : ℕ} (hR : 6 ≤ R) (hC : 7 ≤ C) {v : Rect R C} :
    ¬ (Good_AD R C v ∧ Good_MD R C v) := by
  rintro ⟨⟨hv, had⟩, ⟨_, hmd⟩⟩
  exact no_adj_AD_MD_H hv (by omega) (by omega)
    ⟨had 2 2 (by omega) (by omega) (by omega) (by omega),
     hmd 2 2 (by omega) (by omega) (by omega) (by omega),
     had 2 3 (by omega) (by omega) (by omega) (by omega),
     hmd 2 3 (by omega) (by omega) (by omega) (by omega)⟩

lemma AD_row1 {R C : ℕ} (hR : 6 ≤ R) (hC : 7 ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 5 ≤ C) : AD (ent v) 1 j := by
  by_cases hR6 : R = 6
  · subst hR6
    by_cases hj : j = 1
    · subst hj
      have hsub := hv.1.subgrid (H := 6) (W := 7) (i0 := 0) (j0 := 0) (by omega) (by omega)
      have hl := L5_6x7_rect (fun i _ k _ => ent_lt4 v (0 + i) (0 + k)) hsub
        (by simpa [AD] using hv.2 2 2 (by omega) (by omega) (by omega) (by omega))
        (by simpa [AD] using hv.2 2 3 (by omega) (by omega) (by omega) (by omega))
      simpa [AD] using hl.1
    · have hsub := hv.1.subgrid (H := 6) (W := 7) (i0 := 0) (j0 := j - 2) (by omega) (by omega)
      have ec0 : j - 2 + 2 = j := by omega
      have ec1 : j - 2 + 3 = j + 1 := by omega
      have ec2 : j - 2 + 4 = j + 2 := by omega
      have hl := L5_6x7_rect (fun i _ k _ => ent_lt4 v (0 + i) (j - 2 + k)) hsub
        (by simpa [AD, ec0, ec1] using hv.2 2 j (by omega) (by omega) (by omega) (by omega))
        (by simpa [AD, ec1, ec2] using hv.2 2 (j + 1) (by omega) (by omega) (by omega) (by omega))
      simpa [AD, ec0, ec1] using hl.2.1
  · have hR7 : 7 ≤ R := by omega
    by_cases hj : j = 1
    · subst hj
      have hsub := hv.1.subgrid (H := 5) (W := 7) (i0 := 0) (j0 := 0) (by omega) (by omega)
      have hl5 := L5_rect (fun i _ k _ => ent_lt4 v (0 + i) (0 + k)) hsub
        (by simpa [AD] using hv.2 2 2 (by omega) (by omega) (by omega) (by omega))
        (by simpa [AD] using hv.2 2 3 (by omega) (by omega) (by omega) (by omega))
        (by simpa [AD] using hv.2 3 2 (by omega) (by omega) (by omega) (by omega))
        (by simpa [AD] using hv.2 3 3 (by omega) (by omega) (by omega) (by omega))
      simpa [AD] using hl5.2
    · have hsub := hv.1.subgrid (H := 5) (W := 7) (i0 := 0) (j0 := j - 2) (by omega) (by omega)
      have ec0 : j - 2 + 2 = j := by omega
      have ec1 : j - 2 + 3 = j + 1 := by omega
      have ec2 : j - 2 + 4 = j + 2 := by omega
      have hl5 := L5_rect (fun i _ k _ => ent_lt4 v (0 + i) (j - 2 + k)) hsub
        (by simpa [AD, ec0, ec1] using hv.2 2 j (by omega) (by omega) (by omega) (by omega))
        (by simpa [AD, ec1, ec2] using hv.2 2 (j + 1) (by omega) (by omega) (by omega) (by omega))
        (by simpa [AD, ec0, ec1] using hv.2 3 j (by omega) (by omega) (by omega) (by omega))
        (by simpa [AD, ec1, ec2] using hv.2 3 (j + 1) (by omega) (by omega) (by omega) (by omega))
      simpa [AD, ec0, ec1] using hl5.1

lemma AD_row_R3 {R C : ℕ} (hR : 6 ≤ R) (hC : 7 ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    {j : ℕ} (hj1 : 3 ≤ j) (hj2 : j + 3 ≤ C) : AD (ent v) (R - 3) j := by
  have hv' : Good_AD R C (rot180 v) := by
    refine ⟨rot180_goodR hv.1, fun r c hr1 hr2 hc1 hc2 => ?_⟩
    have er : r = R - 2 - (R - 2 - r) := by omega
    have ec : c = C - 2 - (C - 2 - c) := by omega
    rw [er, ec, rot180_AD_iff v (by omega) (by omega)]
    exact hv.2 (R - 2 - r) (C - 2 - c) (by omega) (by omega) (by omega) (by omega)
  have h := AD_row1 hR hC hv' (j := C - 2 - j) (by omega) (by omega)
  have er : 1 = R - 2 - (R - 3) := by omega
  rw [er, rot180_AD_iff v (by omega) (by omega)] at h
  exact h

lemma AD_col1 {R C : ℕ} (hR : 7 ≤ R) (hC : 7 ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 5 ≤ R) : AD (ent v) i 1 := by
  have hv' : Good_AD C R (trans_neg v) := by
    refine ⟨trans_neg_goodR hv.1, fun r c hr1 hr2 hc1 hc2 => ?_⟩
    rw [trans_neg_AD_iff v (by omega) (by omega)]
    exact hv.2 c r hc1 hc2 hr1 hr2
  have h := AD_row1 (by omega) hR hv' hi1 hi2
  exact (trans_neg_AD_iff v (by omega) (by omega)).mp h

lemma AD_col_C3 {R C : ℕ} (hR : 7 ≤ R) (hC : 7 ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    {i : ℕ} (hi1 : 3 ≤ i) (hi2 : i + 3 ≤ R) : AD (ent v) i (C - 3) := by
  have hv' : Good_AD C R (trans_neg v) := by
    refine ⟨trans_neg_goodR hv.1, fun r c hr1 hr2 hc1 hc2 => ?_⟩
    rw [trans_neg_AD_iff v (by omega) (by omega)]
    exact hv.2 c r hc1 hc2 hr1 hr2
  have h := AD_row_R3 (by omega) hR hv' hi1 hi2
  exact (trans_neg_AD_iff v (by omega) (by omega)).mp h

def InDm (R C i j : ℕ) : Prop :=
  1 ≤ i ∧ i + 2 ≤ R ∧ 1 ≤ j ∧ j + 2 ≤ C ∧ i ≤ j + (R - 5) ∧ j ≤ i + (C - 5)

lemma AD_on_Dm {R C : ℕ} (_hR : 6 ≤ R) (hC : 7 ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    {i j : ℕ} (h1 : InDm R C i j) (h2 : InDm R C (i + 1) (j - 1)) (hj : 1 ≤ j) :
    AD (ent v) i (j - 1) := by
  rcases h1 with ⟨hi1, hi2, hj1, hj2, hij1, hij2⟩
  rcases h2 with ⟨hi1', hi2', hj1', hj2', hij1', hij2'⟩
  have hjm1 : 1 ≤ j - 1 := by omega
  by_cases hi_low : i = 1
  · subst hi_low
    exact AD_row1 _hR hC hv hjm1 (by omega)
  · by_cases hi_high : i = R - 3
    · subst hi_high
      exact AD_row_R3 _hR hC hv (by omega) (by omega)
    · by_cases hj_low : j - 1 = 1
      · rw [hj_low]
        by_cases hR6 : R = 6
        · exfalso; omega
        · exact AD_col1 (by omega) hC hv hi1 (by omega)
      · by_cases hj_high : j - 1 = C - 3
        · rw [hj_high]
          by_cases hR6 : R = 6
          · exfalso; omega
          · exact AD_col_C3 (by omega) hC hv (by omega) (by omega)
        · exact hv.2 i (j - 1) (by omega) (by omega) (by omega) (by omega)

def iMid (R C k : ℕ) : ℕ :=
  if k ≤ R then k / 2
  else if k ≤ C then R / 2
  else R - 1 - (R + C - 2 - k) / 2

def fDiag {R C : ℕ} (v : Rect R C) (k : ℕ) : ℕ :=
  ent v (iMid R C k) (k - iMid R C k)

lemma mid_in_Dm {R C k : ℕ} (hR : 6 ≤ R) (hRC : R ≤ C) (hk1 : 2 ≤ k) (hk2 : k + 4 ≤ R + C) :
    InDm R C (iMid R C k) (k - iMid R C k) := by
  dsimp [iMid, InDm]
  split_ifs with h1 h2
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma diamond_diag_down {R C : ℕ} (hR : 6 ≤ R) (hRC : R ≤ C) (hC : 7 ≤ C)
    {v : Rect R C} (hv : Good_AD R C v)
    {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k + 4 ≤ R + C) :
    ∀ d i j, i + j = k → InDm R C i j → iMid R C k ≤ i → i - iMid R C k = d → ent v i j = fDiag v k := by
  intro d
  induction d with
  | zero =>
    intro i j hik _ hle hdiff
    have hi : i = iMid R C k := by omega
    have hj : j = k - iMid R C k := by omega
    subst hi; subst hj; rfl
  | succ d ih =>
    intro i j hik hij hle hdiff
    have hi_gt : iMid R C k < i := by omega
    have hmid := mid_in_Dm hR hRC hk1 hk2
    have hprev_in : InDm R C (i - 1) (j + 1) := by
      rcases hij with ⟨h1, h2, h3, h4, h5, h6⟩
      rcases hmid with ⟨m1, m2, m3, m4, m5, m6⟩
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have had : AD (ent v) (i - 1) j := by
      have h1' : InDm R C (i - 1) (j + 1) := hprev_in
      have h2' : InDm R C ((i - 1) + 1) ((j + 1) - 1) := by
        have ei : (i - 1) + 1 = i := by omega
        have ej : (j + 1) - 1 = j := by omega
        rw [ei, ej]; exact hij
      have h_ad := AD_on_Dm hR hC hv h1' h2' (by omega)
      have ej : (j + 1) - 1 = j := by omega
      rwa [ej] at h_ad
    have heq : ent v i j = ent v (i - 1) (j + 1) := by
      have ei : (i - 1) + 1 = i := by omega
      have h := had; rw [AD, ei] at h; exact h
    rw [heq]
    exact ih (i - 1) (j + 1) (by omega) hprev_in (by omega) (by omega)

lemma diamond_diag_up {R C : ℕ} (hR : 6 ≤ R) (hRC : R ≤ C) (hC : 7 ≤ C)
    {v : Rect R C} (hv : Good_AD R C v)
    {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k + 4 ≤ R + C) :
    ∀ d i j, i + j = k → InDm R C i j → i ≤ iMid R C k → iMid R C k - i = d → ent v i j = fDiag v k := by
  intro d
  induction d with
  | zero =>
    intro i j hik _ hle hdiff
    have hi : i = iMid R C k := by omega
    have hj : j = k - iMid R C k := by omega
    subst hi; subst hj; rfl
  | succ d ih =>
    intro i j hik hij hle hdiff
    have hi_lt : i < iMid R C k := by omega
    have hmid := mid_in_Dm hR hRC hk1 hk2
    have hnext_in : InDm R C (i + 1) (j - 1) := by
      rcases hij with ⟨h1, h2, h3, h4, h5, h6⟩
      rcases hmid with ⟨m1, m2, m3, m4, m5, m6⟩
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have had : AD (ent v) i (j - 1) :=
      AD_on_Dm hR hC hv hij hnext_in (by rcases hnext_in with ⟨_, _, hj1, _⟩; omega)
    have hj1 : 1 ≤ j := by
      rcases hij with ⟨_, _, _, _⟩
      rcases hmid with ⟨_, _, _, _⟩
      omega
    have heq : ent v i j = ent v (i + 1) (j - 1) := by
      have ej : (j - 1) + 1 = j := by omega
      have h := had; rw [AD, ej] at h; exact h.symm
    rw [heq]
    exact ih (i + 1) (j - 1) (by omega) hnext_in (by omega) (by omega)

theorem diamond_diag {R C : ℕ} (hR : 6 ≤ R) (hRC : R ≤ C) (hC : 7 ≤ C)
    {v : Rect R C} (hv : Good_AD R C v) {i j : ℕ} (hij : InDm R C i j) :
    ent v i j = fDiag v (i + j) := by
  have hk1 : 2 ≤ i + j := by rcases hij with ⟨h1, _, h3, _⟩; omega
  have hk2 : i + j + 4 ≤ R + C := by rcases hij with ⟨_, h2, _, h4, _⟩; omega
  by_cases hle : iMid R C (i + j) ≤ i
  · exact diamond_diag_down hR hRC hC hv hk1 hk2 (i - iMid R C (i + j)) i j rfl hij hle rfl
  · exact diamond_diag_up hR hRC hC hv hk1 hk2 (iMid R C (i + j) - i) i j rfl hij (by omega) rfl

lemma L4_ups6 (a b c d : ℕ) :
    ups6 a b c d c b =
      ((if a ≠ b then 1 else 0) + (if b ≠ c then 1 else 0) + (if c ≠ d then 1 else 0) == 1) := by
  unfold ups6 lt1
  congr 1
  split_ifs <;> omega

theorem fDiag_step3 {R C : ℕ} (hR : 6 ≤ R) (hRC : R ≤ C) (hC : 7 ≤ C)
    {v : Rect R C} (hv : Good_AD R C v) {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k + 7 ≤ R + C) :
    (if fDiag v k ≠ fDiag v (k + 1) then 1 else 0) +
      (if fDiag v (k + 1) ≠ fDiag v (k + 2) then 1 else 0) +
      (if fDiag v (k + 2) ≠ fDiag v (k + 3) then 1 else 0) = 1 := by
  by_cases hk_le : k ≤ 2 * R - 7
  · by_cases heven : k % 2 = 0
    · let t := k / 2
      have hk_eq : k = 2 * t := by omega
      have hu := hv.1.ups23 (i := t) (j := t) (by omega) (by omega)
      have h00 : ent v t t = fDiag v k := by
        rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, hk_eq]
        ring_nf
      have h01 : ent v t (t + 1) = fDiag v (k + 1) := by
        rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
        congr 1; omega
      have h02 : ent v t (t + 2) = fDiag v (k + 2) := by
        rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
        congr 1; omega
      have h12 : ent v (t + 1) (t + 2) = fDiag v (k + 3) := by
        rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
        congr 1; omega
      have h11 : ent v (t + 1) (t + 1) = fDiag v (k + 2) := by
        rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
        congr 1; omega
      have h10 : ent v (t + 1) t = fDiag v (k + 1) := by
        rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
        congr 1; omega
      rw [h00, h01, h02, h12, h11, h10, L4_ups6, beq_iff_eq] at hu
      exact hu
    · let t := (k - 1) / 2
      have hk_eq : k = 2 * t + 1 := by omega
      have hu := hv.1.ups32 (i := t) (j := t + 1) (by omega) (by omega)
      have h00 : ent v t (t + 1) = fDiag v k := by
        rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
        congr 1; omega
      have h01 : ent v t (t + 2) = fDiag v (k + 1) := by
        rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
        congr 1; omega
      have h11 : ent v (t + 1) (t + 2) = fDiag v (k + 2) := by
        rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
        congr 1; omega
      have h21 : ent v (t + 2) (t + 2) = fDiag v (k + 3) := by
        rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
        congr 1; omega
      have h20 : ent v (t + 2) (t + 1) = fDiag v (k + 2) := by
        rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
        congr 1; omega
      have h10 : ent v (t + 1) (t + 1) = fDiag v (k + 1) := by
        rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
        congr 1; omega
      have e_t11 : t + 1 + 1 = t + 2 := by omega
      simp only [e_t11] at hu
      rw [h00, h01, h11, h21, h20, h10, L4_ups6, beq_iff_eq] at hu
      exact hu
  · let i0 := R - 3
    let j0 := k - (R - 3)
    have hi0j0 : i0 + j0 = k := by omega
    have hu := hv.1.ups23 (i := i0) (j := j0) (by omega) (by omega)
    have h00 : ent v i0 j0 = fDiag v k := by
      rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, hi0j0]
    have h01 : ent v i0 (j0 + 1) = fDiag v (k + 1) := by
      rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
      congr 1; omega
    have h02 : ent v i0 (j0 + 2) = fDiag v (k + 2) := by
      rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
      congr 1; omega
    have h12 : ent v (i0 + 1) (j0 + 2) = fDiag v (k + 3) := by
      rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
      congr 1; omega
    have h11 : ent v (i0 + 1) (j0 + 1) = fDiag v (k + 2) := by
      rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
      congr 1; omega
    have h10 : ent v (i0 + 1) j0 = fDiag v (k + 1) := by
      rw [diamond_diag hR hRC hC hv ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
      congr 1; omega
    rw [h00, h01, h02, h12, h11, h10, L4_ups6, beq_iff_eq] at hu
    exact hu

lemma fDiag_period3_diff {R C : ℕ} (hR : 6 ≤ R) (hRC : R ≤ C) (hC : 7 ≤ C)
    {v : Rect R C} (hv : Good_AD R C v) :
    ∃! p : Fin 3, ∀ k, 2 ≤ k → k + 5 ≤ R + C →
      ((fDiag v k ≠ fDiag v (k + 1)) ↔ k % 3 = p.val) := by
  let d : ℕ → ℕ := fun k => if fDiag v k ≠ fDiag v (k + 1) then 1 else 0
  have hd_step : ∀ k, 2 ≤ k → k + 7 ≤ R + C → d k + d (k + 1) + d (k + 2) = 1 :=
    fun k hk1 hk2 => fDiag_step3 hR hRC hC hv hk1 hk2
  have hd_per : ∀ k, 2 ≤ k → k + 8 ≤ R + C → d (k + 3) = d k := by
    intro k hk1 hk2
    have h1 := hd_step k hk1 (by omega)
    have h2 := hd_step (k + 1) (by omega) hk2
    have e1 : k + 1 + 1 = k + 2 := by omega
    have e2 : k + 1 + 2 = k + 3 := by omega
    rw [e1, e2] at h2
    omega
  have hd_mod : ∀ k, 2 ≤ k → k + 5 ≤ R + C → d k = d (2 + (k - 2) % 3) := by
    intro k hk1 hk2
    have hrec : ∀ t k, 2 ≤ k → k + 5 ≤ R + C → k - 2 = t → d k = d (2 + (k - 2) % 3) := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro k hk1 hk2 ht
        by_cases hlt : t < 3
        · have heq : 2 + (k - 2) % 3 = k := by omega
          rw [heq]
        · have hk_ge5 : 5 ≤ k := by omega
          have heq1 : d k = d (k - 3) := by
            have h := hd_per (k - 3) (by omega) (by omega)
            have e : k - 3 + 3 = k := by omega
            rwa [e] at h
          have heq2 := ih (t - 3) (by omega) (k - 3) (by omega) (by omega) (by omega)
          have emod : (k - 3 - 2) % 3 = (k - 2) % 3 := by omega
          rw [heq1, heq2, emod]
    exact hrec (k - 2) k hk1 hk2 rfl
  have h234 := hd_step 2 (by omega) (by omega)
  have e21 : 2 + 1 = 3 := rfl
  have e22 : 2 + 2 = 4 := rfl
  rw [e21, e22] at h234
  have h01 : ∀ x, d x = 0 ∨ d x = 1 := fun x => by dsimp [d]; split_ifs <;> omega
  have hp_ex : ∃ p : Fin 3, d 2 = (if (2 % 3) = p.val then 1 else 0) ∧
      d 3 = (if (3 % 3) = p.val then 1 else 0) ∧
      d 4 = (if (4 % 3) = p.val then 1 else 0) := by
    rcases h01 2 with h2 | h2 <;> rcases h01 3 with h3 | h3 <;> rcases h01 4 with h4 | h4 <;>
      simp only [h2, h3, h4] at h234
    · omega
    · refine ⟨⟨1, by omega⟩, by simp [h2], by simp [h3], by simp [h4]⟩
    · refine ⟨⟨0, by omega⟩, by simp [h2], by simp [h3], by simp [h4]⟩
    · omega
    · refine ⟨⟨2, by omega⟩, by simp [h2], by simp [h3], by simp [h4]⟩
    · omega
    · omega
    · omega
  rcases hp_ex with ⟨p, hp2, hp3, hp4⟩
  refine ⟨p, ?_, ?_⟩
  · intro k hk1 hk2
    have hdm := hd_mod k hk1 hk2
    have hcases : (k - 2) % 3 = 0 ∨ (k - 2) % 3 = 1 ∨ (k - 2) % 3 = 2 := by omega
    have hdk : d k = (if k % 3 = p.val then 1 else 0) := by
      rcases hcases with hc | hc | hc
      · have ek : k % 3 = 2 % 3 := by omega
        rw [hdm, hc, Nat.add_zero, hp2, ek]
      · have ek : k % 3 = 3 % 3 := by omega
        rw [hdm, hc, hp3, ek]
      · have ek : k % 3 = 4 % 3 := by omega
        rw [hdm, hc, hp4, ek]
    dsimp [d] at hdk
    by_cases hne : fDiag v k ≠ fDiag v (k + 1)
    · by_cases hmod : k % 3 = p.val
      · exact ⟨fun _ => hmod, fun _ => hne⟩
      · simp [hne, hmod] at hdk
    · by_cases hmod : k % 3 = p.val
      · simp [hne, hmod] at hdk
      · exact ⟨fun h => absurd h hne, fun h => absurd h hmod⟩
  · intro q hq
    ext
    have hp_all : ∀ k, 2 ≤ k → k + 5 ≤ R + C → ((fDiag v k ≠ fDiag v (k + 1)) ↔ k % 3 = p.val) := by
      intro k hk1 hk2
      have hdm := hd_mod k hk1 hk2
      have hcases : (k - 2) % 3 = 0 ∨ (k - 2) % 3 = 1 ∨ (k - 2) % 3 = 2 := by omega
      have hdk : d k = (if k % 3 = p.val then 1 else 0) := by
        rcases hcases with hc | hc | hc
        · have ek : k % 3 = 2 % 3 := by omega
          rw [hdm, hc, Nat.add_zero, hp2, ek]
        · have ek : k % 3 = 3 % 3 := by omega
          rw [hdm, hc, hp3, ek]
        · have ek : k % 3 = 4 % 3 := by omega
          rw [hdm, hc, hp4, ek]
      dsimp [d] at hdk
      by_cases hne : fDiag v k ≠ fDiag v (k + 1)
      · by_cases hmod : k % 3 = p.val
        · exact ⟨fun _ => hmod, fun _ => hne⟩
        · simp [hne, hmod] at hdk
      · by_cases hmod : k % 3 = p.val
        · simp [hne, hmod] at hdk
        · exact ⟨fun h => absurd h hne, fun h => absurd h hmod⟩
    let k0 := if p.val = 2 then 2 else if p.val = 0 then 3 else 4
    have hk0_mod : k0 % 3 = p.val := by dsimp [k0]; split_ifs <;> omega
    have hne : fDiag v k0 ≠ fDiag v (k0 + 1) :=
      (hp_all k0 (by dsimp [k0]; split_ifs <;> omega) (by dsimp [k0]; split_ifs <;> omega)).2 hk0_mod
    have hq_mod : k0 % 3 = q.val :=
      (hq k0 (by dsimp [k0]; split_ifs <;> omega) (by dsimp [k0]; split_ifs <;> omega)).1 hne
    omega


/-! ## Section 3: Corner Triangles (`TSet`), Belt Sets (`TRBSet`/`TRASet`), and Belt Sums -/

lemma ups_shift1_fn (c : ℕ → ℕ) (hc : ∀ k < 6, c k < 4) :
    ups (fun k => (c k + 1) % 4) = ups c := by
  rw [ups_eq_sum, ups_eq_sum]
  have e0 := lt1_shift1 (c 0) (c 1) (hc 0 (by omega)) (hc 1 (by omega))
  have e1 := lt1_shift1 (c 1) (c 2) (hc 1 (by omega)) (hc 2 (by omega))
  have e2 := lt1_shift1 (c 2) (c 3) (hc 2 (by omega)) (hc 3 (by omega))
  have e3 := lt1_shift1 (c 3) (c 4) (hc 3 (by omega)) (hc 4 (by omega))
  have e4 := lt1_shift1 (c 4) (c 5) (hc 4 (by omega)) (hc 5 (by omega))
  have e5 := lt1_shift1 (c 5) (c 0) (hc 5 (by omega)) (hc 0 (by omega))
  zify
  omega

def w:ℕ->ℕ
 | 0=>1
 | 1=>3
 | 2=>10
 | 3=>10
 | d+4=>10 * w (d+1)
lemma w_step (d:ℕ):w (d+3)=10 * w d:=by
 cases d <;> rfl
abbrev Tri (d:ℕ) := { p:Fin d × Fin d // p.1.val+p.2.val < d }
def extT (d:ℕ) (b:Fin 4) (t:Tri d->Fin 4) (i j:ℕ):ℕ :=
 if h:i+j < d then
   (t ⟨(⟨i,by omega⟩,⟨j,by omega⟩),h⟩).val
 else if i+j ≤ d+2 then b.val
 else (b.val+1) % 4
lemma extT_lt4 {d:ℕ} {b:Fin 4} (t:Tri d->Fin 4) (i j:ℕ):extT d b t i j < 4:=by
 unfold extT
 split_ifs
 · exact (t _).isLt
 · exact b.isLt
 · exact Nat.mod_lt _ (by omega)
lemma extT_in {d:ℕ} {b:Fin 4} (t:Tri d->Fin 4) {i j:ℕ} (h:i+j < d) :
   extT d b t i j=(t ⟨(⟨i,by omega⟩,⟨j,by omega⟩),h⟩).val:=by
 simp [extT,h]
lemma extT_mid {d:ℕ} {b:Fin 4} (t:Tri d->Fin 4) (i j:ℕ) (h1:d ≤ i+j) (h2:i+j ≤ d+2) :
   extT d b t i j=b.val:=by
 have hnot : ¬ (i+j < d):=by omega
 simp [extT,hnot,h2]
lemma extT_far {d:ℕ} {b:Fin 4} (t:Tri d->Fin 4) (i j:ℕ) (h1:d+3 ≤ i+j) :
   extT d b t i j=(b.val+1) % 4:=by
 have hnot1 : ¬ (i+j < d):=by omega
 have hnot2 : ¬ (i+j ≤ d+2):=by omega
 simp [extT,hnot1,hnot2]
lemma extT_mid0 {d:ℕ} (t:Tri d->Fin 4) {i j:ℕ} (h1:d ≤ i+j) (h2:i+j ≤ d+2) :
   extT d 0 t i j=0:=by
 rw [extT_mid t i j h1 h2];rfl
lemma extT_far0 {d:ℕ} (t:Tri d->Fin 4) {i j:ℕ} (h1:d+3 ≤ i+j) :
   extT d 0 t i j=1:=by
 rw [extT_far t i j h1];rfl
abbrev tc {d:ℕ} (i j:ℕ) (h:i+j < d:=by decide):Tri d:=⟨(⟨i,by omega⟩,⟨j,by omega⟩),h⟩
lemma tm0 {d:ℕ} (t:Tri d->Fin 4) {i j:ℕ} (h1:d ≤ i+j:=by omega) (h2:i+j ≤ d+2:=by omega) :
   extT d 0 t i j=0:=extT_mid0 t h1 h2
def IsT (d:ℕ) (b:Fin 4) (t:Tri d->Fin 4):Prop :=
 ∀ i j,i+j < d ->
   ups (cyc23 (extT d b t) i j)=1/\ups (cyc32 (extT d b t) i j)=1
lemma isT_iff_fin {d:ℕ} {b:Fin 4} {t:Tri d->Fin 4} :
   IsT d b t <-> ∀ i:Fin d,∀ j:Fin d,i.val+j.val < d ->
     ups (cyc23 (extT d b t) i.val j.val)=1/\ups (cyc32 (extT d b t) i.val j.val)=1:=by
 constructor
 · intro h i j hij;exact h i.val j.val hij
 · intro h i j hij;exact h ⟨i,by omega⟩ ⟨j,by omega⟩ hij
instance (d:ℕ) (b:Fin 4):DecidablePred (IsT d b) :=
 fun _=>decidable_of_iff _ isT_iff_fin.symm
abbrev TSet (d:ℕ) (b:Fin 4) := { t:Tri d->Fin 4 // IsT d b t }
lemma isT_ups23 {d:ℕ} {b:Fin 4} {t:Tri d->Fin 4} (ht:IsT d b t)
   (i j:ℕ) (hij:i+j < d) :
   ups6 (extT d b t i j) (extT d b t i (j+1)) (extT d b t i (j+2))
        (extT d b t (i+1) (j+2)) (extT d b t (i+1) (j+1)) (extT d b t (i+1) j)=true:=by
 have h:=(ups_eq_one_iff_ups6 (cyc23 (extT d b t) i j)).1 (ht i j hij).1
 simpa [cyc23] using h
lemma isT_ups32 {d:ℕ} {b:Fin 4} {t:Tri d->Fin 4} (ht:IsT d b t)
   (i j:ℕ) (hij:i+j < d) :
   ups6 (extT d b t i j) (extT d b t i (j+1)) (extT d b t (i+1) (j+1))
        (extT d b t (i+2) (j+1)) (extT d b t (i+2) j) (extT d b t (i+1) j)=true:=by
 have h:=(ups_eq_one_iff_ups6 (cyc32 (extT d b t) i j)).1 (ht i j hij).2
 simpa [cyc32] using h
def shiftT1 {d:ℕ} (t:Tri d->Fin 4):Tri d->Fin 4:=fun x=>t x+1
lemma extT_shift1 {d:ℕ} {b:Fin 4} (t:Tri d->Fin 4) {i j:ℕ} (hij:i+j ≤ d+2) :
   extT d (b+1) (shiftT1 t) i j=(extT d b t i j+1) % 4:=by
 by_cases hlt:i+j < d
 · simp [extT_in _ hlt,shiftT1,Fin.val_add]
 · rw [extT_mid _ _ _ (by omega) hij,extT_mid _ _ _ (by omega) hij,Fin.val_add]
   simp
lemma isT_shift1_iff {d:ℕ} {b:Fin 4} (t:Tri d->Fin 4) :
   IsT d (b+1) (shiftT1 t)<->IsT d b t:=by
 have heq : ∀ i j,i+j < d ->
     ups (cyc23 (extT d (b+1) (shiftT1 t)) i j)=ups (cyc23 (extT d b t) i j) /\
     ups (cyc32 (extT d (b+1) (shiftT1 t)) i j)=ups (cyc32 (extT d b t) i j):=by
   intro i j hij
   constructor
   · have hcyc:cyc23 (extT d (b+1) (shiftT1 t)) i j=fun k=>(cyc23 (extT d b t) i j k+1) % 4:=by
       ext k
       rcases k with _|_|_|_|_|k <;> simp only [cyc23] <;>
         exact extT_shift1 t (by omega)
     rw [hcyc]
     exact ups_shift1_fn _ (fun k _=>by
       rcases k with _|_|_|_|_|k <;> simp only [cyc23] <;> exact extT_lt4 t _ _)
   · have hcyc:cyc32 (extT d (b+1) (shiftT1 t)) i j=fun k=>(cyc32 (extT d b t) i j k+1) % 4:=by
       ext k
       rcases k with _|_|_|_|_|k <;> simp only [cyc32] <;>
         exact extT_shift1 t (by omega)
     rw [hcyc]
     exact ups_shift1_fn _ (fun k _=>by
       rcases k with _|_|_|_|_|k <;> simp only [cyc32] <;> exact extT_lt4 t _ _)
 constructor
 · intro h i j hij
   have e:=heq i j hij
   exact ⟨e.1.symm.trans (h i j hij).1,e.2.symm.trans (h i j hij).2⟩
 · intro h i j hij
   have e:=heq i j hij
   exact ⟨e.1.trans (h i j hij).1,e.2.trans (h i j hij).2⟩
def shiftT1_equiv (d:ℕ) (b:Fin 4):TSet d b ≃ TSet d (b+1) where
 toFun t:=⟨shiftT1 t.1,(isT_shift1_iff t.1).mpr t.2⟩
 invFun t:=⟨shiftT1 (shiftT1 (shiftT1 t.1)),by
   have h1:=(isT_shift1_iff (b:=b+1) t.1).mpr t.2
   have h2:=(isT_shift1_iff (b:=b+2) (shiftT1 t.1)).mpr
     (by rwa [show b+1+1=b+2 by fin_cases b <;> rfl] at h1)
   have h3:=(isT_shift1_iff (b:=b+3) (shiftT1 (shiftT1 t.1))).mpr
     (by rwa [show b+2+1=b+3 by fin_cases b <;> rfl] at h2)
   rwa [show b+3+1=b by fin_cases b <;> rfl] at h3⟩
 left_inv t:=by
   ext x
   simp only [shiftT1]
   have hz : ∀ y:Fin 4,y+1+1+1+1=y:=fun y=>by fin_cases y <;> rfl
   exact congrArg Fin.val (hz (t.1 x))
 right_inv t:=by
   ext x
   simp only [shiftT1]
   have hz : ∀ y:Fin 4,y+1+1+1+1=y:=fun y=>by fin_cases y <;> rfl
   exact congrArg Fin.val (hz (t.1 x))
lemma TSet_card_eq_zero (d:ℕ) (b:Fin 4) :
   Fintype.card (TSet d b)=Fintype.card (TSet d 0):=by
 fin_cases b
 · rfl
 · exact (Fintype.card_congr (shiftT1_equiv d 0)).symm
 · exact ((Fintype.card_congr (shiftT1_equiv d 0)).trans (Fintype.card_congr (shiftT1_equiv d 1))).symm
 · exact ((Fintype.card_congr (shiftT1_equiv d 0)).trans
     ((Fintype.card_congr (shiftT1_equiv d 1)).trans (Fintype.card_congr (shiftT1_equiv d 2)))).symm
def sum4 (f:ℕ->ℕ):ℕ:=f 0+f 1+f 2+f 3
def sum3ne (x:ℕ) (f:ℕ->ℕ):ℕ :=
 (if x == 0 then 0 else f 0)+(if x == 1 then 0 else f 1) +
 (if x == 2 then 0 else f 2)+(if x == 3 then 0 else f 3)
lemma sum4_eq_sum (f:ℕ->ℕ):sum4 f = ∑ x:Fin 4,f x.val:=by
 rw [Fin.sum_univ_four]
 rfl
lemma if_not_sum4 (c:Bool) (f:ℕ->ℕ) :
   (if !c then 0 else sum4 f)=sum4 (fun x=>if !c then 0 else f x):=by
 cases c <;> simp [sum4]
lemma if_not_if (c1 c2:Bool) (a:ℕ) :
   (if !c1 then 0 else if !c2 then 0 else a)=if !(c1 && c2) then 0 else a:=by
 cases c1 <;> cases c2 <;> simp
lemma if_not_one (c1 c2:Bool) :
   (if !c1 then 0 else if c2 then 1 else 0)=if (c1 && c2) then 1 else 0:=by
 cases c1 <;> cases c2 <;> simp
lemma TSet_card_0:Fintype.card (TSet 0 0)=1:=by
 have huniq:Unique (TSet 0 0) :=
   { default:=⟨fun x=>absurd x.2 (by omega),fun i j hij=>by omega⟩
     uniq:=fun t=>by ext x;exact absurd x.2 (by omega) }
 exact Fintype.card_unique
lemma TSet_card_1:Fintype.card (TSet 1 0)=3:=by
 let e:TSet 1 0 ≃ { x:Fin 4 // x ≠ 0 } :=
   { toFun:=fun t=>⟨t.1 (tc 0 0),by
       have hu:ups6 (t.1 (tc 0 0)).val 0 0 0 0 0=true:=by
         have ht:=isT_ups23 t.2 0 0 (by omega)
         rw [extT_in t.1 (by omega),
             tm0 t.1 (i:=0) (j:=1),
             tm0 t.1 (i:=0) (j:=2),
             tm0 t.1 (i:=1) (j:=2),
             tm0 t.1 (i:=1) (j:=1),
             tm0 t.1 (i:=1) (j:=0)] at ht
         exact ht
       intro h0
       rw [h0] at hu
       revert hu;decide⟩
     invFun:=fun x=>⟨fun _=>x.1,by
       intro i j hij
       have hi:i=0:=by omega
       have hj:j=0:=by omega
       subst hi;subst hj
       rcases x with ⟨xv,hx⟩
       have hups:ups6 xv.val 0 0 0 0 0=true:=by
         fin_cases xv <;> simp_all [ups6,lt1]
       constructor <;> rw [ups_eq_one_iff_ups6]
       · simpa (disch:=omega) only [cyc23,extT_in,extT_mid0] using hups
       · simpa (disch:=omega) only [cyc32,extT_in,extT_mid0] using hups⟩
     left_inv:=fun t=>by
       ext p
       have hp1:p.1.1=⟨0,by decide⟩:=Fin.ext (by have:=p.2;omega)
       have hp2:p.1.2=⟨0,by decide⟩:=Fin.ext (by have:=p.2;omega)
       have hp:p=(tc 0 0):=Subtype.ext (Prod.ext hp1 hp2)
       rw [hp]
     right_inv:=fun x=>rfl }
 rw [Fintype.card_congr e]
 decide
def T2_fast:ℕ :=
 let p0_2:=0
 let p0_3:=0
 let p1_1:=0
 let p1_2:=0
 let p1_3:=0
 let p2_0:=0
 let p2_1:=0
 let p2_2:=0
 let p3_0:=0
 let p3_1:=0
 sum4 fun p1_0 =>
 if !(ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_0 p1_1 p2_1 p3_1 p3_0 p2_0) then 0 else
 sum4 fun p0_0 =>
 sum4 fun p0_1 =>
 if ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_0 p0_1 p1_1 p2_1 p2_0 p1_0 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1 then 1 else 0
def T2_pred (p1_0 p0_0 p0_1:ℕ):Bool :=
 ups6 p1_0 0 0 0 0 0 &&
 ups6 p1_0 0 0 0 0 0 &&
 ups6 p0_0 p0_1 0 0 0 p1_0 &&
 ups6 p0_1 0 0 0 0 0 &&
 ups6 p0_0 p0_1 0 0 0 p1_0 &&
 ups6 p0_1 0 0 0 0 0
lemma T2_fast_eq:T2_fast=10:=by decide
lemma T2_fast_eq_sum :
   T2_fast = ∑ p1_0:Fin 4,∑ p0_0:Fin 4,∑ p0_1:Fin 4,
     if T2_pred p1_0.val p0_0.val p0_1.val then 1 else 0:=by
 unfold T2_fast T2_pred
 simp only [if_not_sum4,if_not_one,Bool.and_assoc]
 simp only [sum4_eq_sum]
lemma TSet_card_2:Fintype.card (TSet 2 0)=10:=by
 let e:TSet 2 0 ≃ { p:Fin 4 × Fin 4 × Fin 4 // T2_pred p.1.val p.2.1.val p.2.2.val=true } :=
   { toFun:=fun t=>⟨(t.1 (tc 1 0),
                          t.1 (tc 0 0),
                          t.1 (tc 0 1)),by
       have h00:ups6 (t.1 (tc 0 0)).val
                       (t.1 (tc 0 1)).val 0 0 0
                       (t.1 (tc 1 0)).val=true:=by
         have ht:=isT_ups23 t.2 0 0 (by omega)
         rw [extT_in t.1 (by omega),extT_in t.1 (by omega),
             tm0 t.1 (i:=0) (j:=2),
             tm0 t.1 (i:=1) (j:=2),
             tm0 t.1 (i:=1) (j:=1),
             extT_in t.1 (by omega)] at ht
         exact ht
       have h01:ups6 (t.1 (tc 0 1)).val 0 0 0 0 0=true:=by
         have ht:=isT_ups23 t.2 0 1 (by omega)
         rw [extT_in t.1 (by omega),
             tm0 t.1 (i:=0) (j:=2),
             tm0 t.1 (i:=0) (j:=3),
             tm0 t.1 (i:=1) (j:=3),
             tm0 t.1 (i:=1) (j:=2),
             tm0 t.1 (i:=1) (j:=1)] at ht
         exact ht
       have h10:ups6 (t.1 (tc 1 0)).val 0 0 0 0 0=true:=by
         have ht:=isT_ups23 t.2 1 0 (by omega)
         rw [extT_in t.1 (by omega),
             tm0 t.1 (i:=1) (j:=1),
             tm0 t.1 (i:=1) (j:=2),
             tm0 t.1 (i:=2) (j:=2),
             tm0 t.1 (i:=2) (j:=1),
             tm0 t.1 (i:=2) (j:=0)] at ht
         exact ht
       simp only [T2_pred,h00,h01,h10,Bool.and_self]⟩
     invFun:=fun p=>⟨fun x =>
       if x.1.1.val=1 then p.1.1 else if x.1.2.val=0 then p.1.2.1 else p.1.2.2,by
       intro i j hij
       have hp:=p.2
       simp only [T2_pred,Bool.and_eq_true] at hp
       rcases hp with ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
       have hcases:(i=0/\j=0)\/(i=0/\j=1)\/(i=1/\j=0):=by omega
       rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h3
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h5
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h4
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h6
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h1
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h2⟩
     left_inv:=fun t=>by
       ext x
       have hx:=x.2
       have hcases:(x.1.1.val=1/\x.1.2.val=0) \/
                     (x.1.1.val=0/\x.1.2.val=0) \/
                     (x.1.1.val=0/\x.1.2.val=1):=by omega
       rcases hcases with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
       · have hx':x=(tc 1 0) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
       · have hx':x=(tc 0 0) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
       · have hx':x=(tc 0 1) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
     right_inv:=fun p=>by ext <;> simp }
 rw [Fintype.card_congr e,Fintype.card_subtype,Finset.card_filter]
 have hsum:(∑ x:Fin 4 × Fin 4 × Fin 4,if T2_pred x.1.val x.2.1.val x.2.2.val=true then 1 else 0) =
     ∑ p1_0:Fin 4,∑ p0_0:Fin 4,∑ p0_1:Fin 4,
       if T2_pred p1_0.val p0_0.val p0_1.val then 1 else 0:=by
   simp only [Fintype.sum_prod_type]
 rw [hsum,← T2_fast_eq_sum,T2_fast_eq]
def T3_fast:ℕ :=
 let p0_3:=0
 let p0_4:=0
 let p1_2:=0
 let p1_3:=0
 let p1_4:=0
 let p2_1:=0
 let p2_2:=0
 let p2_3:=0
 let p3_0:=0
 let p3_1:=0
 let p3_2:=0
 let p4_0:=0
 let p4_1:=0
 sum4 fun p2_0 =>
 if !(ups6 p2_0 p2_1 p2_2 p3_2 p3_1 p3_0 && ups6 p2_0 p2_1 p3_1 p4_1 p4_0 p3_0) then 0 else
 sum4 fun p1_0 =>
 sum4 fun p1_1 =>
 if !(ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_1 p1_2 p1_3 p2_3 p2_2 p2_1 && ups6 p1_0 p1_1 p2_1 p3_1 p3_0 p2_0 && ups6 p1_1 p1_2 p2_2 p3_2 p3_1 p2_1) then 0 else
 sum4 fun p0_0 =>
 sum4 fun p0_1 =>
 if !(ups6 p0_0 p0_1 p1_1 p2_1 p2_0 p1_0) then 0 else
 sum4 fun p0_2 =>
 if ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1 && ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2 then 1 else 0
def T3_pred (p2_0 p1_0 p1_1 p0_0 p0_1 p0_2:ℕ):Bool :=
 ups6 p2_0 0 0 0 0 0 &&
 ups6 p2_0 0 0 0 0 0 &&
 ups6 p1_0 p1_1 0 0 0 p2_0 &&
 ups6 p1_1 0 0 0 0 0 &&
 ups6 p1_0 p1_1 0 0 0 p2_0 &&
 ups6 p1_1 0 0 0 0 0 &&
 ups6 p0_0 p0_1 p1_1 0 p2_0 p1_0 &&
 ups6 p0_0 p0_1 p0_2 0 p1_1 p1_0 &&
 ups6 p0_1 p0_2 0 0 0 p1_1 &&
 ups6 p0_2 0 0 0 0 0 &&
 ups6 p0_1 p0_2 0 0 0 p1_1 &&
 ups6 p0_2 0 0 0 0 0
lemma T3_fast_eq:T3_fast=10:=by decide
lemma T3_fast_eq_sum :
   T3_fast = ∑ p2_0:Fin 4,∑ p1_0:Fin 4,∑ p1_1:Fin 4,
     ∑ p0_0:Fin 4,∑ p0_1:Fin 4,∑ p0_2:Fin 4,
     if T3_pred p2_0.val p1_0.val p1_1.val p0_0.val p0_1.val p0_2.val then 1 else 0:=by
 unfold T3_fast T3_pred
 simp only [if_not_sum4,if_not_one,Bool.and_assoc]
 simp only [sum4_eq_sum]
lemma TSet_card_3:Fintype.card (TSet 3 0)=10:=by
 let e:TSet 3 0 ≃ { p:Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 //
     T3_pred p.1.val p.2.1.val p.2.2.1.val p.2.2.2.1.val p.2.2.2.2.1.val p.2.2.2.2.2.val=true } :=
   { toFun:=fun t=>⟨(t.1 (tc 2 0),
                          t.1 (tc 1 0),
                          t.1 (tc 1 1),
                          t.1 (tc 0 0),
                          t.1 (tc 0 1),
                          t.1 (tc 0 2)),by
       have h20:ups6 (t.1 (tc 2 0)).val 0 0 0 0 0=true:=by
         have ht:=isT_ups23 t.2 2 0 (by omega)
         rw [extT_in t.1 (by omega),
             tm0 t.1 (i:=2) (j:=1),
             tm0 t.1 (i:=2) (j:=2),
             tm0 t.1 (i:=3) (j:=2),
             tm0 t.1 (i:=3) (j:=1),
             tm0 t.1 (i:=3) (j:=0)] at ht
         exact ht
       have h10:ups6 (t.1 (tc 1 0)).val
                       (t.1 (tc 1 1)).val 0 0 0
                       (t.1 (tc 2 0)).val=true:=by
         have ht:=isT_ups23 t.2 1 0 (by omega)
         rw [extT_in t.1 (by omega),extT_in t.1 (by omega),
             tm0 t.1 (i:=1) (j:=2),
             tm0 t.1 (i:=2) (j:=2),
             tm0 t.1 (i:=2) (j:=1),
             extT_in t.1 (by omega)] at ht
         exact ht
       have h11:ups6 (t.1 (tc 1 1)).val 0 0 0 0 0=true:=by
         have ht:=isT_ups23 t.2 1 1 (by omega)
         rw [extT_in t.1 (by omega),
             tm0 t.1 (i:=1) (j:=2),
             tm0 t.1 (i:=1) (j:=3),
             tm0 t.1 (i:=2) (j:=3),
             tm0 t.1 (i:=2) (j:=2),
             tm0 t.1 (i:=2) (j:=1)] at ht
         exact ht
       have h00:ups6 (t.1 (tc 0 0)).val
                       (t.1 (tc 0 1)).val
                       (t.1 (tc 0 2)).val 0
                       (t.1 (tc 1 1)).val
                       (t.1 (tc 1 0)).val=true:=by
         have ht:=isT_ups23 t.2 0 0 (by omega)
         rw [extT_in t.1 (by omega),extT_in t.1 (by omega),extT_in t.1 (by omega),
             tm0 t.1 (i:=1) (j:=2),
             extT_in t.1 (by omega),extT_in t.1 (by omega)] at ht
         exact ht
       have g00:ups6 (t.1 (tc 0 0)).val
                       (t.1 (tc 0 1)).val
                       (t.1 (tc 1 1)).val 0
                       (t.1 (tc 2 0)).val
                       (t.1 (tc 1 0)).val=true:=by
         have ht:=isT_ups32 t.2 0 0 (by omega)
         rw [extT_in t.1 (by omega),extT_in t.1 (by omega),extT_in t.1 (by omega),
             tm0 t.1 (i:=2) (j:=1),
             extT_in t.1 (by omega),extT_in t.1 (by omega)] at ht
         exact ht
       have h01:ups6 (t.1 (tc 0 1)).val
                       (t.1 (tc 0 2)).val 0 0 0
                       (t.1 (tc 1 1)).val=true:=by
         have ht:=isT_ups23 t.2 0 1 (by omega)
         rw [extT_in t.1 (by omega),extT_in t.1 (by omega),
             tm0 t.1 (i:=0) (j:=3),
             tm0 t.1 (i:=1) (j:=3),
             tm0 t.1 (i:=1) (j:=2),
             extT_in t.1 (by omega)] at ht
         exact ht
       have h02:ups6 (t.1 (tc 0 2)).val 0 0 0 0 0=true:=by
         have ht:=isT_ups23 t.2 0 2 (by omega)
         rw [extT_in t.1 (by omega),
             tm0 t.1 (i:=0) (j:=3),
             tm0 t.1 (i:=0) (j:=4),
             tm0 t.1 (i:=1) (j:=4),
             tm0 t.1 (i:=1) (j:=3),
             tm0 t.1 (i:=1) (j:=2)] at ht
         exact ht
       simp only [T3_pred,h20,h10,h11,h00,g00,h01,h02,Bool.and_self]⟩
     invFun:=fun p=>⟨fun x =>
       if x.1.1.val=2 then p.1.1
       else if x.1.1.val=1 then (if x.1.2.val=0 then p.1.2.1 else p.1.2.2.1)
       else if x.1.2.val=0 then p.1.2.2.2.1
       else if x.1.2.val=1 then p.1.2.2.2.2.1
       else p.1.2.2.2.2.2,by
       intro i j hij
       have hp:=p.2
       simp only [T3_pred,Bool.and_eq_true] at hp
       rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩
       have hcases:(i=0/\j=0)\/(i=0/\j=1)\/(i=0/\j=2) \/
                     (i=1/\j=0)\/(i=1/\j=1)\/(i=2/\j=0):=by omega
       rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h8
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h7
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h9
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h11
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h10
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h12
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h3
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h5
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h4
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h6
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h1
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h2⟩
     left_inv:=fun t=>by
       ext x
       have hx:=x.2
       have hcases:(x.1.1.val=2/\x.1.2.val=0) \/
                     (x.1.1.val=1/\x.1.2.val=0)\/(x.1.1.val=1/\x.1.2.val=1) \/
                     (x.1.1.val=0/\x.1.2.val=0)\/(x.1.1.val=0/\x.1.2.val=1) \/
                     (x.1.1.val=0/\x.1.2.val=2):=by omega
       rcases hcases with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
       · have hx':x=(tc 2 0) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
       · have hx':x=(tc 1 0) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
       · have hx':x=(tc 1 1) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
       · have hx':x=(tc 0 0) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
       · have hx':x=(tc 0 1) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
       · have hx':x=(tc 0 2) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
     right_inv:=fun p=>by ext <;> simp }
 rw [Fintype.card_congr e,Fintype.card_subtype,Finset.card_filter]
 have hsum:(∑ x:Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4,
     if T3_pred x.1.val x.2.1.val x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.1.val x.2.2.2.2.2.val=true then 1 else 0) =
     ∑ p2_0:Fin 4,∑ p1_0:Fin 4,∑ p1_1:Fin 4,
     ∑ p0_0:Fin 4,∑ p0_1:Fin 4,∑ p0_2:Fin 4,
       if T3_pred p2_0.val p1_0.val p1_1.val p0_0.val p0_1.val p0_2.val then 1 else 0:=by
   simp only [Fintype.sum_prod_type]
 rw [hsum,← T3_fast_eq_sum,T3_fast_eq]
def T4_band_kernel:Bool :=
 let p0_4:=0
 let p0_5:=0
 let p1_3:=0
 let p1_4:=0
 let p1_5:=0
 let p2_2:=0
 let p2_3:=0
 let p2_4:=0
 let p3_1:=0
 let p3_2:=0
 let p3_3:=0
 let p4_0:=0
 let p4_1:=0
 let p4_2:=0
 let p5_0:=0
 let p5_1:=0
 all4 fun p3_0 =>
 if !(ups6 p3_0 p3_1 p3_2 p4_2 p4_1 p4_0 && ups6 p3_0 p3_1 p4_1 p5_1 p5_0 p4_0) then true else
 all4 fun p2_0 =>
 all4 fun p2_1 =>
 if !(ups6 p2_0 p2_1 p2_2 p3_2 p3_1 p3_0 && ups6 p2_1 p2_2 p2_3 p3_3 p3_2 p3_1 && ups6 p2_0 p2_1 p3_1 p4_1 p4_0 p3_0 && ups6 p2_1 p2_2 p3_2 p4_2 p4_1 p3_1) then true else
 all4 fun p1_0 =>
 all4 fun p1_1 =>
 if !(ups6 p1_0 p1_1 p2_1 p3_1 p3_0 p2_0) then true else
 all4 fun p1_2 =>
 if !(ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_1 p1_2 p1_3 p2_3 p2_2 p2_1 && ups6 p1_2 p1_3 p1_4 p2_4 p2_3 p2_2 && ups6 p1_1 p1_2 p2_2 p3_2 p3_1 p2_1 && ups6 p1_2 p1_3 p2_3 p3_3 p3_2 p2_2) then true else
 all4 fun p0_0 =>
 all4 fun p0_1 =>
 if !(ups6 p0_0 p0_1 p1_1 p2_1 p2_0 p1_0) then true else
 all4 fun p0_2 =>
 if !(ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1) then true else
 all4 fun p0_3 =>
 if !(ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2 && ups6 p0_3 p0_4 p0_5 p1_5 p1_4 p1_3 && ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2 && ups6 p0_3 p0_4 p1_4 p2_4 p2_3 p1_3) then true else (p1_1 != 0) && p0_1 == p1_1 && p0_2 == p1_1 && p1_0 == p1_1 && p1_2 == p1_1 && p2_0 == p1_1 && p2_1 == p1_1
lemma T4_band_kernel_true:T4_band_kernel=true:=by decide
lemma T4_band (t:TSet 4 0) :
   let c:=extT 4 0 t.1 1 1
   c ≠ 0 /\ ∀ i j,1 ≤ i+j->i+j ≤ 3 -> ¬ (i=0/\j=3) -> ¬ (i=3/\j=0) ->
     extT 4 0 t.1 i j=c:=by
 have h:=T4_band_kernel_true
 unfold T4_band_kernel at h
 dsimp only at h
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 3 0)
 have u_0_0:ups6 (extT 4 0 t.1 3 0) 0 0 0 0 0=true:=by
   have ht:=isT_ups23 t.2 3 0 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=3) (j:=1) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=3) (j:=2) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=4) (j:=2) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=4) (j:=1) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=4) (j:=0) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [u_0_0,Bool.and_self])
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 2 0)
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 2 1)
 have u_2_0:ups6 (extT 4 0 t.1 2 0) (extT 4 0 t.1 2 1) 0 0 0 (extT 4 0 t.1 3 0)=true:=by
   have ht:=isT_ups23 t.2 2 0 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=2) (j:=2) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=3) (j:=2) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=3) (j:=1) (by omega) (by omega)] at ht
   exact ht
 have u_2_1:ups6 (extT 4 0 t.1 2 1) 0 0 0 0 0=true:=by
   have ht:=isT_ups23 t.2 2 1 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=2) (j:=2) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=2) (j:=3) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=3) (j:=3) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=3) (j:=2) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=3) (j:=1) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [u_2_0,u_2_1,Bool.and_self])
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 1 0)
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 1 1)
 have u_4_0:ups6 (extT 4 0 t.1 1 0) (extT 4 0 t.1 1 1) (extT 4 0 t.1 2 1) 0 (extT 4 0 t.1 3 0) (extT 4 0 t.1 2 0)=true:=by
   have ht:=isT_ups32 t.2 1 0 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=3) (j:=1) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [u_4_0])
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 1 2)
 have u_5_0:ups6 (extT 4 0 t.1 1 0) (extT 4 0 t.1 1 1) (extT 4 0 t.1 1 2) 0 (extT 4 0 t.1 2 1) (extT 4 0 t.1 2 0)=true:=by
   have ht:=isT_ups23 t.2 1 0 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=2) (j:=2) (by omega) (by omega)] at ht
   exact ht
 have u_5_1:ups6 (extT 4 0 t.1 1 1) (extT 4 0 t.1 1 2) 0 0 0 (extT 4 0 t.1 2 1)=true:=by
   have ht:=isT_ups23 t.2 1 1 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=1) (j:=3) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=2) (j:=3) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=2) (j:=2) (by omega) (by omega)] at ht
   exact ht
 have u_5_2:ups6 (extT 4 0 t.1 1 2) 0 0 0 0 0=true:=by
   have ht:=isT_ups23 t.2 1 2 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=1) (j:=3) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=1) (j:=4) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=2) (j:=4) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=2) (j:=3) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=2) (j:=2) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [u_5_0,u_5_1,u_5_2,Bool.and_self])
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 0 0)
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 0 1)
 have u_7_0:ups6 (extT 4 0 t.1 0 0) (extT 4 0 t.1 0 1) (extT 4 0 t.1 1 1) (extT 4 0 t.1 2 1) (extT 4 0 t.1 2 0) (extT 4 0 t.1 1 0)=true:=by
   have ht:=isT_ups32 t.2 0 0 (by omega)
   exact ht
 have h:=s1 h (by simp only [u_7_0])
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 0 2)
 have u_8_0:ups6 (extT 4 0 t.1 0 0) (extT 4 0 t.1 0 1) (extT 4 0 t.1 0 2) (extT 4 0 t.1 1 2) (extT 4 0 t.1 1 1) (extT 4 0 t.1 1 0)=true:=by
   have ht:=isT_ups23 t.2 0 0 (by omega)
   exact ht
 have u_8_1:ups6 (extT 4 0 t.1 0 1) (extT 4 0 t.1 0 2) (extT 4 0 t.1 1 2) 0 (extT 4 0 t.1 2 1) (extT 4 0 t.1 1 1)=true:=by
   have ht:=isT_ups32 t.2 0 1 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=2) (j:=2) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [u_8_0,u_8_1,Bool.and_self])
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 0 3)
 have u_9_0:ups6 (extT 4 0 t.1 0 1) (extT 4 0 t.1 0 2) (extT 4 0 t.1 0 3) 0 (extT 4 0 t.1 1 2) (extT 4 0 t.1 1 1)=true:=by
   have ht:=isT_ups23 t.2 0 1 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=1) (j:=3) (by omega) (by omega)] at ht
   exact ht
 have u_9_1:ups6 (extT 4 0 t.1 0 2) (extT 4 0 t.1 0 3) 0 0 0 (extT 4 0 t.1 1 2)=true:=by
   have ht:=isT_ups23 t.2 0 2 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=0) (j:=4) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=1) (j:=4) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=1) (j:=3) (by omega) (by omega)] at ht
   exact ht
 have u_9_2:ups6 (extT 4 0 t.1 0 3) 0 0 0 0 0=true:=by
   have ht:=isT_ups23 t.2 0 3 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=0) (j:=4) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=0) (j:=5) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=1) (j:=5) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=1) (j:=4) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=1) (j:=3) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [u_9_0,u_9_1,u_9_2,Bool.and_self])
 simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,beq_iff_eq] at h
 rcases h with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
 refine ⟨h1,fun i j hij1 hij2 hn1 hn2 => ?_⟩
 have hcases:(i=0/\j=1)\/(i=0/\j=2)\/(i=1/\j=0)\/(i=1/\j=1) \/
               (i=1/\j=2)\/(i=2/\j=0)\/(i=2/\j=1):=by omega
 rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 · exact h2
 · exact h3
 · exact h4
 · rfl
 · exact h5
 · exact h6
 · exact h7
def Tband6_kernel:Bool :=
 all3ne 0 fun bnext =>
 let p0_5:=0
 let p1_4:=0
 let p1_5:=0
 let p2_3:=0
 let p2_4:=0
 let p2_5:=0
 let p3_2:=0
 let p3_3:=0
 let p3_4:=0
 let p3_5:=bnext
 let p4_1:=0
 let p4_2:=0
 let p4_3:=0
 let p4_4:=bnext
 let p4_5:=bnext
 let p5_0:=0
 let p5_1:=0
 let p5_2:=0
 let p5_3:=bnext
 let p5_4:=bnext
 let p5_5:=bnext
 if !(ups6 p2_3 p2_4 p2_5 p3_5 p3_4 p3_3 && ups6 p3_2 p3_3 p3_4 p4_4 p4_3 p4_2 && ups6 p3_3 p3_4 p3_5 p4_5 p4_4 p4_3 && ups6 p4_1 p4_2 p4_3 p5_3 p5_2 p5_1 && ups6 p4_2 p4_3 p4_4 p5_4 p5_3 p5_2 && ups6 p4_3 p4_4 p4_5 p5_5 p5_4 p5_3 && ups6 p1_4 p1_5 p2_5 p3_5 p3_4 p2_4 && ups6 p2_3 p2_4 p3_4 p4_4 p4_3 p3_3 && ups6 p2_4 p2_5 p3_5 p4_5 p4_4 p3_4 && ups6 p3_2 p3_3 p4_3 p5_3 p5_2 p4_2 && ups6 p3_3 p3_4 p4_4 p5_4 p5_3 p4_3 && ups6 p3_4 p3_5 p4_5 p5_5 p5_4 p4_4) then true else
 all4 fun p4_0 =>
 if !(ups6 p4_0 p4_1 p4_2 p5_2 p5_1 p5_0) then true else
 all4 fun p3_0 =>
 all4 fun p3_1 =>
 if !(ups6 p3_0 p3_1 p3_2 p4_2 p4_1 p4_0 && ups6 p3_1 p3_2 p3_3 p4_3 p4_2 p4_1 && ups6 p3_0 p3_1 p4_1 p5_1 p5_0 p4_0 && ups6 p3_1 p3_2 p4_2 p5_2 p5_1 p4_1) then true else
 all4 fun p2_0 =>
 all4 fun p2_1 =>
 if !(ups6 p2_0 p2_1 p3_1 p4_1 p4_0 p3_0) then true else
 all4 fun p2_2 =>
 if !(ups6 p2_0 p2_1 p2_2 p3_2 p3_1 p3_0 && ups6 p2_1 p2_2 p2_3 p3_3 p3_2 p3_1 && ups6 p2_2 p2_3 p2_4 p3_4 p3_3 p3_2 && ups6 p2_1 p2_2 p3_2 p4_2 p4_1 p3_1 && ups6 p2_2 p2_3 p3_3 p4_3 p4_2 p3_2) then true else
 all4 fun p1_0 =>
 all4 fun p1_1 =>
 if !(ups6 p1_0 p1_1 p2_1 p3_1 p3_0 p2_0) then true else
 all4 fun p1_2 =>
 if !(ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_1 p1_2 p2_2 p3_2 p3_1 p2_1) then true else
 all4 fun p1_3 =>
 if !(ups6 p1_1 p1_2 p1_3 p2_3 p2_2 p2_1 && ups6 p1_2 p1_3 p1_4 p2_4 p2_3 p2_2 && ups6 p1_3 p1_4 p1_5 p2_5 p2_4 p2_3 && ups6 p1_2 p1_3 p2_3 p3_3 p3_2 p2_2 && ups6 p1_3 p1_4 p2_4 p3_4 p3_3 p2_3) then true else
 all4 fun p0_0 =>
 all4 fun p0_1 =>
 if !(ups6 p0_0 p0_1 p1_1 p2_1 p2_0 p1_0) then true else
 all4 fun p0_2 =>
 if !(ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1) then true else
 all4 fun p0_3 =>
 if !(ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2) then true else
 all4 fun p0_4 =>
 if !(ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2 && ups6 p0_3 p0_4 p0_5 p1_5 p1_4 p1_3 && ups6 p0_3 p0_4 p1_4 p2_4 p2_3 p1_3 && ups6 p0_4 p0_5 p1_5 p2_5 p2_4 p1_4) then true else (p1_3 != 0) && p0_2 == p1_3 && p0_3 == p1_3 && p1_1 == p1_3 && p1_2 == p1_3 && p2_0 == p1_3 && p2_1 == p1_3 && p2_2 == p1_3 && p3_0 == p1_3 && p3_1 == p1_3
lemma Tband6_kernel_true:Tband6_kernel=true:=by decide
lemma band6_cases {i j:ℕ} (hi:i ≤ 4) (hj:j ≤ 4) (hij1:2 ≤ i+j) (hij2:i+j ≤ 4)
   (hn1 : ¬ (i=0/\j=4)) (hn2 : ¬ (i=4/\j=0)) :
   (i=0/\j=2)\/(i=0/\j=3)\/(i=1/\j=1)\/(i=1/\j=2) \/
   (i=1/\j=3)\/(i=2/\j=0)\/(i=2/\j=1)\/(i=2/\j=2) \/
   (i=3/\j=0)\/(i=3/\j=1):=by
 omega
lemma Tband6_rect {bnext:ℕ} (hbnext_lt:bnext < 4) (hbnext_ne:bnext ≠ 0)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 6,g i j < 4) (hg:GoodRect 6 6 g)
   (hmid : ∀ i < 6,∀ j < 6,5 ≤ i+j->i+j ≤ 7->g i j=0)
   (hfar : ∀ i < 6,∀ j < 6,8 ≤ i+j->g i j=bnext) :
   g 1 3 ≠ 0 /\ ∀ i ≤ 4,∀ j ≤ 4,2 ≤ i+j->i+j ≤ 4 -> ¬ (i=0/\j=4) -> ¬ (i=4/\j=0) ->
     g i j=g 1 3:=by
 have h:=Tband6_kernel_true
 unfold Tband6_kernel at h
 dsimp only at h
 have h:=all3ne_elim h hbnext_lt hbnext_ne
 have hi_0:ups6 0 0 0 bnext 0 0=true:=by
   have ht:=u2 hg (2) (3)
   rw [hmid 2 (by omega) 3 (by omega) (by omega) (by omega),hmid 2 (by omega) 4 (by omega) (by omega) (by omega),hmid 2 (by omega) 5 (by omega) (by omega) (by omega),hfar 3 (by omega) 5 (by omega) (by omega),hmid 3 (by omega) 4 (by omega) (by omega) (by omega),hmid 3 (by omega) 3 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hi_2:ups6 0 0 bnext bnext bnext 0=true:=by
   have ht:=u2 hg (3) (3)
   rw [hmid 3 (by omega) 3 (by omega) (by omega) (by omega),hmid 3 (by omega) 4 (by omega) (by omega) (by omega),hfar 3 (by omega) 5 (by omega) (by omega),hfar 4 (by omega) 5 (by omega) (by omega),hfar 4 (by omega) 4 (by omega) (by omega),hmid 4 (by omega) 3 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hi_5:ups6 0 bnext bnext bnext bnext bnext=true:=by
   have ht:=u2 hg (4) (3)
   rw [hmid 4 (by omega) 3 (by omega) (by omega) (by omega),hfar 4 (by omega) 4 (by omega) (by omega),hfar 4 (by omega) 5 (by omega) (by omega),hfar 5 (by omega) 5 (by omega) (by omega),hfar 5 (by omega) 4 (by omega) (by omega),hfar 5 (by omega) 3 (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hi_0,hi_2,hi_5,Bool.and_self])
 have h:=a4 h hb 4 0
 have hs_0_0:ups6 (g 4 0) 0 0 0 0 0=true:=by
   have ht:=u2 hg (4) (0)
   rw [hmid 4 (by omega) 1 (by omega) (by omega) (by omega),hmid 4 (by omega) 2 (by omega) (by omega) (by omega),hmid 5 (by omega) 2 (by omega) (by omega) (by omega),hmid 5 (by omega) 1 (by omega) (by omega) (by omega),hmid 5 (by omega) 0 (by omega) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hs_0_0])
 have h:=a4 h hb 3 0
 have h:=a4 h hb 3 1
 have hs_2_0:ups6 (g 3 0) (g 3 1) 0 0 0 (g 4 0)=true:=by
   have ht:=u2 hg (3) (0)
   rw [hmid 3 (by omega) 2 (by omega) (by omega) (by omega),hmid 4 (by omega) 2 (by omega) (by omega) (by omega),hmid 4 (by omega) 1 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hs_2_1:ups6 (g 3 1) 0 0 0 0 0=true:=by
   have ht:=u2 hg (3) (1)
   rw [hmid 3 (by omega) 2 (by omega) (by omega) (by omega),hmid 3 (by omega) 3 (by omega) (by omega) (by omega),hmid 4 (by omega) 3 (by omega) (by omega) (by omega),hmid 4 (by omega) 2 (by omega) (by omega) (by omega),hmid 4 (by omega) 1 (by omega) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hs_2_0,hs_2_1,Bool.and_self])
 have h:=a4 h hb 2 0
 have h:=a4 h hb 2 1
 have hs_4_0:ups6 (g 2 0) (g 2 1) (g 3 1) 0 (g 4 0) (g 3 0)=true:=by
   have ht:=u3 hg (2) (0)
   rw [hmid 4 (by omega) 1 (by omega) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hs_4_0])
 have h:=a4 h hb 2 2
 have hs_5_0:ups6 (g 2 0) (g 2 1) (g 2 2) 0 (g 3 1) (g 3 0)=true:=by
   have ht:=u2 hg (2) (0)
   rw [hmid 3 (by omega) 2 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hs_5_1:ups6 (g 2 1) (g 2 2) 0 0 0 (g 3 1)=true:=by
   have ht:=u2 hg (2) (1)
   rw [hmid 2 (by omega) 3 (by omega) (by omega) (by omega),hmid 3 (by omega) 3 (by omega) (by omega) (by omega),hmid 3 (by omega) 2 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hs_5_2:ups6 (g 2 2) 0 0 0 0 0=true:=by
   have ht:=u2 hg (2) (2)
   rw [hmid 2 (by omega) 3 (by omega) (by omega) (by omega),hmid 2 (by omega) 4 (by omega) (by omega) (by omega),hmid 3 (by omega) 4 (by omega) (by omega) (by omega),hmid 3 (by omega) 3 (by omega) (by omega) (by omega),hmid 3 (by omega) 2 (by omega) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hs_5_0,hs_5_1,hs_5_2,Bool.and_self])
 have h:=a4 h hb 1 0
 have h:=a4 h hb 1 1
 have hs_7_0:ups6 (g 1 0) (g 1 1) (g 2 1) (g 3 1) (g 3 0) (g 2 0)=true:=by
   have ht:=u3 hg (1) (0)
   exact ht
 have h:=s1 h (by simp only [hs_7_0])
 have h:=a4 h hb 1 2
 have hs_8_0:ups6 (g 1 0) (g 1 1) (g 1 2) (g 2 2) (g 2 1) (g 2 0)=true:=by
   have ht:=u2 hg (1) (0)
   exact ht
 have hs_8_1:ups6 (g 1 1) (g 1 2) (g 2 2) 0 (g 3 1) (g 2 1)=true:=by
   have ht:=u3 hg (1) (1)
   rw [hmid 3 (by omega) 2 (by omega) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hs_8_0,hs_8_1,Bool.and_self])
 have h:=a4 h hb 1 3
 have hs_9_0:ups6 (g 1 1) (g 1 2) (g 1 3) 0 (g 2 2) (g 2 1)=true:=by
   have ht:=u2 hg (1) (1)
   rw [hmid 2 (by omega) 3 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hs_9_1:ups6 (g 1 2) (g 1 3) 0 0 0 (g 2 2)=true:=by
   have ht:=u2 hg (1) (2)
   rw [hmid 1 (by omega) 4 (by omega) (by omega) (by omega),hmid 2 (by omega) 4 (by omega) (by omega) (by omega),hmid 2 (by omega) 3 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hs_9_2:ups6 (g 1 3) 0 0 0 0 0=true:=by
   have ht:=u2 hg (1) (3)
   rw [hmid 1 (by omega) 4 (by omega) (by omega) (by omega),hmid 1 (by omega) 5 (by omega) (by omega) (by omega),hmid 2 (by omega) 5 (by omega) (by omega) (by omega),hmid 2 (by omega) 4 (by omega) (by omega) (by omega),hmid 2 (by omega) 3 (by omega) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hs_9_0,hs_9_1,hs_9_2,Bool.and_self])
 have h:=a4 h hb 0 0
 have h:=a4 h hb 0 1
 have hs_11_0:ups6 (g 0 0) (g 0 1) (g 1 1) (g 2 1) (g 2 0) (g 1 0)=true:=by
   have ht:=u3 hg (0) (0)
   exact ht
 have h:=s1 h (by simp only [hs_11_0])
 have h:=a4 h hb 0 2
 have hs_12_0:ups6 (g 0 0) (g 0 1) (g 0 2) (g 1 2) (g 1 1) (g 1 0)=true:=by
   have ht:=u2 hg (0) (0)
   exact ht
 have hs_12_1:ups6 (g 0 1) (g 0 2) (g 1 2) (g 2 2) (g 2 1) (g 1 1)=true:=by
   have ht:=u3 hg (0) (1)
   exact ht
 have h:=s1 h (by simp only [hs_12_0,hs_12_1,Bool.and_self])
 have h:=a4 h hb 0 3
 have hs_13_0:ups6 (g 0 1) (g 0 2) (g 0 3) (g 1 3) (g 1 2) (g 1 1)=true:=by
   have ht:=u2 hg (0) (1)
   exact ht
 have hs_13_1:ups6 (g 0 2) (g 0 3) (g 1 3) 0 (g 2 2) (g 1 2)=true:=by
   have ht:=u3 hg (0) (2)
   rw [hmid 2 (by omega) 3 (by omega) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hs_13_0,hs_13_1,Bool.and_self])
 have h:=a4 h hb 0 4
 have hs_14_0:ups6 (g 0 2) (g 0 3) (g 0 4) 0 (g 1 3) (g 1 2)=true:=by
   have ht:=u2 hg (0) (2)
   rw [hmid 1 (by omega) 4 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hs_14_1:ups6 (g 0 3) (g 0 4) 0 0 0 (g 1 3)=true:=by
   have ht:=u2 hg (0) (3)
   rw [hmid 0 (by omega) 5 (by omega) (by omega) (by omega),hmid 1 (by omega) 5 (by omega) (by omega) (by omega),hmid 1 (by omega) 4 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hs_14_3:ups6 (g 0 4) 0 0 0 0 0=true:=by
   have ht:=u3 hg (0) (4)
   rw [hmid 0 (by omega) 5 (by omega) (by omega) (by omega),hmid 1 (by omega) 5 (by omega) (by omega) (by omega),hmid 2 (by omega) 5 (by omega) (by omega) (by omega),hmid 2 (by omega) 4 (by omega) (by omega) (by omega),hmid 1 (by omega) 4 (by omega) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hs_14_0,hs_14_1,hs_14_3,Bool.and_self])
 simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,beq_iff_eq] at h
 rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩
 refine ⟨h1,fun i hi j hj hij1 hij2 hn1 hn2 => ?_⟩
 have hcases:=band6_cases hi hj hij1 hij2 hn1 hn2
 rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ |
                    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 · exact h2
 · exact h3
 · exact h4
 · exact h5
 · rfl
 · exact h6
 · exact h7
 · exact h8
 · exact h9
 · exact h10
lemma extT_out0_7 {d:ℕ} (t:Tri d->Fin 4) {i0 j0 a b:ℕ} (hij:i0+j0+5=d)
   (h1:5 ≤ a+b) (h2:a+b ≤ 7):extT d 0 t (i0+a) (j0+b)=0 :=
 extT_mid0 t (by omega) (by omega)
lemma extT_out0_8 {d:ℕ} (t:Tri d->Fin 4) {i0 j0 a b:ℕ} (hij:i0+j0+5=d)
   (h1:8 ≤ a+b):extT d 0 t (i0+a) (j0+b)=1 :=
 extT_far0 t (by omega)
lemma extT_subgrid_good6 {d:ℕ} (t:TSet d 0) {i0 j0:ℕ} (hij:i0+j0+5=d) :
   GoodRect 6 6 (fun i j=>extT d 0 t.1 (i0+i) (j0+j)):=by
 constructor
 · intro i j hi hj
   by_cases hlt:i0+i+(j0+j) < d
   · have h1:=(t.2 (i0+i) (j0+j) hlt).1
     rw [ups_eq_one_iff_ups6] at h1
     simpa only [cyc23, Nat.add_assoc] using h1
   · have hi':i=0\/i=1\/i=2\/i=3\/i=4:=by omega
     have hj':j=0\/j=1\/j=2\/j=3:=by omega
     rcases hi' with rfl|rfl|rfl|rfl|rfl <;>
       rcases hj' with rfl|rfl|rfl|rfl <;>
       first
       | (exfalso;omega)
       | (simp (disch:=omega) only [extT_out0_7 t.1 hij,extT_out0_8 t.1 hij];decide)
 · intro i j hi hj
   by_cases hlt:i0+i+(j0+j) < d
   · have h2:=(t.2 (i0+i) (j0+j) hlt).2
     rw [ups_eq_one_iff_ups6] at h2
     simpa only [cyc32, Nat.add_assoc] using h2
   · have hi':i=0\/i=1\/i=2\/i=3:=by omega
     have hj':j=0\/j=1\/j=2\/j=3\/j=4:=by omega
     rcases hi' with rfl|rfl|rfl|rfl <;>
       rcases hj' with rfl|rfl|rfl|rfl|rfl <;>
       first
       | (exfalso;omega)
       | (simp (disch:=omega) only [extT_out0_7 t.1 hij,extT_out0_8 t.1 hij];decide)
lemma Tband6_on_T {d:ℕ} (_hd:5 ≤ d) (t:TSet d 0) {i0 j0:ℕ} (hij:i0+j0+5=d) :
   let g:=fun i j=>extT d 0 t.1 (i0+i) (j0+j)
   g 1 3 ≠ 0 /\ ∀ i ≤ 4,∀ j ≤ 4,2 ≤ i+j->i+j ≤ 4 -> ¬ (i=0/\j=4) -> ¬ (i=4/\j=0) ->
     g i j=g 1 3:=by
 refine Tband6_rect (bnext:=1) (by omega) (by omega)
   (fun i _ j _=>extT_lt4 t.1 _ _) (extT_subgrid_good6 t hij) ?_ ?_
 · intro i _ j _ h1 h2
   exact extT_mid0 t.1 (by omega) (by omega)
 · intro i _ j _ h1
   exact extT_far0 t.1 (by omega)
lemma T_band_ge4 {d:ℕ} (hd:4 ≤ d) (t:TSet d 0) :
   let c:=extT d 0 t.1 1 (d-3)
   c ≠ 0 /\ ∀ i j,d-3 ≤ i+j->i+j ≤ d-1 -> ¬ (i=0/\j=d-1) -> ¬ (i=d-1/\j=0) ->
     extT d 0 t.1 i j=c:=by
 by_cases hd4:d=4
 · subst hd4
   exact T4_band t
 · have hd5:5 ≤ d:=by omega
   have htop:=Tband6_on_T hd5 t (i0:=0) (j0:=d-5) (by omega)
   have hpt : ∀ i0,i0 ≤ d-5 ->
       extT d 0 t.1 (i0+1) (d-5-i0+3)=extT d 0 t.1 1 (d-2):=by
     intro i0
     induction i0 with
     | zero =>
       intro _
       rw [show d-5-0+3=d-2 by omega]
     | succ k ih =>
       intro hk
       have hpk:=Tband6_on_T hd5 t (i0:=k) (j0:=d-5-k) (by omega)
       have eq1:=hpk.2 2 (by omega) 2 (by omega) (by omega) (by omega) (by omega) (by omega)
       have ea:k+2=(k+1)+1:=by omega
       have eb:d-5-k+2=d-5-(k+1)+3:=by omega
       have hc:extT d 0 t.1 (k+1+1) (d-5-(k+1)+3)=extT d 0 t.1 (k+1) (d-5-k+3):=by
         dsimp only at eq1
         rw [← ea,← eb]
         exact eq1
       exact hc.trans (ih (by omega))
   have htop1_ne:extT d 0 t.1 1 (d-2) ≠ 0:=by
     simpa only [Nat.zero_add,show d-5+3=d-2 by omega] using htop.1
   have hc_ne:extT d 0 t.1 1 (d-3) ≠ 0:=by
     have h13:=htop.2 1 (by omega) 2 (by omega) (by omega) (by omega) (by omega) (by omega)
     dsimp only at h13
     have e1:0+1=1:=rfl
     have e2:d-5+2=d-3:=by omega
     have e3:d-5+3=d-2:=by omega
     rw [e1,e2,e3] at h13
     rw [h13]
     exact htop1_ne
   refine ⟨hc_ne,fun i j hij1 hij2 hn1 hn2 => ?_⟩
   have hc_eq:extT d 0 t.1 1 (d-2)=extT d 0 t.1 1 (d-3):=by
     have h12:=htop.2 1 (by omega) 2 (by omega) (by omega) (by omega) (by omega) (by omega)
     dsimp only at h12
     have e1:0+1=1:=rfl
     have e2:d-5+2=d-3:=by omega
     have e3:d-5+3=d-2:=by omega
     rw [e1,e2,e3] at h12
     exact h12.symm
   have hpatch_eq : ∀ i0,i0 ≤ d-5 ->
       extT d 0 t.1 (i0+1) (d-5-i0+3)=extT d 0 t.1 1 (d-3):=by
     intro i0 hi0
     exact (hpt i0 hi0).trans hc_eq
   let i0:=max (i-3) (d-5-j)
   have hi0_le:i0 ≤ d-5:=by
     dsimp only [i0];omega
   have hp:=Tband6_on_T hd5 t (i0:=i0) (j0:=d-5-i0) (by omega)
   have hi_loc1:i0 ≤ i:=by dsimp only [i0];omega
   have hi_loc2:i-i0 ≤ 4:=by dsimp only [i0];omega
   have hj_loc1:d-5-i0 ≤ j:=by dsimp only [i0];omega
   have hj_loc2:j-(d-5-i0) ≤ 4:=by dsimp only [i0];omega
   have hn_loc1 : ¬ (i-i0=0/\j-(d-5-i0)=4):=by
     intro ⟨ha,hb⟩;apply hn1;constructor <;> omega
   have hn_loc2 : ¬ (i-i0=4/\j-(d-5-i0)=0):=by
     dsimp only [i0];omega
   have heq:=hp.2 (i-i0) hi_loc2 (j-(d-5-i0)) hj_loc2
     (by omega) (by omega) hn_loc1 hn_loc2
   dsimp only at heq
   have ei:i0+(i-i0)=i:=by omega
   have ej:d-5-i0+(j-(d-5-i0))=j:=by omega
   rw [ei,ej] at heq
   exact heq.trans (hpatch_eq i0 hi0_le)
def corner_ok (c x y:Fin 4):Bool :=
 (c != 0) && (x != 0) && (y != 0) &&
 ups6 c.val c.val x.val 0 c.val c.val &&
 ups6 c.val x.val 0 0 0 c.val &&
 ups6 c.val c.val c.val 0 y.val c.val &&
 ups6 c.val c.val 0 0 0 y.val
lemma corner_ok_card:Fintype.card { p:Fin 4 × Fin 4 × Fin 4 // corner_ok p.1 p.2.1 p.2.2=true } = 10:=by
 decide
lemma corner_ok_of_T {d:ℕ} (hd:4 ≤ d) (t:TSet d 0) :
   let c:Fin 4:=t.1 ⟨(⟨1,by omega⟩,⟨d-3,by omega⟩),by dsimp;omega⟩
   let x:Fin 4:=t.1 ⟨(⟨0,by omega⟩,⟨d-1,by omega⟩),by dsimp;omega⟩
   let y:Fin 4:=t.1 ⟨(⟨d-1,by omega⟩,⟨0,by omega⟩),by dsimp;omega⟩
   corner_ok c x y=true:=by
 intro c x y
 have hband:=T_band_ge4 hd t
 have hc_val:c.val=extT d 0 t.1 1 (d-3):=(extT_in t.1 (by omega)).symm
 have hx_val:x.val=extT d 0 t.1 0 (d-1):=(extT_in t.1 (by omega)).symm
 have hy_val:y.val=extT d 0 t.1 (d-1) 0:=(extT_in t.1 (by omega)).symm
 have hc_ne:c ≠ 0:=by intro h0;apply hband.1;rw [← hc_val,h0];rfl
 have hx_ne:x ≠ 0:=by
   have hu:=isT_ups23 t.2 0 (d-1) (by omega)
   rw [← hx_val,
       tm0 t.1 (i:=0) (j:=d-1+1),
       tm0 t.1 (i:=0) (j:=d-1+2),
       tm0 t.1 (i:=0+1) (j:=d-1+2),
       tm0 t.1 (i:=0+1) (j:=d-1+1),
       tm0 t.1 (i:=0+1) (j:=d-1)] at hu
   intro h0;rw [h0] at hu;revert hu;decide
 have hy_ne:y ≠ 0:=by
   have hu:=isT_ups23 t.2 (d-1) 0 (by omega)
   rw [← hy_val,
       tm0 t.1 (i:=d-1) (j:=0+1),
       tm0 t.1 (i:=d-1) (j:=0+2),
       tm0 t.1 (i:=d-1+1) (j:=0+2),
       tm0 t.1 (i:=d-1+1) (j:=0+1),
       tm0 t.1 (i:=d-1+1) (j:=0)] at hu
   intro h0;rw [h0] at hu;revert hu;decide
 have hu1:=isT_ups23 t.2 0 (d-3) (by omega)
 have hu2:=isT_ups23 t.2 0 (d-2) (by omega)
 have hu3:=isT_ups32 t.2 (d-3) 0 (by omega)
 have hu4:=isT_ups32 t.2 (d-2) 0 (by omega)
 have hb_at : ∀ i j,d-3 ≤ i+j->i+j ≤ d-1 -> ¬(i=0/\j=d-1) -> ¬(i=d-1/\j=0) ->
     extT d 0 t.1 i j=c.val:=fun i j h1 h2 hn1 hn2=>(hband.2 i j h1 h2 hn1 hn2).trans hc_val.symm
 have e_d31:d-3+1=d-2:=by omega
 have e_d32:d-3+2=d-1:=by omega
 have e_d21:d-2+1=d-1:=by omega
 have e_d22:d-2+2=d:=by omega
 rw [e_d31,e_d32] at hu1 hu3
 rw [e_d21,e_d22] at hu2 hu4
 rw [hb_at 0 (d-3) (by omega) (by omega) (by omega) (by omega),
     hb_at 0 (d-2) (by omega) (by omega) (by omega) (by omega),
     ← hx_val,
     tm0 t.1 (i:=0+1) (j:=d-1),
     hb_at (0+1) (d-2) (by omega) (by omega) (by omega) (by omega),
     hb_at (0+1) (d-3) (by omega) (by omega) (by omega) (by omega)] at hu1
 rw [hb_at 0 (d-2) (by omega) (by omega) (by omega) (by omega),
     ← hx_val,
     tm0 t.1 (i:=0) (j:=d),
     tm0 t.1 (i:=0+1) (j:=d),
     tm0 t.1 (i:=0+1) (j:=d-1),
     hb_at (0+1) (d-2) (by omega) (by omega) (by omega) (by omega)] at hu2
 rw [hb_at (d-3) 0 (by omega) (by omega) (by omega) (by omega),
     hb_at (d-3) (0+1) (by omega) (by omega) (by omega) (by omega),
     hb_at (d-2) (0+1) (by omega) (by omega) (by omega) (by omega),
     tm0 t.1 (i:=d-1) (j:=0+1),
     ← hy_val,
     hb_at (d-2) 0 (by omega) (by omega) (by omega) (by omega)] at hu3
 rw [hb_at (d-2) 0 (by omega) (by omega) (by omega) (by omega),
     hb_at (d-2) (0+1) (by omega) (by omega) (by omega) (by omega),
     tm0 t.1 (i:=d-1) (j:=0+1),
     tm0 t.1 (i:=d) (j:=0+1),
     tm0 t.1 (i:=d) (j:=0),
     ← hy_val] at hu4
 simp only [corner_ok,bne_iff_ne,ne_eq,Bool.and_eq_true,hc_ne,hx_ne,hy_ne,
   not_false_eq_true,hu1,hu2,hu3,hu4,and_self]
def glueT (d:ℕ) (c x y:Fin 4) (t':Tri (d-3)->Fin 4):Tri d->Fin 4:=fun z =>
 if hlt:z.1.1.val+z.1.2.val < d-3 then
   t' ⟨(⟨z.1.1.val,by omega⟩,⟨z.1.2.val,by omega⟩),hlt⟩
 else if z.1.1.val=0/\z.1.2.val=d-1 then x
 else if z.1.1.val=d-1/\z.1.2.val=0 then y
 else c
lemma extT_glue_in {d:ℕ} (_hd:4 ≤ d) (c x y:Fin 4) (t':Tri (d-3)->Fin 4)
   {i j:ℕ} (h1:i+j ≤ d-1) (hn1 : ¬(i=0/\j=d-1)) (hn2 : ¬(i=d-1/\j=0)) :
   extT d 0 (glueT d c x y t') i j=extT (d-3) c t' i j:=by
 by_cases hlt:i+j < d-3
 · rw [extT_in _ (by omega),extT_in _ hlt]
   simp [glueT,hlt]
 · rw [extT_in _ (by omega),extT_mid _ _ _ (by omega) (by omega)]
   simp [glueT,hlt,hn1,hn2]
lemma extT_glue_top {d:ℕ} (_hd:4 ≤ d) (c x y:Fin 4) (t':Tri (d-3)->Fin 4) :
   extT d 0 (glueT d c x y t') 0 (d-1)=x.val:=by
 rw [extT_in _ (by omega)]
 simp [glueT,show ¬(d-1 < d-3) by omega]
lemma extT_glue_left {d:ℕ} (_hd:4 ≤ d) (c x y:Fin 4) (t':Tri (d-3)->Fin 4) :
   extT d 0 (glueT d c x y t') (d-1) 0=y.val:=by
 rw [extT_in _ (by omega)]
 simp [glueT,show ¬(d-1 < d-3) by omega,show d-1 ≠ 0 by omega]
lemma extT_glue_band {d:ℕ} (_hd:4 ≤ d) (c x y:Fin 4) (t':Tri (d-3)->Fin 4)
   {i j:ℕ} (h0:d-3 ≤ i+j) (h1:i+j ≤ d-1)
   (hn1 : ¬(i=0/\j=d-1)) (hn2 : ¬(i=d-1/\j=0)) :
   extT d 0 (glueT d c x y t') i j=c.val:=by
 rw [extT_in _ (by omega)]
 simp [glueT,show ¬(i+j < d-3) by omega,hn1,hn2]
def topT (d:ℕ) (t:Tri d->Fin 4):Tri (d-3)->Fin 4:=fun z =>
 t ⟨(⟨z.1.1.val,by omega⟩,⟨z.1.2.val,by omega⟩),by dsimp;have:=z.2;omega⟩
lemma topT_isT {d:ℕ} (hd:4 ≤ d) (t:TSet d 0) :
   let c:=t.1 ⟨(⟨1,by omega⟩,⟨d-3,by omega⟩),by dsimp;omega⟩
   IsT (d-3) c (topT d t.1):=by
 intro c i j hij
 have hband:=T_band_ge4 hd t
 have hc_val:c.val=extT d 0 t.1 1 (d-3):=(extT_in t.1 (by omega)).symm
 have hagree : ∀ i' j',i'+j' ≤ d-1 -> ¬(i'=0/\j'=d-1) -> ¬(i'=d-1/\j'=0) ->
     extT (d-3) c (topT d t.1) i' j'=extT d 0 t.1 i' j':=by
   intro i' j' hs hn1 hn2
   by_cases hlt:i'+j' < d-3
   · rw [extT_in (topT d t.1) hlt,extT_in t.1 (by omega)];rfl
   · rw [extT_mid _ _ _ (by omega) (by omega)]
     exact ((hband.2 i' j' (by omega) hs hn1 hn2).trans hc_val.symm).symm
 have hb23:=(t.2 i j (by omega)).1
 have hb32:=(t.2 i j (by omega)).2
 have hcyc23:cyc23 (extT (d-3) c (topT d t.1)) i j=cyc23 (extT d 0 t.1) i j:=by
   ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc23] <;>
     exact hagree _ _ (by omega) (by omega) (by omega)
 have hcyc32:cyc32 (extT (d-3) c (topT d t.1)) i j=cyc32 (extT d 0 t.1) i j:=by
   ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc32] <;>
     exact hagree _ _ (by omega) (by omega) (by omega)
 rw [hcyc23,hcyc32]
 exact ⟨hb23,hb32⟩
lemma glueT_isT {d:ℕ} (hd:4 ≤ d) (c x y:Fin 4) (hok:corner_ok c x y=true)
   (t':TSet (d-3) c):IsT d 0 (glueT d c x y t'.1):=by
 simp only [corner_ok,Bool.and_eq_true,bne_iff_ne,ne_eq] at hok
 rcases hok with ⟨⟨⟨⟨⟨⟨hc_ne,hx_ne⟩,hy_ne⟩,hux1⟩,hux2⟩,huy1⟩,huy2⟩
 let gb {a b:ℕ} (h1:d-3 ≤ a+b:=by omega) (h2:a+b ≤ d-1:=by omega) (h3 : ¬ (a=0/\b=d-1):=by omega) (h4 : ¬ (a=d-1/\b=0):=by omega):=extT_glue_band hd c x y t'.1 h1 h2 h3 h4
 intro i j hij
 by_cases hlt:i+j < d-3
 · have hb23:=(t'.2 i j hlt).1
   have hb32:=(t'.2 i j hlt).2
   have hcyc23:cyc23 (extT d 0 (glueT d c x y t'.1)) i j=cyc23 (extT (d-3) c t'.1) i j:=by
     ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc23] <;>
       exact extT_glue_in hd c x y t'.1 (by omega) (by omega) (by omega)
   have hcyc32:cyc32 (extT d 0 (glueT d c x y t'.1)) i j=cyc32 (extT (d-3) c t'.1) i j:=by
     ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc32] <;>
       exact extT_glue_in hd c x y t'.1 (by omega) (by omega) (by omega)
   rw [hcyc23,hcyc32];exact ⟨hb23,hb32⟩
 · have hge:d-3 ≤ i+j:=by omega
   by_cases hi0:i=0
   · subst hi0
     have hjc:j=d-3\/j=d-2\/j=d-1:=by omega
     rcases hjc with rfl|rfl|rfl
     · have e1:d-3+1=d-2:=by omega
       have e2:d-3+2=d-1:=by omega
       constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32,e1,e2]
       · rw [gb,
             gb,
             extT_glue_top hd c x y t'.1,
             tm0 _ (i:=0+1) (j:=d-1),
             gb,
             gb]
         exact hux1
       · rw [gb,
             gb,
             gb,
             tm0 _ (i:=0+2) (j:=d-2),
             gb,
             gb]
         fin_cases c <;> simp_all [ups6,lt1]
     · have e1:d-2+1=d-1:=by omega
       have e2:d-2+2=d:=by omega
       constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32,e1,e2]
       · rw [gb,
             extT_glue_top hd c x y t'.1,
             tm0 _ (i:=0) (j:=d),
             tm0 _ (i:=0+1) (j:=d),
             tm0 _ (i:=0+1) (j:=d-1),
             gb]
         exact hux2
       · rw [gb,
             extT_glue_top hd c x y t'.1,
             tm0 _ (i:=0+1) (j:=d-1),
             tm0 _ (i:=0+2) (j:=d-1),
             tm0 _ (i:=0+2) (j:=d-2),
             gb]
         exact hux2
     · constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32]
       · rw [extT_glue_top hd c x y t'.1,
             tm0 _ (i:=0) (j:=d-1+1),
             tm0 _ (i:=0) (j:=d-1+2),
             tm0 _ (i:=0+1) (j:=d-1+2),
             tm0 _ (i:=0+1) (j:=d-1+1),
             tm0 _ (i:=0+1) (j:=d-1)]
         fin_cases x <;> simp_all [ups6,lt1]
       · rw [extT_glue_top hd c x y t'.1,
             tm0 _ (i:=0) (j:=d-1+1),
             tm0 _ (i:=0+1) (j:=d-1+1),
             tm0 _ (i:=0+2) (j:=d-1+1),
             tm0 _ (i:=0+2) (j:=d-1),
             tm0 _ (i:=0+1) (j:=d-1)]
         fin_cases x <;> simp_all [ups6,lt1]
   · by_cases hj0:j=0
     · subst hj0
       have hic:i=d-3\/i=d-2\/i=d-1:=by omega
       rcases hic with rfl|rfl|rfl
       · have e1:d-3+1=d-2:=by omega
         have e2:d-3+2=d-1:=by omega
         constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32,e1,e2]
         · rw [gb,
               gb,
               gb,
               tm0 _ (i:=d-2) (j:=0+2),
               gb,
               gb]
           fin_cases c <;> simp_all [ups6,lt1]
         · rw [gb,
               gb,
               gb,
               tm0 _ (i:=d-1) (j:=0+1),
               extT_glue_left hd c x y t'.1,
               gb]
           exact huy1
       · have e1:d-2+1=d-1:=by omega
         have e2:d-2+2=d:=by omega
         constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32,e1,e2]
         · rw [gb,
               gb,
               tm0 _ (i:=d-2) (j:=0+2),
               tm0 _ (i:=d-1) (j:=0+2),
               tm0 _ (i:=d-1) (j:=0+1),
               extT_glue_left hd c x y t'.1]
           exact huy2
         · rw [gb,
               gb,
               tm0 _ (i:=d-1) (j:=0+1),
               tm0 _ (i:=d) (j:=0+1),
               tm0 _ (i:=d) (j:=0),
               extT_glue_left hd c x y t'.1]
           exact huy2
       · constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32]
         · rw [extT_glue_left hd c x y t'.1,
               tm0 _ (i:=d-1) (j:=0+1),
               tm0 _ (i:=d-1) (j:=0+2),
               tm0 _ (i:=d-1+1) (j:=0+2),
               tm0 _ (i:=d-1+1) (j:=0+1),
               tm0 _ (i:=d-1+1) (j:=0)]
           fin_cases y <;> simp_all [ups6,lt1]
         · rw [extT_glue_left hd c x y t'.1,
               tm0 _ (i:=d-1) (j:=0+1),
               tm0 _ (i:=d-1+1) (j:=0+1),
               tm0 _ (i:=d-1+2) (j:=0+1),
               tm0 _ (i:=d-1+2) (j:=0),
               tm0 _ (i:=d-1+1) (j:=0)]
           fin_cases y <;> simp_all [ups6,lt1]
     · have hs:i+j=d-3\/i+j=d-2\/i+j=d-1:=by omega
       rcases hs with hs|hs|hs
       · constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32]
         · rw [gb,
               gb,
               gb,
               tm0 _ (i:=i+1) (j:=j+2),
               gb,
               gb]
           fin_cases c <;> simp_all [ups6,lt1]
         · rw [gb,
               gb,
               gb,
               tm0 _ (i:=i+2) (j:=j+1),
               gb,
               gb]
           fin_cases c <;> simp_all [ups6,lt1]
       · constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32]
         · rw [gb,
               gb,
               tm0 _ (i:=i) (j:=j+2),
               tm0 _ (i:=i+1) (j:=j+2),
               tm0 _ (i:=i+1) (j:=j+1),
               gb]
           fin_cases c <;> simp_all [ups6,lt1]
         · rw [gb,
               gb,
               tm0 _ (i:=i+1) (j:=j+1),
               tm0 _ (i:=i+2) (j:=j+1),
               tm0 _ (i:=i+2) (j:=j),
               gb]
           fin_cases c <;> simp_all [ups6,lt1]
       · constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32]
         · rw [gb,
               tm0 _ (i:=i) (j:=j+1),
               tm0 _ (i:=i) (j:=j+2),
               tm0 _ (i:=i+1) (j:=j+2),
               tm0 _ (i:=i+1) (j:=j+1),
               tm0 _ (i:=i+1) (j:=j)]
           fin_cases c <;> simp_all [ups6,lt1]
         · rw [gb,
               tm0 _ (i:=i) (j:=j+1),
               tm0 _ (i:=i+1) (j:=j+1),
               tm0 _ (i:=i+2) (j:=j+1),
               tm0 _ (i:=i+2) (j:=j),
               tm0 _ (i:=i+1) (j:=j)]
           fin_cases c <;> simp_all [ups6,lt1]
lemma TSet_heq {d:ℕ} {b1 b2:Fin 4} (hb:b1=b2) (t1:TSet d b1) (t2:TSet d b2)
   (hf:t1.1=t2.1):HEq t1 t2:=by
 subst hb
 exact heq_of_eq (Subtype.ext hf)
lemma TSet_equiv_sigma (d:ℕ) (hd:4 ≤ d) :
   Nonempty (TSet d 0 ≃ Σ p : { p:Fin 4 × Fin 4 × Fin 4 // corner_ok p.1 p.2.1 p.2.2=true },
     TSet (d-3) p.1.1):=by
 refine ⟨{
   toFun:=fun t =>
     let c:=t.1 ⟨(⟨1,by omega⟩,⟨d-3,by omega⟩),by dsimp;omega⟩
     let x:=t.1 ⟨(⟨0,by omega⟩,⟨d-1,by omega⟩),by dsimp;omega⟩
     let y:=t.1 ⟨(⟨d-1,by omega⟩,⟨0,by omega⟩),by dsimp;omega⟩
     ⟨⟨(c,x,y),corner_ok_of_T hd t⟩,⟨topT d t.1,topT_isT hd t⟩⟩,
   invFun:=fun s =>
     ⟨glueT d s.1.1.1 s.1.1.2.1 s.1.1.2.2 s.2.1,
      glueT_isT hd s.1.1.1 s.1.1.2.1 s.1.1.2.2 s.1.2 s.2⟩,
   left_inv:=fun t=>by
     ext z
     have hband:=T_band_ge4 hd t
     have hc_val:(t.1 ⟨(⟨1,by omega⟩,⟨d-3,by omega⟩),by dsimp;omega⟩).val=extT d 0 t.1 1 (d-3) :=
       (extT_in t.1 (by omega)).symm
     dsimp only [glueT]
     split_ifs with hlt h0 h1
     · rfl
     · rcases h0 with ⟨h0a,h0b⟩
       have hz:z=⟨(⟨0,by omega⟩,⟨d-1,by omega⟩),by dsimp;omega⟩ :=
         Subtype.ext (Prod.ext (Fin.ext h0a) (Fin.ext h0b))
       rw [hz]
     · rcases h1 with ⟨h1a,h1b⟩
       have hz:z=⟨(⟨d-1,by omega⟩,⟨0,by omega⟩),by dsimp;omega⟩ :=
         Subtype.ext (Prod.ext (Fin.ext h1a) (Fin.ext h1b))
       rw [hz]
     · rw [← extT_in (b:=0) t.1 z.2,hc_val]
       exact (hband.2 z.1.1.val z.1.2.val (by omega) (by omega)
         (fun ⟨ha,hb⟩=>h0 ⟨ha,hb⟩) (fun ⟨ha,hb⟩=>h1 ⟨ha,hb⟩)).symm,
   right_inv:=fun s=>by
     rcases s with ⟨⟨⟨c,x,y⟩,hok⟩,t'⟩
     have hc_eq:glueT d c x y t'.1 ⟨(⟨1,by omega⟩,⟨d-3,by omega⟩),by dsimp;omega⟩=c:=by
       dsimp only [glueT]
       rw [dif_neg (by omega),if_neg (by intro h;cases h;omega),
           if_neg (by intro h;cases h;omega)]
     have hx_eq:glueT d c x y t'.1 ⟨(⟨0,by omega⟩,⟨d-1,by omega⟩),by dsimp;omega⟩=x:=by
       dsimp only [glueT]
       rw [dif_neg (by omega),if_pos (by exact ⟨rfl,rfl⟩)]
     have hy_eq:glueT d c x y t'.1 ⟨(⟨d-1,by omega⟩,⟨0,by omega⟩),by dsimp;omega⟩=y:=by
       dsimp only [glueT]
       rw [dif_neg (by omega),if_neg (by intro h;cases h;omega),
           if_pos (by exact ⟨rfl,rfl⟩)]
     have ht_eq:topT d (glueT d c x y t'.1)=t'.1:=by
       ext z
       dsimp only [topT,glueT]
       rw [dif_pos z.2]
     exact Sigma.ext (Subtype.ext (Prod.ext hc_eq (Prod.ext hx_eq hy_eq)))
       (TSet_heq hc_eq _ _ ht_eq) }⟩
theorem TSet_card (d:ℕ) (b:Fin 4):Fintype.card (TSet d b)=w d:=by
 rw [TSet_card_eq_zero]
 induction d using Nat.strong_induction_on with
 | h d ih =>
   match d with
   | 0=>exact TSet_card_0
   | 1=>exact TSet_card_1
   | 2=>exact TSet_card_2
   | 3=>exact TSet_card_3
   | k+4 =>
     rcases TSet_equiv_sigma (k+4) (by omega) with ⟨e⟩
     rw [Fintype.card_congr e,Fintype.card_sigma]
     have hsub : ∀ p : { p:Fin 4 × Fin 4 × Fin 4 // corner_ok p.1 p.2.1 p.2.2=true },
         Fintype.card (TSet ((k+4)-3) p.1.1)=w (k+1):=by
       intro p
       have heq:(k+4)-3=k+1:=rfl
       rw [heq,TSet_card_eq_zero]
       exact ih (k+1) (by omega)
     simp only [hsub,Finset.sum_const,Finset.card_univ,corner_ok_card,smul_eq_mul]
     rfl
lemma sub_val_eq (a b:Fin 4):(a.val+(4-b.val)) % 4=(a-b).val:=by
 fin_cases a <;> fin_cases b <;> rfl
lemma sub_val_mod_eq (a b:Fin 4):(a.val+(4-b.val) % 4) % 4=(a-b).val:=by
 fin_cases a <;> fin_cases b <;> rfl
lemma neg_val_eq (a:Fin 4):(-a).val=(4-a.val) % 4:=by
 fin_cases a <;> rfl
lemma neg_sub_eq (a b:Fin 4) :
   (⟨3-b.val,by omega⟩:Fin 4)-⟨3-a.val,by omega⟩=a-b:=by
 fin_cases a <;> fin_cases b <;> rfl
lemma ups6_shiftK (k a0 a1 a2 a3 a4 a5 : ℕ)
    (h0 : a0 < 4) (h1 : a1 < 4) (h2 : a2 < 4) (h3 : a3 < 4) (h4 : a4 < 4) (h5 : a5 < 4) :
    ups6 ((a0 + k) % 4) ((a1 + k) % 4) ((a2 + k) % 4)
         ((a3 + k) % 4) ((a4 + k) % 4) ((a5 + k) % 4) = ups6 a0 a1 a2 a3 a4 a5 := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
      Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5]
  | succ k ih =>
    have e : ∀ x, (x + (k + 1)) % 4 = ((x + k) % 4 + 1) % 4 := fun x => by omega
    rw [e a0, e a1, e a2, e a3, e a4, e a5,
        ups6_shift1 _ _ _ _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
          (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
          (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)), ih]

lemma ups_unshiftK (b a0 a1 a2 a3 a4 a5 : Fin 4)
    (h : ups6 (a0 - b).val (a1 - b).val (a2 - b).val (a3 - b).val (a4 - b).val (a5 - b).val = true) :
    ups6 a0.val a1.val a2.val a3.val a4.val a5.val = true := by
  have hs := ups6_shiftK b.val (a0 - b).val (a1 - b).val (a2 - b).val (a3 - b).val (a4 - b).val (a5 - b).val
    (a0 - b).isLt (a1 - b).isLt (a2 - b).isLt (a3 - b).isLt (a4 - b).isLt (a5 - b).isLt
  have e : ∀ x : Fin 4, ((x - b).val + b.val) % 4 = x.val := fun x => by fin_cases x <;> fin_cases b <;> rfl
  rw [e a0, e a1, e a2, e a3, e a4, e a5] at hs
  exact hs.trans h
def Brow0_kernel:Bool :=
 all3ne 0 fun b2 =>
 all3ne b2 fun b3 =>
 let p1_1:=0
 let p1_2:=0
 let p1_3:=0
 let p2_1:=0
 let p2_2:=0
 let p2_3:=b2
 let p2_4:=b2
 let p3_1:=0
 let p3_2:=b2
 let p3_3:=b2
 let p3_4:=b2
 let p3_5:=b3
 if !(ups6 p1_1 p1_2 p1_3 p2_3 p2_2 p2_1 && ups6 p2_1 p2_2 p2_3 p3_3 p3_2 p3_1 && ups6 p2_2 p2_3 p2_4 p3_4 p3_3 p3_2 && ups6 p1_1 p1_2 p2_2 p3_2 p3_1 p2_1 && ups6 p1_2 p1_3 p2_3 p3_3 p3_2 p2_2) then true else
 all4 fun p3_0 =>
 all4 fun p2_0 =>
 if !(ups6 p2_0 p2_1 p2_2 p3_2 p3_1 p3_0) then true else
 all4 fun p2_5 =>
 if !(ups6 p2_3 p2_4 p2_5 p3_5 p3_4 p3_3) then true else
 all4 fun p1_0 =>
 if !(ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_0 p1_1 p2_1 p3_1 p3_0 p2_0) then true else
 all4 fun p1_4 =>
 if !(ups6 p1_2 p1_3 p1_4 p2_4 p2_3 p2_2 && ups6 p1_3 p1_4 p2_4 p3_4 p3_3 p2_3) then true else
 all4 fun p1_5 =>
 if !(ups6 p1_3 p1_4 p1_5 p2_5 p2_4 p2_3 && ups6 p1_4 p1_5 p2_5 p3_5 p3_4 p2_4) then true else
 all4 fun p0_2 =>
 all4 fun p0_3 =>
 if !(ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2) then true else
 all4 fun p0_1 =>
 if !(ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1) then true else
 all4 fun p0_4 =>
 if !(ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2 && ups6 p0_3 p0_4 p1_4 p2_4 p2_3 p1_3) then true else
 all4 fun p0_0 =>
 if !(ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_0 p0_1 p1_1 p2_1 p2_0 p1_0) then true else
 all4 fun p0_5 =>
 if !(ups6 p0_3 p0_4 p0_5 p1_5 p1_4 p1_3 && ups6 p0_4 p0_5 p1_5 p2_5 p2_4 p1_4) then true else (p0_2 == 0) && (p0_3 == 0)
lemma Brow0_kernel_true:Brow0_kernel=true:=by decide
lemma Brow0_rect {b2 b3:ℕ} (hb2_lt:b2 < 4) (hb2_ne:b2 ≠ 0) (hb3_lt:b3 < 4) (hb3_ne:b3 ≠ b2)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 4,∀ j < 6,g i j < 4) (hg:GoodRect 4 6 g)
   (hfix_1_1:g 1 1=0)
   (hfix_1_2:g 1 2=0)
   (hfix_1_3:g 1 3=0)
   (hfix_2_1:g 2 1=0)
   (hfix_2_2:g 2 2=0)
   (hfix_2_3:g 2 3=b2)
   (hfix_2_4:g 2 4=b2)
   (hfix_3_1:g 3 1=0)
   (hfix_3_2:g 3 2=b2)
   (hfix_3_3:g 3 3=b2)
   (hfix_3_4:g 3 4=b2)
   (hfix_3_5:g 3 5=b3) :
   g 0 2=0/\g 0 3=0:=by
 have h:=Brow0_kernel_true
 unfold Brow0_kernel at h
 dsimp only at h
 have h:=all3ne_elim h hb2_lt hb2_ne
 have h:=all3ne_elim h hb3_lt hb3_ne
 have hi_0:ups6 0 0 0 b2 0 0=true:=by
   have ht:=u2 hg (1) (1)
   rw [hfix_1_1,hfix_1_2,hfix_1_3,hfix_2_3,hfix_2_2,hfix_2_1] at ht
   exact ht
 have hi_1:ups6 0 0 b2 b2 b2 0=true:=by
   have ht:=u2 hg (2) (1)
   rw [hfix_2_1,hfix_2_2,hfix_2_3,hfix_3_3,hfix_3_2,hfix_3_1] at ht
   exact ht
 have hi_2:ups6 0 b2 b2 b2 b2 b2=true:=by
   have ht:=u2 hg (2) (2)
   rw [hfix_2_2,hfix_2_3,hfix_2_4,hfix_3_4,hfix_3_3,hfix_3_2] at ht
   exact ht
 have h:=s1 h (by simp only [hi_0,hi_1,hi_2,Bool.and_self])
 have h:=a4 h hb 3 0
 have h:=a4 h hb 2 0
 have hs_1_0:ups6 (g 2 0) 0 0 b2 0 (g 3 0)=true:=by
   have ht:=u2 hg (2) (0)
   rw [hfix_2_1,hfix_2_2,hfix_3_2,hfix_3_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_1_0])
 have h:=a4 h hb 2 5
 have hs_2_0:ups6 b2 b2 (g 2 5) b3 b2 b2=true:=by
   have ht:=u2 hg (2) (3)
   rw [hfix_2_3,hfix_2_4,hfix_3_5,hfix_3_4,hfix_3_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_2_0])
 have h:=a4 h hb 1 0
 have hs_3_0:ups6 (g 1 0) 0 0 0 0 (g 2 0)=true:=by
   have ht:=u2 hg (1) (0)
   rw [hfix_1_1,hfix_1_2,hfix_2_2,hfix_2_1] at ht
   exact ht
 have hs_3_1:ups6 (g 1 0) 0 0 0 (g 3 0) (g 2 0)=true:=by
   have ht:=u3 hg (1) (0)
   rw [hfix_1_1,hfix_2_1,hfix_3_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_3_0,hs_3_1,Bool.and_self])
 have h:=a4 h hb 1 4
 have hs_4_0:ups6 0 0 (g 1 4) b2 b2 0=true:=by
   have ht:=u2 hg (1) (2)
   rw [hfix_1_2,hfix_1_3,hfix_2_4,hfix_2_3,hfix_2_2] at ht
   exact ht
 have hs_4_1:ups6 0 (g 1 4) b2 b2 b2 b2=true:=by
   have ht:=u3 hg (1) (3)
   rw [hfix_1_3,hfix_2_4,hfix_3_4,hfix_3_3,hfix_2_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_4_0,hs_4_1,Bool.and_self])
 have h:=a4 h hb 1 5
 have hs_5_0:ups6 0 (g 1 4) (g 1 5) (g 2 5) b2 b2=true:=by
   have ht:=u2 hg (1) (3)
   rw [hfix_1_3,hfix_2_4,hfix_2_3] at ht
   exact ht
 have hs_5_1:ups6 (g 1 4) (g 1 5) (g 2 5) b3 b2 b2=true:=by
   have ht:=u3 hg (1) (4)
   rw [hfix_3_5,hfix_3_4,hfix_2_4] at ht
   exact ht
 have h:=s1 h (by simp only [hs_5_0,hs_5_1,Bool.and_self])
 have h:=a4 h hb 0 2
 have h:=a4 h hb 0 3
 have hs_7_0:ups6 (g 0 2) (g 0 3) 0 b2 0 0=true:=by
   have ht:=u3 hg (0) (2)
   rw [hfix_1_3,hfix_2_3,hfix_2_2,hfix_1_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_7_0])
 have h:=a4 h hb 0 1
 have hs_8_0:ups6 (g 0 1) (g 0 2) (g 0 3) 0 0 0=true:=by
   have ht:=u2 hg (0) (1)
   rw [hfix_1_3,hfix_1_2,hfix_1_1] at ht
   exact ht
 have hs_8_1:ups6 (g 0 1) (g 0 2) 0 0 0 0=true:=by
   have ht:=u3 hg (0) (1)
   rw [hfix_1_2,hfix_2_2,hfix_2_1,hfix_1_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_8_0,hs_8_1,Bool.and_self])
 have h:=a4 h hb 0 4
 have hs_9_0:ups6 (g 0 2) (g 0 3) (g 0 4) (g 1 4) 0 0=true:=by
   have ht:=u2 hg (0) (2)
   rw [hfix_1_3,hfix_1_2] at ht
   exact ht
 have hs_9_1:ups6 (g 0 3) (g 0 4) (g 1 4) b2 b2 0=true:=by
   have ht:=u3 hg (0) (3)
   rw [hfix_2_4,hfix_2_3,hfix_1_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_9_0,hs_9_1,Bool.and_self])
 have h:=a4 h hb 0 0
 have hs_10_0:ups6 (g 0 0) (g 0 1) (g 0 2) 0 0 (g 1 0)=true:=by
   have ht:=u2 hg (0) (0)
   rw [hfix_1_2,hfix_1_1] at ht
   exact ht
 have hs_10_1:ups6 (g 0 0) (g 0 1) 0 0 (g 2 0) (g 1 0)=true:=by
   have ht:=u3 hg (0) (0)
   rw [hfix_1_1,hfix_2_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_10_0,hs_10_1,Bool.and_self])
 have h:=a4 h hb 0 5
 have hs_11_0:ups6 (g 0 3) (g 0 4) (g 0 5) (g 1 5) (g 1 4) 0=true:=by
   have ht:=u2 hg (0) (3)
   rw [hfix_1_3] at ht
   exact ht
 have hs_11_1:ups6 (g 0 4) (g 0 5) (g 1 5) (g 2 5) b2 (g 1 4)=true:=by
   have ht:=u3 hg (0) (4)
   rw [hfix_2_4] at ht
   exact ht
 have h:=s1 h (by simp only [hs_11_0,hs_11_1,Bool.and_self])
 simp only [Bool.and_eq_true,beq_iff_eq] at h
 exact h
lemma Brow0_rect_shift (b1 b2 b3:Fin 4) (h12:b1 ≠ b2) (h23:b2 ≠ b3)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 4,∀ j < 6,g i j < 4) (hg:GoodRect 4 6 g)
   (h31:g 3 1=b1.val) (h32:g 3 2=b2.val) (h33:g 3 3=b2.val)
   (h34:g 3 4=b2.val) (h35:g 3 5=b3.val)
   (h21:g 2 1=b1.val) (h22:g 2 2=b1.val) (h23_c:g 2 3=b2.val) (h24:g 2 4=b2.val)
   (h11:g 1 1=b1.val) (h12_c:g 1 2=b1.val) (h13:g 1 3=b1.val) :
   g 0 2=b1.val/\g 0 3=b1.val:=by
 have hb2_ne:(b2-b1).val ≠ 0:=fun h=>h12 (sub_eq_zero.mp (Fin.ext h)).symm
 have hb3_ne:(b3-b1).val ≠ (b2-b1).val:=fun h=>h23 (by
   have:=sub_left_inj.mp (Fin.ext h);exact this.symm)
 have hres:=Brow0_rect (b2:=(b2-b1).val) (b3:=(b3-b1).val)
   (b2-b1).isLt hb2_ne (b3-b1).isLt hb3_ne
   (g:=shiftK_fn (4-b1.val) g)
   (fun _ _ _ _=>Nat.mod_lt _ (by decide))
   (goodRect_shiftK (4-b1.val) hb hg)
   (by simp [shiftK_fn,h11])
   (by simp [shiftK_fn,h12_c])
   (by simp [shiftK_fn,h13])
   (by simp [shiftK_fn,h21])
   (by simp [shiftK_fn,h22])
   (by simp [shiftK_fn,h23_c,sub_val_eq])
   (by simp [shiftK_fn,h24,sub_val_eq])
   (by simp [shiftK_fn,h31])
   (by simp [shiftK_fn,h32,sub_val_eq])
   (by simp [shiftK_fn,h33,sub_val_eq])
   (by simp [shiftK_fn,h34,sub_val_eq])
   (by simp [shiftK_fn,h35,sub_val_eq])
 have hg02:g 0 2 < 4:=hb 0 (by omega) 2 (by omega)
 have hg03:g 0 3 < 4:=hb 0 (by omega) 3 (by omega)
 have hb1:b1.val < 4:=b1.isLt
 simp only [shiftK_fn] at hres
 exact ⟨by omega,by omega⟩
def Arow0_kernel:Bool :=
 all3ne 0 fun b1 =>
 all3ne b1 fun b2 =>
 let p1_1:=0
 let p1_2:=0
 let p1_3:=b1
 let p2_1:=0
 let p2_2:=b1
 let p2_3:=b1
 let p2_4:=b1
 let p3_1:=b1
 let p3_2:=b1
 let p3_3:=b1
 let p3_4:=b2
 let p3_5:=b2
 if !(ups6 p1_1 p1_2 p1_3 p2_3 p2_2 p2_1 && ups6 p2_1 p2_2 p2_3 p3_3 p3_2 p3_1 && ups6 p2_2 p2_3 p2_4 p3_4 p3_3 p3_2 && ups6 p1_1 p1_2 p2_2 p3_2 p3_1 p2_1 && ups6 p1_2 p1_3 p2_3 p3_3 p3_2 p2_2) then true else
 all4 fun p3_0 =>
 all4 fun p2_0 =>
 if !(ups6 p2_0 p2_1 p2_2 p3_2 p3_1 p3_0) then true else
 all4 fun p2_5 =>
 if !(ups6 p2_3 p2_4 p2_5 p3_5 p3_4 p3_3) then true else
 all4 fun p1_0 =>
 if !(ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_0 p1_1 p2_1 p3_1 p3_0 p2_0) then true else
 all4 fun p1_4 =>
 if !(ups6 p1_2 p1_3 p1_4 p2_4 p2_3 p2_2 && ups6 p1_3 p1_4 p2_4 p3_4 p3_3 p2_3) then true else
 all4 fun p1_5 =>
 if !(ups6 p1_3 p1_4 p1_5 p2_5 p2_4 p2_3 && ups6 p1_4 p1_5 p2_5 p3_5 p3_4 p2_4) then true else
 all4 fun p0_1 =>
 all4 fun p0_2 =>
 if !(ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1) then true else
 all4 fun p0_3 =>
 if !(ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2) then true else
 all4 fun p0_4 =>
 if !(ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2 && ups6 p0_3 p0_4 p1_4 p2_4 p2_3 p1_3) then true else
 all4 fun p0_0 =>
 if !(ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_0 p0_1 p1_1 p2_1 p2_0 p1_0) then true else
 all4 fun p0_5 =>
 if !(ups6 p0_3 p0_4 p0_5 p1_5 p1_4 p1_3 && ups6 p0_4 p0_5 p1_5 p2_5 p2_4 p1_4) then true else (p0_1 == 0) && (p0_2 == 0) && (p1_4 == b1)
lemma Arow0_kernel_true:Arow0_kernel=true:=by decide
lemma Arow0_rect {b1 b2:ℕ} (hb1_lt:b1 < 4) (hb1_ne:b1 ≠ 0) (hb2_lt:b2 < 4) (hb2_ne:b2 ≠ b1)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 4,∀ j < 6,g i j < 4) (hg:GoodRect 4 6 g)
   (hfix_1_1:g 1 1=0)
   (hfix_1_2:g 1 2=0)
   (hfix_1_3:g 1 3=b1)
   (hfix_2_1:g 2 1=0)
   (hfix_2_2:g 2 2=b1)
   (hfix_2_3:g 2 3=b1)
   (hfix_2_4:g 2 4=b1)
   (hfix_3_1:g 3 1=b1)
   (hfix_3_2:g 3 2=b1)
   (hfix_3_3:g 3 3=b1)
   (hfix_3_4:g 3 4=b2)
   (hfix_3_5:g 3 5=b2) :
   g 0 1=0/\g 0 2=0/\g 1 4=b1:=by
 have h:=Arow0_kernel_true
 unfold Arow0_kernel at h
 dsimp only at h
 have h:=all3ne_elim h hb1_lt hb1_ne
 have h:=all3ne_elim h hb2_lt hb2_ne
 have hi_0:ups6 0 0 b1 b1 b1 0=true:=by
   have ht:=u2 hg (1) (1)
   rw [hfix_1_1,hfix_1_2,hfix_1_3,hfix_2_3,hfix_2_2,hfix_2_1] at ht
   exact ht
 have hi_1:ups6 0 b1 b1 b1 b1 b1=true:=by
   have ht:=u2 hg (2) (1)
   rw [hfix_2_1,hfix_2_2,hfix_2_3,hfix_3_3,hfix_3_2,hfix_3_1] at ht
   exact ht
 have hi_2:ups6 b1 b1 b1 b2 b1 b1=true:=by
   have ht:=u2 hg (2) (2)
   rw [hfix_2_2,hfix_2_3,hfix_2_4,hfix_3_4,hfix_3_3,hfix_3_2] at ht
   exact ht
 have h:=s1 h (by simp only [hi_0,hi_1,hi_2,Bool.and_self])
 have h:=a4 h hb 3 0
 have h:=a4 h hb 2 0
 have hs_1_0:ups6 (g 2 0) 0 b1 b1 b1 (g 3 0)=true:=by
   have ht:=u2 hg (2) (0)
   rw [hfix_2_1,hfix_2_2,hfix_3_2,hfix_3_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_1_0])
 have h:=a4 h hb 2 5
 have hs_2_0:ups6 b1 b1 (g 2 5) b2 b2 b1=true:=by
   have ht:=u2 hg (2) (3)
   rw [hfix_2_3,hfix_2_4,hfix_3_5,hfix_3_4,hfix_3_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_2_0])
 have h:=a4 h hb 1 0
 have hs_3_0:ups6 (g 1 0) 0 0 b1 0 (g 2 0)=true:=by
   have ht:=u2 hg (1) (0)
   rw [hfix_1_1,hfix_1_2,hfix_2_2,hfix_2_1] at ht
   exact ht
 have hs_3_1:ups6 (g 1 0) 0 0 b1 (g 3 0) (g 2 0)=true:=by
   have ht:=u3 hg (1) (0)
   rw [hfix_1_1,hfix_2_1,hfix_3_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_3_0,hs_3_1,Bool.and_self])
 have h:=a4 h hb 1 4
 have hs_4_0:ups6 0 b1 (g 1 4) b1 b1 b1=true:=by
   have ht:=u2 hg (1) (2)
   rw [hfix_1_2,hfix_1_3,hfix_2_4,hfix_2_3,hfix_2_2] at ht
   exact ht
 have hs_4_1:ups6 b1 (g 1 4) b1 b2 b1 b1=true:=by
   have ht:=u3 hg (1) (3)
   rw [hfix_1_3,hfix_2_4,hfix_3_4,hfix_3_3,hfix_2_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_4_0,hs_4_1,Bool.and_self])
 have h:=a4 h hb 1 5
 have hs_5_0:ups6 b1 (g 1 4) (g 1 5) (g 2 5) b1 b1=true:=by
   have ht:=u2 hg (1) (3)
   rw [hfix_1_3,hfix_2_4,hfix_2_3] at ht
   exact ht
 have hs_5_1:ups6 (g 1 4) (g 1 5) (g 2 5) b2 b2 b1=true:=by
   have ht:=u3 hg (1) (4)
   rw [hfix_3_5,hfix_3_4,hfix_2_4] at ht
   exact ht
 have h:=s1 h (by simp only [hs_5_0,hs_5_1,Bool.and_self])
 have h:=a4 h hb 0 1
 have h:=a4 h hb 0 2
 have hs_7_0:ups6 (g 0 1) (g 0 2) 0 b1 0 0=true:=by
   have ht:=u3 hg (0) (1)
   rw [hfix_1_2,hfix_2_2,hfix_2_1,hfix_1_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_7_0])
 have h:=a4 h hb 0 3
 have hs_8_0:ups6 (g 0 1) (g 0 2) (g 0 3) b1 0 0=true:=by
   have ht:=u2 hg (0) (1)
   rw [hfix_1_3,hfix_1_2,hfix_1_1] at ht
   exact ht
 have hs_8_1:ups6 (g 0 2) (g 0 3) b1 b1 b1 0=true:=by
   have ht:=u3 hg (0) (2)
   rw [hfix_1_3,hfix_2_3,hfix_2_2,hfix_1_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_8_0,hs_8_1,Bool.and_self])
 have h:=a4 h hb 0 4
 have hs_9_0:ups6 (g 0 2) (g 0 3) (g 0 4) (g 1 4) b1 0=true:=by
   have ht:=u2 hg (0) (2)
   rw [hfix_1_3,hfix_1_2] at ht
   exact ht
 have hs_9_1:ups6 (g 0 3) (g 0 4) (g 1 4) b1 b1 b1=true:=by
   have ht:=u3 hg (0) (3)
   rw [hfix_2_4,hfix_2_3,hfix_1_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_9_0,hs_9_1,Bool.and_self])
 have h:=a4 h hb 0 0
 have hs_10_0:ups6 (g 0 0) (g 0 1) (g 0 2) 0 0 (g 1 0)=true:=by
   have ht:=u2 hg (0) (0)
   rw [hfix_1_2,hfix_1_1] at ht
   exact ht
 have hs_10_1:ups6 (g 0 0) (g 0 1) 0 0 (g 2 0) (g 1 0)=true:=by
   have ht:=u3 hg (0) (0)
   rw [hfix_1_1,hfix_2_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_10_0,hs_10_1,Bool.and_self])
 have h:=a4 h hb 0 5
 have hs_11_0:ups6 (g 0 3) (g 0 4) (g 0 5) (g 1 5) (g 1 4) b1=true:=by
   have ht:=u2 hg (0) (3)
   rw [hfix_1_3] at ht
   exact ht
 have hs_11_1:ups6 (g 0 4) (g 0 5) (g 1 5) (g 2 5) b1 (g 1 4)=true:=by
   have ht:=u3 hg (0) (4)
   rw [hfix_2_4] at ht
   exact ht
 have h:=s1 h (by simp only [hs_11_0,hs_11_1,Bool.and_self])
 simp only [Bool.and_eq_true,beq_iff_eq] at h
 exact ⟨h.1.1,h.1.2,h.2⟩
lemma Arow0_rect_shift (b0 b1 b2:Fin 4) (h01:b0 ≠ b1) (h12:b1 ≠ b2)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 4,∀ j < 6,g i j < 4) (hg:GoodRect 4 6 g)
   (h31:g 3 1=b1.val) (h32:g 3 2=b1.val) (h33:g 3 3=b1.val)
   (h34:g 3 4=b2.val) (h35:g 3 5=b2.val)
   (h21:g 2 1=b0.val) (h22:g 2 2=b1.val) (h23_c:g 2 3=b1.val) (h24:g 2 4=b1.val)
   (h11:g 1 1=b0.val) (h12_c:g 1 2=b0.val) (h13:g 1 3=b1.val) :
   g 0 1=b0.val/\g 0 2=b0.val/\g 1 4=b1.val:=by
 have hb1_ne:(b1-b0).val ≠ 0:=fun h=>h01 (sub_eq_zero.mp (Fin.ext h)).symm
 have hb2_ne:(b2-b0).val ≠ (b1-b0).val:=fun h=>h12 (by
   have:=sub_left_inj.mp (Fin.ext h);exact this.symm)
 have hres:=Arow0_rect (b1:=(b1-b0).val) (b2:=(b2-b0).val)
   (b1-b0).isLt hb1_ne (b2-b0).isLt hb2_ne
   (g:=shiftK_fn (4-b0.val) g)
   (fun _ _ _ _=>Nat.mod_lt _ (by decide))
   (goodRect_shiftK (4-b0.val) hb hg)
   (by simp [shiftK_fn,h11])
   (by simp [shiftK_fn,h12_c])
   (by simp [shiftK_fn,h13,sub_val_eq])
   (by simp [shiftK_fn,h21])
   (by simp [shiftK_fn,h22,sub_val_eq])
   (by simp [shiftK_fn,h23_c,sub_val_eq])
   (by simp [shiftK_fn,h24,sub_val_eq])
   (by simp [shiftK_fn,h31,sub_val_eq])
   (by simp [shiftK_fn,h32,sub_val_eq])
   (by simp [shiftK_fn,h33,sub_val_eq])
   (by simp [shiftK_fn,h34,sub_val_eq])
   (by simp [shiftK_fn,h35,sub_val_eq])
 have hg01:g 0 1 < 4:=hb 0 (by omega) 1 (by omega)
 have hg02:g 0 2 < 4:=hb 0 (by omega) 2 (by omega)
 have hg14:g 1 4 < 4:=hb 1 (by omega) 4 (by omega)
 have hb0:b0.val < 4:=b0.isLt
 have hb1:b1.val < 4:=b1.isLt
 simp only [shiftK_fn] at hres
 refine ⟨by omega,by omega,?_⟩
 rcases hres with ⟨_,_,h14⟩
 have h14':(g 1 4+(4-b0.val)) % 4=(b1.val+(4-b0.val)) % 4:=by
   rw [h14,sub_val_eq]
 omega
def Acol64_kernel:Bool :=
 all3ne 0 fun b2 =>
 all3ne b2 fun b3 =>
 let p0_0:=0
 let p0_1:=0
 let p1_0:=0
 let p1_1:=0
 let p2_0:=0
 let p2_1:=b2
 let p2_2:=b2
 let p3_0:=b2
 let p3_1:=b2
 let p3_2:=b2
 let p4_0:=b2
 let p4_1:=b2
 let p4_2:=b3
 let p5_0:=b2
 let p5_1:=b3
 let p5_2:=b3
 if !(ups6 p2_0 p2_1 p2_2 p3_2 p3_1 p3_0 && ups6 p3_0 p3_1 p3_2 p4_2 p4_1 p4_0 && ups6 p4_0 p4_1 p4_2 p5_2 p5_1 p5_0 && ups6 p0_0 p0_1 p1_1 p2_1 p2_0 p1_0 && ups6 p1_0 p1_1 p2_1 p3_1 p3_0 p2_0 && ups6 p2_0 p2_1 p3_1 p4_1 p4_0 p3_0 && ups6 p2_1 p2_2 p3_2 p4_2 p4_1 p3_1 && ups6 p3_0 p3_1 p4_1 p5_1 p5_0 p4_0 && ups6 p3_1 p3_2 p4_2 p5_2 p5_1 p4_1) then true else
 all4 fun p5_3 =>
 all4 fun p4_3 =>
 if !(ups6 p4_1 p4_2 p4_3 p5_3 p5_2 p5_1) then true else
 all4 fun p3_3 =>
 if !(ups6 p3_1 p3_2 p3_3 p4_3 p4_2 p4_1 && ups6 p3_2 p3_3 p4_3 p5_3 p5_2 p4_2) then true else
 all4 fun p2_3 =>
 if !(ups6 p2_1 p2_2 p2_3 p3_3 p3_2 p3_1 && ups6 p2_2 p2_3 p3_3 p4_3 p4_2 p3_2) then true else
 all4 fun p1_2 =>
 if !(ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_1 p1_2 p2_2 p3_2 p3_1 p2_1) then true else
 all4 fun p1_3 =>
 if !(ups6 p1_1 p1_2 p1_3 p2_3 p2_2 p2_1 && ups6 p1_2 p1_3 p2_3 p3_3 p3_2 p2_2) then true else
 all4 fun p0_2 =>
 if !(ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1) then true else
 all4 fun p0_3 =>
 if !(ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2) then true else (p4_3 == b3) && (p5_3 == b3)
lemma Acol64_kernel_true:Acol64_kernel=true:=by decide
lemma Acol64_rect {b2 b3:ℕ} (hb2_lt:b2 < 4) (hb2_ne:b2 ≠ 0) (hb3_lt:b3 < 4) (hb3_ne:b3 ≠ b2)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 4,g i j < 4) (hg:GoodRect 6 4 g)
   (hfix_0_0:g 0 0=0)
   (hfix_0_1:g 0 1=0)
   (hfix_1_0:g 1 0=0)
   (hfix_1_1:g 1 1=0)
   (hfix_2_0:g 2 0=0)
   (hfix_2_1:g 2 1=b2)
   (hfix_2_2:g 2 2=b2)
   (hfix_3_0:g 3 0=b2)
   (hfix_3_1:g 3 1=b2)
   (hfix_3_2:g 3 2=b2)
   (hfix_4_0:g 4 0=b2)
   (hfix_4_1:g 4 1=b2)
   (hfix_4_2:g 4 2=b3)
   (hfix_5_0:g 5 0=b2)
   (hfix_5_1:g 5 1=b3)
   (hfix_5_2:g 5 2=b3) :
   g 4 3=b3/\g 5 3=b3:=by
 have h:=Acol64_kernel_true
 unfold Acol64_kernel at h
 dsimp only at h
 have h:=all3ne_elim h hb2_lt hb2_ne
 have h:=all3ne_elim h hb3_lt hb3_ne
 have hi_0:ups6 0 b2 b2 b2 b2 b2=true:=by
   have ht:=u2 hg (2) (0)
   rw [hfix_2_0,hfix_2_1,hfix_2_2,hfix_3_2,hfix_3_1,hfix_3_0] at ht
   exact ht
 have hi_1:ups6 b2 b2 b2 b3 b2 b2=true:=by
   have ht:=u2 hg (3) (0)
   rw [hfix_3_0,hfix_3_1,hfix_3_2,hfix_4_2,hfix_4_1,hfix_4_0] at ht
   exact ht
 have hi_2:ups6 b2 b2 b3 b3 b3 b2=true:=by
   have ht:=u2 hg (4) (0)
   rw [hfix_4_0,hfix_4_1,hfix_4_2,hfix_5_2,hfix_5_1,hfix_5_0] at ht
   exact ht
 have hi_3:ups6 0 0 0 b2 0 0=true:=by
   have ht:=u3 hg (0) (0)
   rw [hfix_0_0,hfix_0_1,hfix_1_1,hfix_2_1,hfix_2_0,hfix_1_0] at ht
   exact ht
 have hi_4:ups6 0 0 b2 b2 b2 0=true:=by
   have ht:=u3 hg (1) (0)
   rw [hfix_1_0,hfix_1_1,hfix_2_1,hfix_3_1,hfix_3_0,hfix_2_0] at ht
   exact ht
 have h:=s1 h (by simp only [hi_0,hi_1,hi_2,hi_3,hi_4,Bool.and_self])
 have h:=a4 h hb 5 3
 have h:=a4 h hb 4 3
 have hs_1_0:ups6 b2 b3 (g 4 3) (g 5 3) b3 b3=true:=by
   have ht:=u2 hg (4) (1)
   rw [hfix_4_1,hfix_4_2,hfix_5_2,hfix_5_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_1_0])
 have h:=a4 h hb 3 3
 have hs_2_0:ups6 b2 b2 (g 3 3) (g 4 3) b3 b2=true:=by
   have ht:=u2 hg (3) (1)
   rw [hfix_3_1,hfix_3_2,hfix_4_2,hfix_4_1] at ht
   exact ht
 have hs_2_1:ups6 b2 (g 3 3) (g 4 3) (g 5 3) b3 b3=true:=by
   have ht:=u3 hg (3) (2)
   rw [hfix_3_2,hfix_5_2,hfix_4_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_2_0,hs_2_1,Bool.and_self])
 have h:=a4 h hb 2 3
 have hs_3_0:ups6 b2 b2 (g 2 3) (g 3 3) b2 b2=true:=by
   have ht:=u2 hg (2) (1)
   rw [hfix_2_1,hfix_2_2,hfix_3_2,hfix_3_1] at ht
   exact ht
 have hs_3_1:ups6 b2 (g 2 3) (g 3 3) (g 4 3) b3 b2=true:=by
   have ht:=u3 hg (2) (2)
   rw [hfix_2_2,hfix_4_2,hfix_3_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_3_0,hs_3_1,Bool.and_self])
 have h:=a4 h hb 1 2
 have hs_4_0:ups6 0 0 (g 1 2) b2 b2 0=true:=by
   have ht:=u2 hg (1) (0)
   rw [hfix_1_0,hfix_1_1,hfix_2_2,hfix_2_1,hfix_2_0] at ht
   exact ht
 have hs_4_1:ups6 0 (g 1 2) b2 b2 b2 b2=true:=by
   have ht:=u3 hg (1) (1)
   rw [hfix_1_1,hfix_2_2,hfix_3_2,hfix_3_1,hfix_2_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_4_0,hs_4_1,Bool.and_self])
 have h:=a4 h hb 1 3
 have hs_5_0:ups6 0 (g 1 2) (g 1 3) (g 2 3) b2 b2=true:=by
   have ht:=u2 hg (1) (1)
   rw [hfix_1_1,hfix_2_2,hfix_2_1] at ht
   exact ht
 have hs_5_1:ups6 (g 1 2) (g 1 3) (g 2 3) (g 3 3) b2 b2=true:=by
   have ht:=u3 hg (1) (2)
   rw [hfix_3_2,hfix_2_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_5_0,hs_5_1,Bool.and_self])
 have h:=a4 h hb 0 2
 have hs_6_0:ups6 0 0 (g 0 2) (g 1 2) 0 0=true:=by
   have ht:=u2 hg (0) (0)
   rw [hfix_0_0,hfix_0_1,hfix_1_1,hfix_1_0] at ht
   exact ht
 have hs_6_1:ups6 0 (g 0 2) (g 1 2) b2 b2 0=true:=by
   have ht:=u3 hg (0) (1)
   rw [hfix_0_1,hfix_2_2,hfix_2_1,hfix_1_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_6_0,hs_6_1,Bool.and_self])
 have h:=a4 h hb 0 3
 have hs_7_0:ups6 0 (g 0 2) (g 0 3) (g 1 3) (g 1 2) 0=true:=by
   have ht:=u2 hg (0) (1)
   rw [hfix_0_1,hfix_1_1] at ht
   exact ht
 have hs_7_1:ups6 (g 0 2) (g 0 3) (g 1 3) (g 2 3) b2 (g 1 2)=true:=by
   have ht:=u3 hg (0) (2)
   rw [hfix_2_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_7_0,hs_7_1,Bool.and_self])
 simp only [Bool.and_eq_true,beq_iff_eq] at h
 exact h
lemma Acol64_rect_shift (b1 b2 b3:Fin 4) (h12:b1 ≠ b2) (h23:b2 ≠ b3)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 4,g i j < 4) (hg:GoodRect 6 4 g)
   (h00:g 0 0=b1.val) (h01:g 0 1=b1.val)
   (h10:g 1 0=b1.val) (h11:g 1 1=b1.val)
   (h20:g 2 0=b1.val) (h21:g 2 1=b2.val) (h22:g 2 2=b2.val)
   (h30:g 3 0=b2.val) (h31:g 3 1=b2.val) (h32:g 3 2=b2.val)
   (h40:g 4 0=b2.val) (h41:g 4 1=b2.val) (h42:g 4 2=b3.val)
   (h50:g 5 0=b2.val) (h51:g 5 1=b3.val) (h52:g 5 2=b3.val) :
   g 4 3=b3.val/\g 5 3=b3.val:=by
 have hb2_ne:(b2-b1).val ≠ 0:=fun h=>h12 (sub_eq_zero.mp (Fin.ext h)).symm
 have hb3_ne:(b3-b1).val ≠ (b2-b1).val:=fun h=>h23 (by
   have:=sub_left_inj.mp (Fin.ext h);exact this.symm)
 have hres:=Acol64_rect (b2:=(b2-b1).val) (b3:=(b3-b1).val)
   (b2-b1).isLt hb2_ne (b3-b1).isLt hb3_ne
   (g:=shiftK_fn (4-b1.val) g)
   (fun _ _ _ _=>Nat.mod_lt _ (by decide))
   (goodRect_shiftK (4-b1.val) hb hg)
   (by simp [shiftK_fn,h00])
   (by simp [shiftK_fn,h01])
   (by simp [shiftK_fn,h10])
   (by simp [shiftK_fn,h11])
   (by simp [shiftK_fn,h20])
   (by simp [shiftK_fn,h21,sub_val_eq])
   (by simp [shiftK_fn,h22,sub_val_eq])
   (by simp [shiftK_fn,h30,sub_val_eq])
   (by simp [shiftK_fn,h31,sub_val_eq])
   (by simp [shiftK_fn,h32,sub_val_eq])
   (by simp [shiftK_fn,h40,sub_val_eq])
   (by simp [shiftK_fn,h41,sub_val_eq])
   (by simp [shiftK_fn,h42,sub_val_eq])
   (by simp [shiftK_fn,h50,sub_val_eq])
   (by simp [shiftK_fn,h51,sub_val_eq])
   (by simp [shiftK_fn,h52,sub_val_eq])
 have hg43:g 4 3 < 4:=hb 4 (by omega) 3 (by omega)
 have hg53:g 5 3 < 4:=hb 5 (by omega) 3 (by omega)
 have hb1:b1.val < 4:=b1.isLt
 have hb3:b3.val < 4:=b3.isLt
 simp only [shiftK_fn] at hres
 have e43:(g 4 3+(4-b1.val)) % 4=(b3.val+(4-b1.val)) % 4:=by
   rw [hres.1,sub_val_eq]
 have e53:(g 5 3+(4-b1.val)) % 4=(b3.val+(4-b1.val)) % 4:=by
   rw [hres.2,sub_val_eq]
 exact ⟨by omega,by omega⟩
def Am755_kernel:Bool :=
 all3ne 0 fun b2 =>
 all3ne b2 fun b3 =>
 let p0_0:=0
 let p0_1:=0
 let p0_2:=0
 let p1_0:=0
 let p1_1:=0
 let p1_2:=b2
 let p1_3:=b2
 let p2_0:=0
 let p2_1:=b2
 let p2_2:=b2
 let p2_3:=b2
 let p3_1:=b2
 let p3_2:=b2
 let p3_3:=b3
 if !(ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_1 p1_2 p1_3 p2_3 p2_2 p2_1 && ups6 p2_1 p2_2 p2_3 p3_3 p3_2 p3_1 && ups6 p0_0 p0_1 p1_1 p2_1 p2_0 p1_0 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1 && ups6 p1_1 p1_2 p2_2 p3_2 p3_1 p2_1 && ups6 p1_2 p1_3 p2_3 p3_3 p3_2 p2_2) then true else
 all4 fun p0_3 =>
 if !(ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2) then true else
 all4 fun p0_4 =>
 all4 fun p1_4 =>
 if !(ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2) then true else
 all4 fun p2_4 =>
 if !(ups6 p1_2 p1_3 p1_4 p2_4 p2_3 p2_2 && ups6 p0_3 p0_4 p1_4 p2_4 p2_3 p1_3) then true else
 all4 fun p3_0 =>
 if !(ups6 p2_0 p2_1 p2_2 p3_2 p3_1 p3_0 && ups6 p1_0 p1_1 p2_1 p3_1 p3_0 p2_0) then true else
 all4 fun p3_4 =>
 if !(ups6 p2_2 p2_3 p2_4 p3_4 p3_3 p3_2 && ups6 p1_3 p1_4 p2_4 p3_4 p3_3 p2_3) then true else
 all4 fun p4_0 =>
 all4 fun p4_1 =>
 if !(ups6 p2_0 p2_1 p3_1 p4_1 p4_0 p3_0) then true else
 all4 fun p4_2 =>
 if !(ups6 p3_0 p3_1 p3_2 p4_2 p4_1 p4_0 && ups6 p2_1 p2_2 p3_2 p4_2 p4_1 p3_1) then true else
 all4 fun p4_3 =>
 if !(ups6 p3_1 p3_2 p3_3 p4_3 p4_2 p4_1 && ups6 p2_2 p2_3 p3_3 p4_3 p4_2 p3_2) then true else
 all4 fun p4_4 =>
 if !(ups6 p3_2 p3_3 p3_4 p4_4 p4_3 p4_2 && ups6 p2_3 p2_4 p3_4 p4_4 p4_3 p3_3) then true else (p3_4 == b3) && (p4_3 == b3) && (p4_4 == b3)
lemma Am755_kernel_true:Am755_kernel=true:=by decide
lemma Am755_rect {b2 b3:ℕ} (hb2_lt:b2 < 4) (hb2_ne:b2 ≠ 0) (hb3_lt:b3 < 4) (hb3_ne:b3 ≠ b2)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 5,∀ j < 5,g i j < 4) (hg:GoodRect 5 5 g)
   (hfix_0_0:g 0 0=0)
   (hfix_0_1:g 0 1=0)
   (hfix_0_2:g 0 2=0)
   (hfix_1_0:g 1 0=0)
   (hfix_1_1:g 1 1=0)
   (hfix_1_2:g 1 2=b2)
   (hfix_1_3:g 1 3=b2)
   (hfix_2_0:g 2 0=0)
   (hfix_2_1:g 2 1=b2)
   (hfix_2_2:g 2 2=b2)
   (hfix_2_3:g 2 3=b2)
   (hfix_3_1:g 3 1=b2)
   (hfix_3_2:g 3 2=b2)
   (hfix_3_3:g 3 3=b3) :
   g 3 4=b3/\g 4 3=b3/\g 4 4=b3:=by
 have h:=Am755_kernel_true
 unfold Am755_kernel at h
 dsimp only at h
 have h:=all3ne_elim h hb2_lt hb2_ne
 have h:=all3ne_elim h hb3_lt hb3_ne
 have hi_0:ups6 0 0 0 b2 0 0=true:=by
   have ht:=u2 hg (0) (0)
   rw [hfix_0_0,hfix_0_1,hfix_0_2,hfix_1_2,hfix_1_1,hfix_1_0] at ht
   exact ht
 have hi_1:ups6 0 0 b2 b2 b2 0=true:=by
   have ht:=u2 hg (1) (0)
   rw [hfix_1_0,hfix_1_1,hfix_1_2,hfix_2_2,hfix_2_1,hfix_2_0] at ht
   exact ht
 have hi_2:ups6 0 b2 b2 b2 b2 b2=true:=by
   have ht:=u2 hg (1) (1)
   rw [hfix_1_1,hfix_1_2,hfix_1_3,hfix_2_3,hfix_2_2,hfix_2_1] at ht
   exact ht
 have hi_3:ups6 b2 b2 b2 b3 b2 b2=true:=by
   have ht:=u2 hg (2) (1)
   rw [hfix_2_1,hfix_2_2,hfix_2_3,hfix_3_3,hfix_3_2,hfix_3_1] at ht
   exact ht
 have h:=s1 h (by simp only [hi_0,hi_1,hi_2,hi_3,Bool.and_self])
 have h:=a4 h hb 0 3
 have hs_0_0:ups6 0 0 (g 0 3) b2 b2 0=true:=by
   have ht:=u2 hg (0) (1)
   rw [hfix_0_1,hfix_0_2,hfix_1_3,hfix_1_2,hfix_1_1] at ht
   exact ht
 have hs_0_1:ups6 0 (g 0 3) b2 b2 b2 b2=true:=by
   have ht:=u3 hg (0) (2)
   rw [hfix_0_2,hfix_1_3,hfix_2_3,hfix_2_2,hfix_1_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_0_0,hs_0_1,Bool.and_self])
 have h:=a4 h hb 0 4
 have h:=a4 h hb 1 4
 have hs_2_0:ups6 0 (g 0 3) (g 0 4) (g 1 4) b2 b2=true:=by
   have ht:=u2 hg (0) (2)
   rw [hfix_0_2,hfix_1_3,hfix_1_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_2_0])
 have h:=a4 h hb 2 4
 have hs_3_0:ups6 b2 b2 (g 1 4) (g 2 4) b2 b2=true:=by
   have ht:=u2 hg (1) (2)
   rw [hfix_1_2,hfix_1_3,hfix_2_3,hfix_2_2] at ht
   exact ht
 have hs_3_1:ups6 (g 0 3) (g 0 4) (g 1 4) (g 2 4) b2 b2=true:=by
   have ht:=u3 hg (0) (3)
   rw [hfix_2_3,hfix_1_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_3_0,hs_3_1,Bool.and_self])
 have h:=a4 h hb 3 0
 have hs_4_0:ups6 0 b2 b2 b2 b2 (g 3 0)=true:=by
   have ht:=u2 hg (2) (0)
   rw [hfix_2_0,hfix_2_1,hfix_2_2,hfix_3_2,hfix_3_1] at ht
   exact ht
 have hs_4_1:ups6 0 0 b2 b2 (g 3 0) 0=true:=by
   have ht:=u3 hg (1) (0)
   rw [hfix_1_0,hfix_1_1,hfix_2_1,hfix_3_1,hfix_2_0] at ht
   exact ht
 have h:=s1 h (by simp only [hs_4_0,hs_4_1,Bool.and_self])
 have h:=a4 h hb 3 4
 have hs_5_0:ups6 b2 b2 (g 2 4) (g 3 4) b3 b2=true:=by
   have ht:=u2 hg (2) (2)
   rw [hfix_2_2,hfix_2_3,hfix_3_3,hfix_3_2] at ht
   exact ht
 have hs_5_1:ups6 b2 (g 1 4) (g 2 4) (g 3 4) b3 b2=true:=by
   have ht:=u3 hg (1) (3)
   rw [hfix_1_3,hfix_3_3,hfix_2_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_5_0,hs_5_1,Bool.and_self])
 have h:=a4 h hb 4 0
 have h:=a4 h hb 4 1
 have hs_7_0:ups6 0 b2 b2 (g 4 1) (g 4 0) (g 3 0)=true:=by
   have ht:=u3 hg (2) (0)
   rw [hfix_2_0,hfix_2_1,hfix_3_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_7_0])
 have h:=a4 h hb 4 2
 have hs_8_0:ups6 (g 3 0) b2 b2 (g 4 2) (g 4 1) (g 4 0)=true:=by
   have ht:=u2 hg (3) (0)
   rw [hfix_3_1,hfix_3_2] at ht
   exact ht
 have hs_8_1:ups6 b2 b2 b2 (g 4 2) (g 4 1) b2=true:=by
   have ht:=u3 hg (2) (1)
   rw [hfix_2_1,hfix_2_2,hfix_3_2,hfix_3_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_8_0,hs_8_1,Bool.and_self])
 have h:=a4 h hb 4 3
 have hs_9_0:ups6 b2 b2 b3 (g 4 3) (g 4 2) (g 4 1)=true:=by
   have ht:=u2 hg (3) (1)
   rw [hfix_3_1,hfix_3_2,hfix_3_3] at ht
   exact ht
 have hs_9_1:ups6 b2 b2 b3 (g 4 3) (g 4 2) b2=true:=by
   have ht:=u3 hg (2) (2)
   rw [hfix_2_2,hfix_2_3,hfix_3_3,hfix_3_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_9_0,hs_9_1,Bool.and_self])
 have h:=a4 h hb 4 4
 have hs_10_0:ups6 b2 b3 (g 3 4) (g 4 4) (g 4 3) (g 4 2)=true:=by
   have ht:=u2 hg (3) (2)
   rw [hfix_3_2,hfix_3_3] at ht
   exact ht
 have hs_10_1:ups6 b2 (g 2 4) (g 3 4) (g 4 4) (g 4 3) b3=true:=by
   have ht:=u3 hg (2) (3)
   rw [hfix_2_3,hfix_3_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_10_0,hs_10_1,Bool.and_self])
 simp only [Bool.and_eq_true,beq_iff_eq] at h
 exact ⟨h.1.1,h.1.2,h.2⟩
lemma Am755_rect_shift (b1 b2 b3:Fin 4) (h12:b1 ≠ b2) (h23:b2 ≠ b3)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 5,∀ j < 5,g i j < 4) (hg:GoodRect 5 5 g)
   (h00:g 0 0=b1.val) (h01:g 0 1=b1.val) (h02:g 0 2=b1.val)
   (h10:g 1 0=b1.val) (h11:g 1 1=b1.val) (h12_c:g 1 2=b2.val) (h13:g 1 3=b2.val)
   (h20:g 2 0=b1.val) (h21:g 2 1=b2.val) (h22:g 2 2=b2.val) (h23_c:g 2 3=b2.val)
   (h31:g 3 1=b2.val) (h32:g 3 2=b2.val) (h33:g 3 3=b3.val) :
   g 3 4=b3.val/\g 4 3=b3.val/\g 4 4=b3.val:=by
 have hb2_ne:(b2-b1).val ≠ 0:=fun h=>h12 (sub_eq_zero.mp (Fin.ext h)).symm
 have hb3_ne:(b3-b1).val ≠ (b2-b1).val:=fun h=>h23 (by
   have:=sub_left_inj.mp (Fin.ext h);exact this.symm)
 have hres:=Am755_rect (b2:=(b2-b1).val) (b3:=(b3-b1).val)
   (b2-b1).isLt hb2_ne (b3-b1).isLt hb3_ne
   (g:=shiftK_fn (4-b1.val) g)
   (fun _ _ _ _=>Nat.mod_lt _ (by decide))
   (goodRect_shiftK (4-b1.val) hb hg)
   (by simp [shiftK_fn,h00])
   (by simp [shiftK_fn,h01])
   (by simp [shiftK_fn,h02])
   (by simp [shiftK_fn,h10])
   (by simp [shiftK_fn,h11])
   (by simp [shiftK_fn,h12_c,sub_val_eq])
   (by simp [shiftK_fn,h13,sub_val_eq])
   (by simp [shiftK_fn,h20])
   (by simp [shiftK_fn,h21,sub_val_eq])
   (by simp [shiftK_fn,h22,sub_val_eq])
   (by simp [shiftK_fn,h23_c,sub_val_eq])
   (by simp [shiftK_fn,h31,sub_val_eq])
   (by simp [shiftK_fn,h32,sub_val_eq])
   (by simp [shiftK_fn,h33,sub_val_eq])
 have hg34:g 3 4 < 4:=hb 3 (by omega) 4 (by omega)
 have hg43:g 4 3 < 4:=hb 4 (by omega) 3 (by omega)
 have hg44:g 4 4 < 4:=hb 4 (by omega) 4 (by omega)
 have hb1:b1.val < 4:=b1.isLt
 have hb3:b3.val < 4:=b3.isLt
 simp only [shiftK_fn] at hres
 have e34:(g 3 4+(4-b1.val)) % 4=(b3.val+(4-b1.val)) % 4:=by
   rw [hres.1,sub_val_eq]
 have e43:(g 4 3+(4-b1.val)) % 4=(b3.val+(4-b1.val)) % 4:=by
   rw [hres.2.1,sub_val_eq]
 have e44:(g 4 4+(4-b1.val)) % 4=(b3.val+(4-b1.val)) % 4:=by
   rw [hres.2.2,sub_val_eq]
 exact ⟨by omega,by omega,by omega⟩
abbrev FreeB8:=Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4
abbrev FreeA10:=Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4
def bandVal0 (b1 b2 b3 s:ℕ):ℕ :=
 if s ≤ 2 then b1 else if s ≤ 5 then b2 else b3
def bandVal1 (b0 b1 b2 b3 s:ℕ):ℕ :=
 if s ≤ 2 then b0 else if s ≤ 5 then b1 else if s ≤ 8 then b2 else b3
lemma bandVal0_ups : ∀ b1 b2 b3:Fin 4,b1 ≠ b2->b2 ≠ b3 -> ∀ s:Fin 6,
   ups6 (bandVal0 b1.val b2.val b3.val s.val)
        (bandVal0 b1.val b2.val b3.val (s.val+1))
        (bandVal0 b1.val b2.val b3.val (s.val+2))
        (bandVal0 b1.val b2.val b3.val (s.val+3))
        (bandVal0 b1.val b2.val b3.val (s.val+2))
        (bandVal0 b1.val b2.val b3.val (s.val+1))=true:=by
 decide
lemma bandVal1_ups : ∀ b0 b1 b2 b3:Fin 4,b0 ≠ b1->b1 ≠ b2->b2 ≠ b3 -> ∀ s:Fin 9,
   ups6 (bandVal1 b0.val b1.val b2.val b3.val s.val)
        (bandVal1 b0.val b1.val b2.val b3.val (s.val+1))
        (bandVal1 b0.val b1.val b2.val b3.val (s.val+2))
        (bandVal1 b0.val b1.val b2.val b3.val (s.val+3))
        (bandVal1 b0.val b1.val b2.val b3.val (s.val+2))
        (bandVal1 b0.val b1.val b2.val b3.val (s.val+1))=true:=by
 decide
def NB_fast (b2 b3:ℕ):ℕ :=
 let p0_0:=0
 let p0_1:=0
 let p1_0:=0
 let p1_1:=0
 let p2_0:=0
 let p2_1:=b2
 let p2_2:=b2
 let p3_1:=b2
 let p3_2:=b2
 let p3_3:=b3
 let p3_4:=b3
 let p4_2:=b3
 let p4_3:=b3
 let p4_4:=b3
 sum4 fun p2_3 =>
 if !(ups6 p2_1 p2_2 p2_3 p3_3 p3_2 p3_1 && ups6 p2_2 p2_3 p3_3 p4_3 p4_2 p3_2) then 0 else
 sum4 fun p2_4 =>
 if !(ups6 p2_2 p2_3 p2_4 p3_4 p3_3 p3_2 && ups6 p2_3 p2_4 p3_4 p4_4 p4_3 p3_3) then 0 else
 sum4 fun p1_2 =>
 if !(ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_1 p1_2 p2_2 p3_2 p3_1 p2_1) then 0 else
 sum4 fun p1_3 =>
 if !(ups6 p1_1 p1_2 p1_3 p2_3 p2_2 p2_1 && ups6 p1_2 p1_3 p2_3 p3_3 p3_2 p2_2) then 0 else
 sum4 fun p1_4 =>
 if !(ups6 p1_2 p1_3 p1_4 p2_4 p2_3 p2_2 && ups6 p1_3 p1_4 p2_4 p3_4 p3_3 p2_3) then 0 else
 sum4 fun p0_2 =>
 if !(ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1) then 0 else
 sum4 fun p0_3 =>
 if !(ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2) then 0 else
 sum4 fun p0_4 =>
 if ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2 && ups6 p0_3 p0_4 p1_4 p2_4 p2_3 p1_3 then 1 else 0
def TRB_pred (b2:ℕ) (b3:ℕ) (p2_3:ℕ) (p2_4:ℕ) (p1_2:ℕ) (p1_3:ℕ) (p1_4:ℕ) (p0_2:ℕ) (p0_3:ℕ) (p0_4:ℕ):Bool :=
 ups6 b2 b2 p2_3 b3 b2 b2 &&
 ups6 b2 p2_3 b3 b3 b3 b2 &&
 ups6 b2 p2_3 p2_4 b3 b3 b2 &&
 ups6 p2_3 p2_4 b3 b3 b3 b3 &&
 ups6 0 0 p1_2 b2 b2 0 &&
 ups6 0 p1_2 b2 b2 b2 b2 &&
 ups6 0 p1_2 p1_3 p2_3 b2 b2 &&
 ups6 p1_2 p1_3 p2_3 b3 b2 b2 &&
 ups6 p1_2 p1_3 p1_4 p2_4 p2_3 b2 &&
 ups6 p1_3 p1_4 p2_4 b3 b3 p2_3 &&
 ups6 0 0 p0_2 p1_2 0 0 &&
 ups6 0 p0_2 p1_2 b2 b2 0 &&
 ups6 0 p0_2 p0_3 p1_3 p1_2 0 &&
 ups6 p0_2 p0_3 p1_3 p2_3 b2 p1_2 &&
 ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2 &&
 ups6 p0_3 p0_4 p1_4 p2_4 p2_3 p1_3
lemma NB_fast_eq_sum (b2 b3:ℕ) :
   NB_fast b2 b3 = ∑ p2_3:Fin 4,∑ p2_4:Fin 4,∑ p1_2:Fin 4,∑ p1_3:Fin 4,∑ p1_4:Fin 4,∑ p0_2:Fin 4,∑ p0_3:Fin 4,∑ p0_4:Fin 4,
     if TRB_pred b2 b3 p2_3.val p2_4.val p1_2.val p1_3.val p1_4.val p0_2.val p0_3.val p0_4.val then 1 else 0:=by
 unfold NB_fast TRB_pred
 simp only [if_not_sum4,if_not_one,Bool.and_assoc]
 simp only [sum4_eq_sum]
lemma TRB_pred_card (b2 b3:ℕ) :
   Fintype.card { x:FreeB8 // TRB_pred b2 b3 x.1.val x.2.1.val x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.1.val x.2.2.2.2.2.1.val x.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.val=true } =
     NB_fast b2 b3:=by
 rw [Fintype.card_subtype,Finset.card_filter]
 have hsum:(∑ x:FreeB8,if TRB_pred b2 b3 x.1.val x.2.1.val x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.1.val x.2.2.2.2.2.1.val x.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.val=true then 1 else 0) =
     ∑ p2_3:Fin 4,∑ p2_4:Fin 4,∑ p1_2:Fin 4,∑ p1_3:Fin 4,∑ p1_4:Fin 4,∑ p0_2:Fin 4,∑ p0_3:Fin 4,∑ p0_4:Fin 4,if TRB_pred b2 b3 p2_3.val p2_4.val p1_2.val p1_3.val p1_4.val p0_2.val p0_3.val p0_4.val then 1 else 0:=by
   simp only [Fintype.sum_prod_type]
 rw [hsum,← NB_fast_eq_sum]
def NA_fast (b1 b2 b3:ℕ):ℕ :=
 let p0_0:=0
 let p0_1:=0
 let p1_0:=0
 let p1_1:=0
 let p1_2:=b1
 let p1_3:=b1
 let p2_1:=b1
 let p2_2:=b1
 let p2_3:=b1
 let p3_2:=b1
 let p3_3:=b2
 let p3_4:=b2
 let p4_3:=b2
 let p4_4:=b2
 let p5_3:=b2
 let p5_4:=b3
 let p5_5:=b3
 let p6_4:=b3
 let p6_5:=b3
 sum4 fun p4_5 =>
 if !(ups6 p4_3 p4_4 p4_5 p5_5 p5_4 p5_3 && ups6 p4_4 p4_5 p5_5 p6_5 p6_4 p5_4) then 0 else
 sum4 fun p3_5 =>
 if !(ups6 p3_3 p3_4 p3_5 p4_5 p4_4 p4_3 && ups6 p3_4 p3_5 p4_5 p5_5 p5_4 p4_4) then 0 else
 sum4 fun p2_4 =>
 if !(ups6 p2_2 p2_3 p2_4 p3_4 p3_3 p3_2 && ups6 p2_3 p2_4 p3_4 p4_4 p4_3 p3_3) then 0 else
 sum4 fun p2_5 =>
 if !(ups6 p2_3 p2_4 p2_5 p3_5 p3_4 p3_3 && ups6 p2_4 p2_5 p3_5 p4_5 p4_4 p3_4) then 0 else
 sum4 fun p1_4 =>
 if !(ups6 p1_2 p1_3 p1_4 p2_4 p2_3 p2_2 && ups6 p1_3 p1_4 p2_4 p3_4 p3_3 p2_3) then 0 else
 sum4 fun p1_5 =>
 if !(ups6 p1_3 p1_4 p1_5 p2_5 p2_4 p2_3 && ups6 p1_4 p1_5 p2_5 p3_5 p3_4 p2_4) then 0 else
 sum4 fun p0_2 =>
 if !(ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1) then 0 else
 sum4 fun p0_3 =>
 if !(ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2) then 0 else
 sum4 fun p0_4 =>
 if !(ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2 && ups6 p0_3 p0_4 p1_4 p2_4 p2_3 p1_3) then 0 else
 sum4 fun p0_5 =>
 if ups6 p0_3 p0_4 p0_5 p1_5 p1_4 p1_3 && ups6 p0_4 p0_5 p1_5 p2_5 p2_4 p1_4 then 1 else 0
def TRA_pred (b1:ℕ) (b2:ℕ) (b3:ℕ) (p4_5:ℕ) (p3_5:ℕ) (p2_4:ℕ) (p2_5:ℕ) (p1_4:ℕ) (p1_5:ℕ) (p0_2:ℕ) (p0_3:ℕ) (p0_4:ℕ) (p0_5:ℕ):Bool :=
 ups6 b2 b2 p4_5 b3 b3 b2 &&
 ups6 b2 p4_5 b3 b3 b3 b3 &&
 ups6 b2 b2 p3_5 p4_5 b2 b2 &&
 ups6 b2 p3_5 p4_5 b3 b3 b2 &&
 ups6 b1 b1 p2_4 b2 b2 b1 &&
 ups6 b1 p2_4 b2 b2 b2 b2 &&
 ups6 b1 p2_4 p2_5 p3_5 b2 b2 &&
 ups6 p2_4 p2_5 p3_5 p4_5 b2 b2 &&
 ups6 b1 b1 p1_4 p2_4 b1 b1 &&
 ups6 b1 p1_4 p2_4 b2 b2 b1 &&
 ups6 b1 p1_4 p1_5 p2_5 p2_4 b1 &&
 ups6 p1_4 p1_5 p2_5 p3_5 b2 p2_4 &&
 ups6 0 0 p0_2 b1 0 0 &&
 ups6 0 p0_2 b1 b1 b1 0 &&
 ups6 0 p0_2 p0_3 b1 b1 0 &&
 ups6 p0_2 p0_3 b1 b1 b1 b1 &&
 ups6 p0_2 p0_3 p0_4 p1_4 b1 b1 &&
 ups6 p0_3 p0_4 p1_4 p2_4 b1 b1 &&
 ups6 p0_3 p0_4 p0_5 p1_5 p1_4 b1 &&
 ups6 p0_4 p0_5 p1_5 p2_5 p2_4 p1_4
lemma NA_fast_eq_sum (b1 b2 b3:ℕ) :
   NA_fast b1 b2 b3 = ∑ p4_5:Fin 4,∑ p3_5:Fin 4,∑ p2_4:Fin 4,∑ p2_5:Fin 4,∑ p1_4:Fin 4,∑ p1_5:Fin 4,∑ p0_2:Fin 4,∑ p0_3:Fin 4,∑ p0_4:Fin 4,∑ p0_5:Fin 4,
     if TRA_pred b1 b2 b3 p4_5.val p3_5.val p2_4.val p2_5.val p1_4.val p1_5.val p0_2.val p0_3.val p0_4.val p0_5.val then 1 else 0:=by
 unfold NA_fast TRA_pred
 simp only [if_not_sum4,if_not_one,Bool.and_assoc]
 simp only [sum4_eq_sum]
lemma TRA_pred_card (b1 b2 b3:ℕ) :
   Fintype.card { x:FreeA10 // TRA_pred b1 b2 b3 x.1.val x.2.1.val x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.1.val x.2.2.2.2.2.1.val x.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.2.2.val=true } =
     NA_fast b1 b2 b3:=by
 rw [Fintype.card_subtype,Finset.card_filter]
 have hsum:(∑ x:FreeA10,if TRA_pred b1 b2 b3 x.1.val x.2.1.val x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.1.val x.2.2.2.2.2.1.val x.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.2.2.val=true then 1 else 0) =
     ∑ p4_5:Fin 4,∑ p3_5:Fin 4,∑ p2_4:Fin 4,∑ p2_5:Fin 4,∑ p1_4:Fin 4,∑ p1_5:Fin 4,∑ p0_2:Fin 4,∑ p0_3:Fin 4,∑ p0_4:Fin 4,∑ p0_5:Fin 4,if TRA_pred b1 b2 b3 p4_5.val p3_5.val p2_4.val p2_5.val p1_4.val p1_5.val p0_2.val p0_3.val p0_4.val p0_5.val then 1 else 0:=by
   simp only [Fintype.sum_prod_type]
 rw [hsum,← NA_fast_eq_sum]
lemma TRB_to_pred (b1:Fin 4) (b2:Fin 4) (b3:Fin 4) (p:FreeB8) {g:ℕ->ℕ->ℕ}
   (hb : ∀ i < 5,∀ j < 5,g i j < 4) (hg:GoodRect 5 5 g)
   (hfix_0_0:g 0 0=(b1).val) (hfix_0_1:g 0 1=(b1).val) (hfix_1_0:g 1 0=(b1).val) (hfix_1_1:g 1 1=(b1).val) (hfix_2_0:g 2 0=(b1).val) (hfix_2_1:g 2 1=(b2).val) (hfix_2_2:g 2 2=(b2).val) (hfix_3_1:g 3 1=(b2).val) (hfix_3_2:g 3 2=(b2).val) (hfix_3_3:g 3 3=(b3).val) (hfix_3_4:g 3 4=(b3).val) (hfix_4_2:g 4 2=(b3).val) (hfix_4_3:g 4 3=(b3).val) (hfix_4_4:g 4 4=(b3).val) (hfree_2_3:g 2 3=(p.1).val) (hfree_2_4:g 2 4=(p.2.1).val) (hfree_1_2:g 1 2=(p.2.2.1).val) (hfree_1_3:g 1 3=(p.2.2.2.1).val) (hfree_1_4:g 1 4=(p.2.2.2.2.1).val) (hfree_0_2:g 0 2=(p.2.2.2.2.2.1).val) (hfree_0_3:g 0 3=(p.2.2.2.2.2.2.1).val) (hfree_0_4:g 0 4=(p.2.2.2.2.2.2.2).val) :
   TRB_pred (b2-b1).val (b3-b1).val (p.1-b1).val (p.2.1-b1).val (p.2.2.1-b1).val (p.2.2.2.1-b1).val (p.2.2.2.2.1-b1).val (p.2.2.2.2.2.1-b1).val (p.2.2.2.2.2.2.1-b1).val (p.2.2.2.2.2.2.2-b1).val=true:=by
 have hsg:=goodRect_shiftK (4-b1.val) hb hg
 simp only [TRB_pred,Bool.and_eq_true]
 have hc_0:=hsg.ups23 (i:=2) (j:=1) (by omega) (by omega);simp only [shiftK_fn,hfix_2_1,hfix_2_2,hfree_2_3,hfix_3_3,hfix_3_2,hfix_3_1,sub_val_eq] at hc_0;try simp only [sub_self,Fin.val_zero] at hc_0
 have hc_1:=hsg.ups32 (i:=2) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfix_2_2,hfree_2_3,hfix_3_3,hfix_4_3,hfix_4_2,hfix_3_2,sub_val_eq] at hc_1;try simp only [sub_self,Fin.val_zero] at hc_1
 have hc_2:=hsg.ups23 (i:=2) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfix_2_2,hfree_2_3,hfree_2_4,hfix_3_4,hfix_3_3,hfix_3_2,sub_val_eq] at hc_2;try simp only [sub_self,Fin.val_zero] at hc_2
 have hc_3:=hsg.ups32 (i:=2) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfree_2_3,hfree_2_4,hfix_3_4,hfix_4_4,hfix_4_3,hfix_3_3,sub_val_eq] at hc_3;try simp only [sub_self,Fin.val_zero] at hc_3
 have hc_4:=hsg.ups23 (i:=1) (j:=0) (by omega) (by omega);simp only [shiftK_fn,hfix_1_0,hfix_1_1,hfree_1_2,hfix_2_2,hfix_2_1,hfix_2_0,sub_val_eq] at hc_4;try simp only [sub_self,Fin.val_zero] at hc_4
 have hc_5:=hsg.ups32 (i:=1) (j:=1) (by omega) (by omega);simp only [shiftK_fn,hfix_1_1,hfree_1_2,hfix_2_2,hfix_3_2,hfix_3_1,hfix_2_1,sub_val_eq] at hc_5;try simp only [sub_self,Fin.val_zero] at hc_5
 have hc_6:=hsg.ups23 (i:=1) (j:=1) (by omega) (by omega);simp only [shiftK_fn,hfix_1_1,hfree_1_2,hfree_1_3,hfree_2_3,hfix_2_2,hfix_2_1,sub_val_eq] at hc_6;try simp only [sub_self,Fin.val_zero] at hc_6
 have hc_7:=hsg.ups32 (i:=1) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfree_1_2,hfree_1_3,hfree_2_3,hfix_3_3,hfix_3_2,hfix_2_2,sub_val_eq] at hc_7;try simp only [sub_self,Fin.val_zero] at hc_7
 have hc_8:=hsg.ups23 (i:=1) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfree_1_2,hfree_1_3,hfree_1_4,hfree_2_4,hfree_2_3,hfix_2_2,sub_val_eq] at hc_8;try simp only [sub_self,Fin.val_zero] at hc_8
 have hc_9:=hsg.ups32 (i:=1) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfree_1_3,hfree_1_4,hfree_2_4,hfix_3_4,hfix_3_3,hfree_2_3,sub_val_eq] at hc_9;try simp only [sub_self,Fin.val_zero] at hc_9
 have hc_10:=hsg.ups23 (i:=0) (j:=0) (by omega) (by omega);simp only [shiftK_fn,hfix_0_0,hfix_0_1,hfree_0_2,hfree_1_2,hfix_1_1,hfix_1_0,sub_val_eq] at hc_10;try simp only [sub_self,Fin.val_zero] at hc_10
 have hc_11:=hsg.ups32 (i:=0) (j:=1) (by omega) (by omega);simp only [shiftK_fn,hfix_0_1,hfree_0_2,hfree_1_2,hfix_2_2,hfix_2_1,hfix_1_1,sub_val_eq] at hc_11;try simp only [sub_self,Fin.val_zero] at hc_11
 have hc_12:=hsg.ups23 (i:=0) (j:=1) (by omega) (by omega);simp only [shiftK_fn,hfix_0_1,hfree_0_2,hfree_0_3,hfree_1_3,hfree_1_2,hfix_1_1,sub_val_eq] at hc_12;try simp only [sub_self,Fin.val_zero] at hc_12
 have hc_13:=hsg.ups32 (i:=0) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfree_0_2,hfree_0_3,hfree_1_3,hfree_2_3,hfix_2_2,hfree_1_2,sub_val_eq] at hc_13;try simp only [sub_self,Fin.val_zero] at hc_13
 have hc_14:=hsg.ups23 (i:=0) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfree_0_2,hfree_0_3,hfree_0_4,hfree_1_4,hfree_1_3,hfree_1_2,sub_val_eq] at hc_14;try simp only [sub_self,Fin.val_zero] at hc_14
 have hc_15:=hsg.ups32 (i:=0) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfree_0_3,hfree_0_4,hfree_1_4,hfree_2_4,hfree_2_3,hfree_1_3,sub_val_eq] at hc_15;try simp only [sub_self,Fin.val_zero] at hc_15
 exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc_0,hc_1⟩,hc_2⟩,hc_3⟩,hc_4⟩,hc_5⟩,hc_6⟩,hc_7⟩,hc_8⟩,hc_9⟩,hc_10⟩,hc_11⟩,hc_12⟩,hc_13⟩,hc_14⟩,hc_15⟩
lemma TRB_of_pred (b1:Fin 4) (b2:Fin 4) (b3:Fin 4) (p:FreeB8) {g:ℕ->ℕ->ℕ}
   (hpred:TRB_pred (b2-b1).val (b3-b1).val (p.1-b1).val (p.2.1-b1).val (p.2.2.1-b1).val (p.2.2.2.1-b1).val (p.2.2.2.2.1-b1).val (p.2.2.2.2.2.1-b1).val (p.2.2.2.2.2.2.1-b1).val (p.2.2.2.2.2.2.2-b1).val=true)
   (hband_23 : ∀ s,s ≤ 5->ups6 (bandVal0 b1.val b2.val b3.val s) (bandVal0 b1.val b2.val b3.val (s+1)) (bandVal0 b1.val b2.val b3.val (s+2)) (bandVal0 b1.val b2.val b3.val (s+3)) (bandVal0 b1.val b2.val b3.val (s+2)) (bandVal0 b1.val b2.val b3.val (s+1))=true)
   (hband_32 : ∀ s,s ≤ 5->ups6 (bandVal0 b1.val b2.val b3.val s) (bandVal0 b1.val b2.val b3.val (s+1)) (bandVal0 b1.val b2.val b3.val (s+2)) (bandVal0 b1.val b2.val b3.val (s+3)) (bandVal0 b1.val b2.val b3.val (s+2)) (bandVal0 b1.val b2.val b3.val (s+1))=true)
   (hfix_0_0:g 0 0=(b1).val) (hfix_0_1:g 0 1=(b1).val) (hfix_1_0:g 1 0=(b1).val) (hfix_1_1:g 1 1=(b1).val) (hfix_2_0:g 2 0=(b1).val) (hfix_2_1:g 2 1=(b2).val) (hfix_2_2:g 2 2=(b2).val) (hfix_3_0:g 3 0=(b2).val) (hfix_3_1:g 3 1=(b2).val) (hfix_3_2:g 3 2=(b2).val) (hfix_3_3:g 3 3=(b3).val) (hfix_3_4:g 3 4=(b3).val) (hfix_4_0:g 4 0=(b2).val) (hfix_4_1:g 4 1=(b2).val) (hfix_4_2:g 4 2=(b3).val) (hfix_4_3:g 4 3=(b3).val) (hfix_4_4:g 4 4=(b3).val) (hfree_2_3:g 2 3=(p.1).val) (hfree_2_4:g 2 4=(p.2.1).val) (hfree_1_2:g 1 2=(p.2.2.1).val) (hfree_1_3:g 1 3=(p.2.2.2.1).val) (hfree_1_4:g 1 4=(p.2.2.2.2.1).val) (hfree_0_2:g 0 2=(p.2.2.2.2.2.1).val) (hfree_0_3:g 0 3=(p.2.2.2.2.2.2.1).val) (hfree_0_4:g 0 4=(p.2.2.2.2.2.2.2).val) :
   GoodRect 5 5 g:=by
 simp only [TRB_pred,Bool.and_eq_true] at hpred
 rcases hpred with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc_0,hc_1⟩,hc_2⟩,hc_3⟩,hc_4⟩,hc_5⟩,hc_6⟩,hc_7⟩,hc_8⟩,hc_9⟩,hc_10⟩,hc_11⟩,hc_12⟩,hc_13⟩,hc_14⟩,hc_15⟩
 constructor
 · intro i j hi hj
   have hi':i=0\/i=1\/i=2\/i=3:=by omega
   have hj':j=0\/j=1\/j=2:=by omega
   rcases hi' with rfl|rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl
   · rw [hfix_0_0,hfix_0_1,hfree_0_2,hfree_1_2,hfix_1_1,hfix_1_0];exact ups_unshiftK b1 (b1) (b1) p.2.2.2.2.2.1 p.2.2.1 (b1) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_10)
   · rw [hfix_0_1,hfree_0_2,hfree_0_3,hfree_1_3,hfree_1_2,hfix_1_1];exact ups_unshiftK b1 (b1) p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.1 p.2.2.1 (b1) (by simpa only [sub_self,Fin.val_zero] using hc_12)
   · rw [hfree_0_2,hfree_0_3,hfree_0_4,hfree_1_4,hfree_1_3,hfree_1_2];exact ups_unshiftK b1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.2.1 p.2.2.2.1 p.2.2.1 (by simpa only [sub_self,Fin.val_zero] using hc_14)
   · rw [hfix_1_0,hfix_1_1,hfree_1_2,hfix_2_2,hfix_2_1,hfix_2_0];exact ups_unshiftK b1 (b1) (b1) p.2.2.1 (b2) (b2) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_4)
   · rw [hfix_1_1,hfree_1_2,hfree_1_3,hfree_2_3,hfix_2_2,hfix_2_1];exact ups_unshiftK b1 (b1) p.2.2.1 p.2.2.2.1 p.1 (b2) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_6)
   · rw [hfree_1_2,hfree_1_3,hfree_1_4,hfree_2_4,hfree_2_3,hfix_2_2];exact ups_unshiftK b1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.1 p.1 (b2) (by simpa only [sub_self,Fin.val_zero] using hc_8)
   · rw [hfix_2_0,hfix_2_1,hfix_2_2,hfix_3_2,hfix_3_1,hfix_3_0];exact hband_23 2 (by omega)
   · rw [hfix_2_1,hfix_2_2,hfree_2_3,hfix_3_3,hfix_3_2,hfix_3_1];exact ups_unshiftK b1 (b2) (b2) p.1 (b3) (b2) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_0)
   · rw [hfix_2_2,hfree_2_3,hfree_2_4,hfix_3_4,hfix_3_3,hfix_3_2];exact ups_unshiftK b1 (b2) p.1 p.2.1 (b3) (b3) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_2)
   · rw [hfix_3_0,hfix_3_1,hfix_3_2,hfix_4_2,hfix_4_1,hfix_4_0];exact hband_23 3 (by omega)
   · rw [hfix_3_1,hfix_3_2,hfix_3_3,hfix_4_3,hfix_4_2,hfix_4_1];exact hband_23 4 (by omega)
   · rw [hfix_3_2,hfix_3_3,hfix_3_4,hfix_4_4,hfix_4_3,hfix_4_2];exact hband_23 5 (by omega)
 · intro i j hi hj
   have hi':i=0\/i=1\/i=2:=by omega
   have hj':j=0\/j=1\/j=2\/j=3:=by omega
   rcases hi' with rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl|rfl
   · rw [hfix_0_0,hfix_0_1,hfix_1_1,hfix_2_1,hfix_2_0,hfix_1_0];exact hband_32 0 (by omega)
   · rw [hfix_0_1,hfree_0_2,hfree_1_2,hfix_2_2,hfix_2_1,hfix_1_1];exact ups_unshiftK b1 (b1) p.2.2.2.2.2.1 p.2.2.1 (b2) (b2) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_11)
   · rw [hfree_0_2,hfree_0_3,hfree_1_3,hfree_2_3,hfix_2_2,hfree_1_2];exact ups_unshiftK b1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.1 p.1 (b2) p.2.2.1 (by simpa only [sub_self,Fin.val_zero] using hc_13)
   · rw [hfree_0_3,hfree_0_4,hfree_1_4,hfree_2_4,hfree_2_3,hfree_1_3];exact ups_unshiftK b1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.2.1 p.2.1 p.1 p.2.2.2.1 (by simpa only [sub_self,Fin.val_zero] using hc_15)
   · rw [hfix_1_0,hfix_1_1,hfix_2_1,hfix_3_1,hfix_3_0,hfix_2_0];exact hband_32 1 (by omega)
   · rw [hfix_1_1,hfree_1_2,hfix_2_2,hfix_3_2,hfix_3_1,hfix_2_1];exact ups_unshiftK b1 (b1) p.2.2.1 (b2) (b2) (b2) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_5)
   · rw [hfree_1_2,hfree_1_3,hfree_2_3,hfix_3_3,hfix_3_2,hfix_2_2];exact ups_unshiftK b1 p.2.2.1 p.2.2.2.1 p.1 (b3) (b2) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_7)
   · rw [hfree_1_3,hfree_1_4,hfree_2_4,hfix_3_4,hfix_3_3,hfree_2_3];exact ups_unshiftK b1 p.2.2.2.1 p.2.2.2.2.1 p.2.1 (b3) (b3) p.1 (by simpa only [sub_self,Fin.val_zero] using hc_9)
   · rw [hfix_2_0,hfix_2_1,hfix_3_1,hfix_4_1,hfix_4_0,hfix_3_0];exact hband_32 2 (by omega)
   · rw [hfix_2_1,hfix_2_2,hfix_3_2,hfix_4_2,hfix_4_1,hfix_3_1];exact hband_32 3 (by omega)
   · rw [hfix_2_2,hfree_2_3,hfix_3_3,hfix_4_3,hfix_4_2,hfix_3_2];exact ups_unshiftK b1 (b2) p.1 (b3) (b3) (b3) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_1)
   · rw [hfree_2_3,hfree_2_4,hfix_3_4,hfix_4_4,hfix_4_3,hfix_3_3];exact ups_unshiftK b1 p.1 p.2.1 (b3) (b3) (b3) (b3) (by simpa only [sub_self,Fin.val_zero] using hc_3)
lemma TRA_to_pred (b0:Fin 4) (b1:Fin 4) (b2:Fin 4) (b3:Fin 4) (p:FreeA10) {g:ℕ->ℕ->ℕ}
   (hb : ∀ i < 7,∀ j < 6,g i j < 4) (hg:GoodRect 7 6 g)
   (hfix_0_0:g 0 0=(b0).val) (hfix_0_1:g 0 1=(b0).val) (hfix_1_0:g 1 0=(b0).val) (hfix_1_1:g 1 1=(b0).val) (hfix_1_2:g 1 2=(b1).val) (hfix_1_3:g 1 3=(b1).val) (hfix_2_1:g 2 1=(b1).val) (hfix_2_2:g 2 2=(b1).val) (hfix_2_3:g 2 3=(b1).val) (hfix_3_2:g 3 2=(b1).val) (hfix_3_3:g 3 3=(b2).val) (hfix_3_4:g 3 4=(b2).val) (hfix_4_3:g 4 3=(b2).val) (hfix_4_4:g 4 4=(b2).val) (hfix_5_3:g 5 3=(b2).val) (hfix_5_4:g 5 4=(b3).val) (hfix_5_5:g 5 5=(b3).val) (hfix_6_4:g 6 4=(b3).val) (hfix_6_5:g 6 5=(b3).val) (hfree_4_5:g 4 5=(p.1).val) (hfree_3_5:g 3 5=(p.2.1).val) (hfree_2_4:g 2 4=(p.2.2.1).val) (hfree_2_5:g 2 5=(p.2.2.2.1).val) (hfree_1_4:g 1 4=(p.2.2.2.2.1).val) (hfree_1_5:g 1 5=(p.2.2.2.2.2.1).val) (hfree_0_2:g 0 2=(p.2.2.2.2.2.2.1).val) (hfree_0_3:g 0 3=(p.2.2.2.2.2.2.2.1).val) (hfree_0_4:g 0 4=(p.2.2.2.2.2.2.2.2.1).val) (hfree_0_5:g 0 5=(p.2.2.2.2.2.2.2.2.2).val) :
   TRA_pred (b1-b0).val (b2-b0).val (b3-b0).val (p.1-b0).val (p.2.1-b0).val (p.2.2.1-b0).val (p.2.2.2.1-b0).val (p.2.2.2.2.1-b0).val (p.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.2.2.2-b0).val=true:=by
 have hsg:=goodRect_shiftK (4-b0.val) hb hg
 simp only [TRA_pred,Bool.and_eq_true]
 have hc_0:=hsg.ups23 (i:=4) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfix_4_3,hfix_4_4,hfree_4_5,hfix_5_5,hfix_5_4,hfix_5_3,sub_val_eq] at hc_0;try simp only [sub_self,Fin.val_zero] at hc_0
 have hc_1:=hsg.ups32 (i:=4) (j:=4) (by omega) (by omega);simp only [shiftK_fn,hfix_4_4,hfree_4_5,hfix_5_5,hfix_6_5,hfix_6_4,hfix_5_4,sub_val_eq] at hc_1;try simp only [sub_self,Fin.val_zero] at hc_1
 have hc_2:=hsg.ups23 (i:=3) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfix_3_3,hfix_3_4,hfree_3_5,hfree_4_5,hfix_4_4,hfix_4_3,sub_val_eq] at hc_2;try simp only [sub_self,Fin.val_zero] at hc_2
 have hc_3:=hsg.ups32 (i:=3) (j:=4) (by omega) (by omega);simp only [shiftK_fn,hfix_3_4,hfree_3_5,hfree_4_5,hfix_5_5,hfix_5_4,hfix_4_4,sub_val_eq] at hc_3;try simp only [sub_self,Fin.val_zero] at hc_3
 have hc_4:=hsg.ups23 (i:=2) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfix_2_2,hfix_2_3,hfree_2_4,hfix_3_4,hfix_3_3,hfix_3_2,sub_val_eq] at hc_4;try simp only [sub_self,Fin.val_zero] at hc_4
 have hc_5:=hsg.ups32 (i:=2) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfix_2_3,hfree_2_4,hfix_3_4,hfix_4_4,hfix_4_3,hfix_3_3,sub_val_eq] at hc_5;try simp only [sub_self,Fin.val_zero] at hc_5
 have hc_6:=hsg.ups23 (i:=2) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfix_2_3,hfree_2_4,hfree_2_5,hfree_3_5,hfix_3_4,hfix_3_3,sub_val_eq] at hc_6;try simp only [sub_self,Fin.val_zero] at hc_6
 have hc_7:=hsg.ups32 (i:=2) (j:=4) (by omega) (by omega);simp only [shiftK_fn,hfree_2_4,hfree_2_5,hfree_3_5,hfree_4_5,hfix_4_4,hfix_3_4,sub_val_eq] at hc_7;try simp only [sub_self,Fin.val_zero] at hc_7
 have hc_8:=hsg.ups23 (i:=1) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfix_1_2,hfix_1_3,hfree_1_4,hfree_2_4,hfix_2_3,hfix_2_2,sub_val_eq] at hc_8;try simp only [sub_self,Fin.val_zero] at hc_8
 have hc_9:=hsg.ups32 (i:=1) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfix_1_3,hfree_1_4,hfree_2_4,hfix_3_4,hfix_3_3,hfix_2_3,sub_val_eq] at hc_9;try simp only [sub_self,Fin.val_zero] at hc_9
 have hc_10:=hsg.ups23 (i:=1) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfix_1_3,hfree_1_4,hfree_1_5,hfree_2_5,hfree_2_4,hfix_2_3,sub_val_eq] at hc_10;try simp only [sub_self,Fin.val_zero] at hc_10
 have hc_11:=hsg.ups32 (i:=1) (j:=4) (by omega) (by omega);simp only [shiftK_fn,hfree_1_4,hfree_1_5,hfree_2_5,hfree_3_5,hfix_3_4,hfree_2_4,sub_val_eq] at hc_11;try simp only [sub_self,Fin.val_zero] at hc_11
 have hc_12:=hsg.ups23 (i:=0) (j:=0) (by omega) (by omega);simp only [shiftK_fn,hfix_0_0,hfix_0_1,hfree_0_2,hfix_1_2,hfix_1_1,hfix_1_0,sub_val_eq] at hc_12;try simp only [sub_self,Fin.val_zero] at hc_12
 have hc_13:=hsg.ups32 (i:=0) (j:=1) (by omega) (by omega);simp only [shiftK_fn,hfix_0_1,hfree_0_2,hfix_1_2,hfix_2_2,hfix_2_1,hfix_1_1,sub_val_eq] at hc_13;try simp only [sub_self,Fin.val_zero] at hc_13
 have hc_14:=hsg.ups23 (i:=0) (j:=1) (by omega) (by omega);simp only [shiftK_fn,hfix_0_1,hfree_0_2,hfree_0_3,hfix_1_3,hfix_1_2,hfix_1_1,sub_val_eq] at hc_14;try simp only [sub_self,Fin.val_zero] at hc_14
 have hc_15:=hsg.ups32 (i:=0) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfree_0_2,hfree_0_3,hfix_1_3,hfix_2_3,hfix_2_2,hfix_1_2,sub_val_eq] at hc_15;try simp only [sub_self,Fin.val_zero] at hc_15
 have hc_16:=hsg.ups23 (i:=0) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfree_0_2,hfree_0_3,hfree_0_4,hfree_1_4,hfix_1_3,hfix_1_2,sub_val_eq] at hc_16;try simp only [sub_self,Fin.val_zero] at hc_16
 have hc_17:=hsg.ups32 (i:=0) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfree_0_3,hfree_0_4,hfree_1_4,hfree_2_4,hfix_2_3,hfix_1_3,sub_val_eq] at hc_17;try simp only [sub_self,Fin.val_zero] at hc_17
 have hc_18:=hsg.ups23 (i:=0) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfree_0_3,hfree_0_4,hfree_0_5,hfree_1_5,hfree_1_4,hfix_1_3,sub_val_eq] at hc_18;try simp only [sub_self,Fin.val_zero] at hc_18
 have hc_19:=hsg.ups32 (i:=0) (j:=4) (by omega) (by omega);simp only [shiftK_fn,hfree_0_4,hfree_0_5,hfree_1_5,hfree_2_5,hfree_2_4,hfree_1_4,sub_val_eq] at hc_19;try simp only [sub_self,Fin.val_zero] at hc_19
 exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc_0,hc_1⟩,hc_2⟩,hc_3⟩,hc_4⟩,hc_5⟩,hc_6⟩,hc_7⟩,hc_8⟩,hc_9⟩,hc_10⟩,hc_11⟩,hc_12⟩,hc_13⟩,hc_14⟩,hc_15⟩,hc_16⟩,hc_17⟩,hc_18⟩,hc_19⟩
lemma TRA_of_pred (b0:Fin 4) (b1:Fin 4) (b2:Fin 4) (b3:Fin 4) (p:FreeA10) {g:ℕ->ℕ->ℕ}
   (hpred:TRA_pred (b1-b0).val (b2-b0).val (b3-b0).val (p.1-b0).val (p.2.1-b0).val (p.2.2.1-b0).val (p.2.2.2.1-b0).val (p.2.2.2.2.1-b0).val (p.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.2.2.2-b0).val=true)
   (hband_23 : ∀ s,s ≤ 8->ups6 (bandVal1 b0.val b1.val b2.val b3.val s) (bandVal1 b0.val b1.val b2.val b3.val (s+1)) (bandVal1 b0.val b1.val b2.val b3.val (s+2)) (bandVal1 b0.val b1.val b2.val b3.val (s+3)) (bandVal1 b0.val b1.val b2.val b3.val (s+2)) (bandVal1 b0.val b1.val b2.val b3.val (s+1))=true)
   (hband_32 : ∀ s,s ≤ 8->ups6 (bandVal1 b0.val b1.val b2.val b3.val s) (bandVal1 b0.val b1.val b2.val b3.val (s+1)) (bandVal1 b0.val b1.val b2.val b3.val (s+2)) (bandVal1 b0.val b1.val b2.val b3.val (s+3)) (bandVal1 b0.val b1.val b2.val b3.val (s+2)) (bandVal1 b0.val b1.val b2.val b3.val (s+1))=true)
   (hfix_0_0:g 0 0=(b0).val) (hfix_0_1:g 0 1=(b0).val) (hfix_1_0:g 1 0=(b0).val) (hfix_1_1:g 1 1=(b0).val) (hfix_1_2:g 1 2=(b1).val) (hfix_1_3:g 1 3=(b1).val) (hfix_2_0:g 2 0=(b0).val) (hfix_2_1:g 2 1=(b1).val) (hfix_2_2:g 2 2=(b1).val) (hfix_2_3:g 2 3=(b1).val) (hfix_3_0:g 3 0=(b1).val) (hfix_3_1:g 3 1=(b1).val) (hfix_3_2:g 3 2=(b1).val) (hfix_3_3:g 3 3=(b2).val) (hfix_3_4:g 3 4=(b2).val) (hfix_4_0:g 4 0=(b1).val) (hfix_4_1:g 4 1=(b1).val) (hfix_4_2:g 4 2=(b2).val) (hfix_4_3:g 4 3=(b2).val) (hfix_4_4:g 4 4=(b2).val) (hfix_5_0:g 5 0=(b1).val) (hfix_5_1:g 5 1=(b2).val) (hfix_5_2:g 5 2=(b2).val) (hfix_5_3:g 5 3=(b2).val) (hfix_5_4:g 5 4=(b3).val) (hfix_5_5:g 5 5=(b3).val) (hfix_6_0:g 6 0=(b2).val) (hfix_6_1:g 6 1=(b2).val) (hfix_6_2:g 6 2=(b2).val) (hfix_6_3:g 6 3=(b3).val) (hfix_6_4:g 6 4=(b3).val) (hfix_6_5:g 6 5=(b3).val) (hfree_4_5:g 4 5=(p.1).val) (hfree_3_5:g 3 5=(p.2.1).val) (hfree_2_4:g 2 4=(p.2.2.1).val) (hfree_2_5:g 2 5=(p.2.2.2.1).val) (hfree_1_4:g 1 4=(p.2.2.2.2.1).val) (hfree_1_5:g 1 5=(p.2.2.2.2.2.1).val) (hfree_0_2:g 0 2=(p.2.2.2.2.2.2.1).val) (hfree_0_3:g 0 3=(p.2.2.2.2.2.2.2.1).val) (hfree_0_4:g 0 4=(p.2.2.2.2.2.2.2.2.1).val) (hfree_0_5:g 0 5=(p.2.2.2.2.2.2.2.2.2).val) :
   GoodRect 7 6 g:=by
 simp only [TRA_pred,Bool.and_eq_true] at hpred
 rcases hpred with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc_0,hc_1⟩,hc_2⟩,hc_3⟩,hc_4⟩,hc_5⟩,hc_6⟩,hc_7⟩,hc_8⟩,hc_9⟩,hc_10⟩,hc_11⟩,hc_12⟩,hc_13⟩,hc_14⟩,hc_15⟩,hc_16⟩,hc_17⟩,hc_18⟩,hc_19⟩
 constructor
 · intro i j hi hj
   have hi':i=0\/i=1\/i=2\/i=3\/i=4\/i=5:=by omega
   have hj':j=0\/j=1\/j=2\/j=3:=by omega
   rcases hi' with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl|rfl
   · rw [hfix_0_0,hfix_0_1,hfree_0_2,hfix_1_2,hfix_1_1,hfix_1_0];exact ups_unshiftK b0 (b0) (b0) p.2.2.2.2.2.2.1 (b1) (b0) (b0) (by simpa only [sub_self,Fin.val_zero] using hc_12)
   · rw [hfix_0_1,hfree_0_2,hfree_0_3,hfix_1_3,hfix_1_2,hfix_1_1];exact ups_unshiftK b0 (b0) p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 (b1) (b1) (b0) (by simpa only [sub_self,Fin.val_zero] using hc_14)
   · rw [hfree_0_2,hfree_0_3,hfree_0_4,hfree_1_4,hfix_1_3,hfix_1_2];exact ups_unshiftK b0 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.1 (b1) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_16)
   · rw [hfree_0_3,hfree_0_4,hfree_0_5,hfree_1_5,hfree_1_4,hfix_1_3];exact ups_unshiftK b0 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 p.2.2.2.2.2.1 p.2.2.2.2.1 (b1) (by simpa only [sub_self,Fin.val_zero] using hc_18)
   · rw [hfix_1_0,hfix_1_1,hfix_1_2,hfix_2_2,hfix_2_1,hfix_2_0];exact hband_23 1 (by omega)
   · rw [hfix_1_1,hfix_1_2,hfix_1_3,hfix_2_3,hfix_2_2,hfix_2_1];exact hband_23 2 (by omega)
   · rw [hfix_1_2,hfix_1_3,hfree_1_4,hfree_2_4,hfix_2_3,hfix_2_2];exact ups_unshiftK b0 (b1) (b1) p.2.2.2.2.1 p.2.2.1 (b1) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_8)
   · rw [hfix_1_3,hfree_1_4,hfree_1_5,hfree_2_5,hfree_2_4,hfix_2_3];exact ups_unshiftK b0 (b1) p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.1 p.2.2.1 (b1) (by simpa only [sub_self,Fin.val_zero] using hc_10)
   · rw [hfix_2_0,hfix_2_1,hfix_2_2,hfix_3_2,hfix_3_1,hfix_3_0];exact hband_23 2 (by omega)
   · rw [hfix_2_1,hfix_2_2,hfix_2_3,hfix_3_3,hfix_3_2,hfix_3_1];exact hband_23 3 (by omega)
   · rw [hfix_2_2,hfix_2_3,hfree_2_4,hfix_3_4,hfix_3_3,hfix_3_2];exact ups_unshiftK b0 (b1) (b1) p.2.2.1 (b2) (b2) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_4)
   · rw [hfix_2_3,hfree_2_4,hfree_2_5,hfree_3_5,hfix_3_4,hfix_3_3];exact ups_unshiftK b0 (b1) p.2.2.1 p.2.2.2.1 p.2.1 (b2) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_6)
   · rw [hfix_3_0,hfix_3_1,hfix_3_2,hfix_4_2,hfix_4_1,hfix_4_0];exact hband_23 3 (by omega)
   · rw [hfix_3_1,hfix_3_2,hfix_3_3,hfix_4_3,hfix_4_2,hfix_4_1];exact hband_23 4 (by omega)
   · rw [hfix_3_2,hfix_3_3,hfix_3_4,hfix_4_4,hfix_4_3,hfix_4_2];exact hband_23 5 (by omega)
   · rw [hfix_3_3,hfix_3_4,hfree_3_5,hfree_4_5,hfix_4_4,hfix_4_3];exact ups_unshiftK b0 (b2) (b2) p.2.1 p.1 (b2) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_2)
   · rw [hfix_4_0,hfix_4_1,hfix_4_2,hfix_5_2,hfix_5_1,hfix_5_0];exact hband_23 4 (by omega)
   · rw [hfix_4_1,hfix_4_2,hfix_4_3,hfix_5_3,hfix_5_2,hfix_5_1];exact hband_23 5 (by omega)
   · rw [hfix_4_2,hfix_4_3,hfix_4_4,hfix_5_4,hfix_5_3,hfix_5_2];exact hband_23 6 (by omega)
   · rw [hfix_4_3,hfix_4_4,hfree_4_5,hfix_5_5,hfix_5_4,hfix_5_3];exact ups_unshiftK b0 (b2) (b2) p.1 (b3) (b3) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_0)
   · rw [hfix_5_0,hfix_5_1,hfix_5_2,hfix_6_2,hfix_6_1,hfix_6_0];exact hband_23 5 (by omega)
   · rw [hfix_5_1,hfix_5_2,hfix_5_3,hfix_6_3,hfix_6_2,hfix_6_1];exact hband_23 6 (by omega)
   · rw [hfix_5_2,hfix_5_3,hfix_5_4,hfix_6_4,hfix_6_3,hfix_6_2];exact hband_23 7 (by omega)
   · rw [hfix_5_3,hfix_5_4,hfix_5_5,hfix_6_5,hfix_6_4,hfix_6_3];exact hband_23 8 (by omega)
 · intro i j hi hj
   have hi':i=0\/i=1\/i=2\/i=3\/i=4:=by omega
   have hj':j=0\/j=1\/j=2\/j=3\/j=4:=by omega
   rcases hi' with rfl|rfl|rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl|rfl|rfl
   · rw [hfix_0_0,hfix_0_1,hfix_1_1,hfix_2_1,hfix_2_0,hfix_1_0];exact hband_32 0 (by omega)
   · rw [hfix_0_1,hfree_0_2,hfix_1_2,hfix_2_2,hfix_2_1,hfix_1_1];exact ups_unshiftK b0 (b0) p.2.2.2.2.2.2.1 (b1) (b1) (b1) (b0) (by simpa only [sub_self,Fin.val_zero] using hc_13)
   · rw [hfree_0_2,hfree_0_3,hfix_1_3,hfix_2_3,hfix_2_2,hfix_1_2];exact ups_unshiftK b0 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 (b1) (b1) (b1) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_15)
   · rw [hfree_0_3,hfree_0_4,hfree_1_4,hfree_2_4,hfix_2_3,hfix_1_3];exact ups_unshiftK b0 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.1 p.2.2.1 (b1) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_17)
   · rw [hfree_0_4,hfree_0_5,hfree_1_5,hfree_2_5,hfree_2_4,hfree_1_4];exact ups_unshiftK b0 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 p.2.2.2.2.2.1 p.2.2.2.1 p.2.2.1 p.2.2.2.2.1 (by simpa only [sub_self,Fin.val_zero] using hc_19)
   · rw [hfix_1_0,hfix_1_1,hfix_2_1,hfix_3_1,hfix_3_0,hfix_2_0];exact hband_32 1 (by omega)
   · rw [hfix_1_1,hfix_1_2,hfix_2_2,hfix_3_2,hfix_3_1,hfix_2_1];exact hband_32 2 (by omega)
   · rw [hfix_1_2,hfix_1_3,hfix_2_3,hfix_3_3,hfix_3_2,hfix_2_2];exact hband_32 3 (by omega)
   · rw [hfix_1_3,hfree_1_4,hfree_2_4,hfix_3_4,hfix_3_3,hfix_2_3];exact ups_unshiftK b0 (b1) p.2.2.2.2.1 p.2.2.1 (b2) (b2) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_9)
   · rw [hfree_1_4,hfree_1_5,hfree_2_5,hfree_3_5,hfix_3_4,hfree_2_4];exact ups_unshiftK b0 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.1 p.2.1 (b2) p.2.2.1 (by simpa only [sub_self,Fin.val_zero] using hc_11)
   · rw [hfix_2_0,hfix_2_1,hfix_3_1,hfix_4_1,hfix_4_0,hfix_3_0];exact hband_32 2 (by omega)
   · rw [hfix_2_1,hfix_2_2,hfix_3_2,hfix_4_2,hfix_4_1,hfix_3_1];exact hband_32 3 (by omega)
   · rw [hfix_2_2,hfix_2_3,hfix_3_3,hfix_4_3,hfix_4_2,hfix_3_2];exact hband_32 4 (by omega)
   · rw [hfix_2_3,hfree_2_4,hfix_3_4,hfix_4_4,hfix_4_3,hfix_3_3];exact ups_unshiftK b0 (b1) p.2.2.1 (b2) (b2) (b2) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_5)
   · rw [hfree_2_4,hfree_2_5,hfree_3_5,hfree_4_5,hfix_4_4,hfix_3_4];exact ups_unshiftK b0 p.2.2.1 p.2.2.2.1 p.2.1 p.1 (b2) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_7)
   · rw [hfix_3_0,hfix_3_1,hfix_4_1,hfix_5_1,hfix_5_0,hfix_4_0];exact hband_32 3 (by omega)
   · rw [hfix_3_1,hfix_3_2,hfix_4_2,hfix_5_2,hfix_5_1,hfix_4_1];exact hband_32 4 (by omega)
   · rw [hfix_3_2,hfix_3_3,hfix_4_3,hfix_5_3,hfix_5_2,hfix_4_2];exact hband_32 5 (by omega)
   · rw [hfix_3_3,hfix_3_4,hfix_4_4,hfix_5_4,hfix_5_3,hfix_4_3];exact hband_32 6 (by omega)
   · rw [hfix_3_4,hfree_3_5,hfree_4_5,hfix_5_5,hfix_5_4,hfix_4_4];exact ups_unshiftK b0 (b2) p.2.1 p.1 (b3) (b3) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_3)
   · rw [hfix_4_0,hfix_4_1,hfix_5_1,hfix_6_1,hfix_6_0,hfix_5_0];exact hband_32 4 (by omega)
   · rw [hfix_4_1,hfix_4_2,hfix_5_2,hfix_6_2,hfix_6_1,hfix_5_1];exact hband_32 5 (by omega)
   · rw [hfix_4_2,hfix_4_3,hfix_5_3,hfix_6_3,hfix_6_2,hfix_5_2];exact hband_32 6 (by omega)
   · rw [hfix_4_3,hfix_4_4,hfix_5_4,hfix_6_4,hfix_6_3,hfix_5_3];exact hband_32 7 (by omega)
   · rw [hfix_4_4,hfree_4_5,hfix_5_5,hfix_6_5,hfix_6_4,hfix_5_4];exact ups_unshiftK b0 (b2) p.1 (b3) (b3) (b3) (b3) (by simpa only [sub_self,Fin.val_zero] using hc_1)
abbrev TRBSet (b1 b2 b3:Fin 4) :=
 { p:FreeB8 // TRB_pred (b2-b1).val (b3-b1).val
   (p.1-b1).val (p.2.1-b1).val (p.2.2.1-b1).val (p.2.2.2.1-b1).val
   (p.2.2.2.2.1-b1).val (p.2.2.2.2.2.1-b1).val (p.2.2.2.2.2.2.1-b1).val
   (p.2.2.2.2.2.2.2-b1).val=true }
abbrev TRASet (b0 b1 b2 b3:Fin 4) :=
 { p:FreeA10 // TRA_pred (b1-b0).val (b2-b0).val (b3-b0).val
   (p.1-b0).val (p.2.1-b0).val (p.2.2.1-b0).val (p.2.2.2.1-b0).val
   (p.2.2.2.2.1-b0).val (p.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.1-b0).val
   (p.2.2.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.2.2.1-b0).val
   (p.2.2.2.2.2.2.2.2.2-b0).val=true }
lemma TRBSet_card (b1 b2 b3:Fin 4) :
   Fintype.card (TRBSet b1 b2 b3)=NB_fast (b2-b1).val (b3-b1).val:=by
 let e:TRBSet b1 b2 b3 ≃ { p:FreeB8 // TRB_pred (b2-b1).val (b3-b1).val
     p.1.val p.2.1.val p.2.2.1.val p.2.2.2.1.val p.2.2.2.2.1.val
     p.2.2.2.2.2.1.val p.2.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.val=true } :=
   { toFun:=fun p=>⟨(p.1.1-b1,p.1.2.1-b1,p.1.2.2.1-b1,p.1.2.2.2.1-b1,
                          p.1.2.2.2.2.1-b1,p.1.2.2.2.2.2.1-b1,p.1.2.2.2.2.2.2.1-b1,
                          p.1.2.2.2.2.2.2.2-b1),p.2⟩
     invFun:=fun p=>⟨(p.1.1+b1,p.1.2.1+b1,p.1.2.2.1+b1,p.1.2.2.2.1+b1,
                          p.1.2.2.2.2.1+b1,p.1.2.2.2.2.2.1+b1,p.1.2.2.2.2.2.2.1+b1,
                          p.1.2.2.2.2.2.2.2+b1),by
       simpa [add_sub_cancel_right] using p.2⟩
     left_inv:=fun p=>by ext <;> simp [sub_add_cancel]
     right_inv:=fun p=>by ext <;> simp [add_sub_cancel_right] }
 rw [Fintype.card_congr e,TRB_pred_card]
lemma TRASet_card (b0 b1 b2 b3:Fin 4) :
   Fintype.card (TRASet b0 b1 b2 b3)=NA_fast (b1-b0).val (b2-b0).val (b3-b0).val:=by
 let e:TRASet b0 b1 b2 b3 ≃ { p:FreeA10 // TRA_pred (b1-b0).val (b2-b0).val (b3-b0).val
     p.1.val p.2.1.val p.2.2.1.val p.2.2.2.1.val p.2.2.2.2.1.val
     p.2.2.2.2.2.1.val p.2.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.1.val
     p.2.2.2.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.2.2.val=true } :=
   { toFun:=fun p=>⟨(p.1.1-b0,p.1.2.1-b0,p.1.2.2.1-b0,p.1.2.2.2.1-b0,
                          p.1.2.2.2.2.1-b0,p.1.2.2.2.2.2.1-b0,p.1.2.2.2.2.2.2.1-b0,
                          p.1.2.2.2.2.2.2.2.1-b0,p.1.2.2.2.2.2.2.2.2.1-b0,
                          p.1.2.2.2.2.2.2.2.2.2-b0),p.2⟩
     invFun:=fun p=>⟨(p.1.1+b0,p.1.2.1+b0,p.1.2.2.1+b0,p.1.2.2.2.1+b0,
                          p.1.2.2.2.2.1+b0,p.1.2.2.2.2.2.1+b0,p.1.2.2.2.2.2.2.1+b0,
                          p.1.2.2.2.2.2.2.2.1+b0,p.1.2.2.2.2.2.2.2.2.1+b0,
                          p.1.2.2.2.2.2.2.2.2.2+b0),by
       simpa [add_sub_cancel_right] using p.2⟩
     left_inv:=fun p=>by ext <;> simp [sub_add_cancel]
     right_inv:=fun p=>by ext <;> simp [add_sub_cancel_right] }
 rw [Fintype.card_congr e,TRA_pred_card]
def NB_sum:ℕ :=
 4 * sum3ne 0 (fun b2=>sum3ne b2 (fun b3 =>
   NB_fast b2 b3 * NB_fast ((4-b2) % 4) ((4-b3) % 4)))
def NA_sum:ℕ :=
 4 * sum3ne 0 (fun b1=>sum3ne b1 (fun b2=>sum3ne b2 (fun b3 =>
   NA_fast b1 b2 b3 * NA_fast ((4-b1) % 4) ((4-b2) % 4) ((4-b3) % 4))))
lemma NB_sum_eq:NB_sum=876:=by decide
lemma NA_sum_eq:NA_sum=25792:=by decide
lemma sum_subtype_ite {α:Type*} [Fintype α] (p:α->Prop) [DecidablePred p] (f:α->ℕ) :
   (∑ x : { a:α // p a },f x.1) = ∑ a:α,if p a then f a else 0:=by
 rw [← Finset.sum_filter]
 exact (Finset.sum_subtype (Finset.univ.filter p)
   (fun _=>Finset.mem_filter.trans ⟨fun h=>h.2,fun h=>⟨Finset.mem_univ _,h⟩⟩) f).symm
lemma sum3ne_eq_sum (x:Fin 4) (f:ℕ->ℕ) :
   sum3ne x.val f = ∑ y:Fin 4,if x=y then 0 else f y.val:=by
 fin_cases x <;> rw [Fin.sum_univ_four] <;> simp [sum3ne]
lemma sum3ne_zero_eq_sum (f:ℕ->ℕ) :
   sum3ne 0 f = ∑ y:Fin 4,if (0:Fin 4)=y then 0 else f y.val :=
 sum3ne_eq_sum 0 f

/-! ### Shifted corner sequence `w'`, transition matrix `M_mat`, and belt tables -/

def w' : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 3
  | d + 3 => 10 * w' d

lemma w'_step (d : ℕ) : w' (d + 3) = 10 * w' d := rfl

lemma w'_succ (d : ℕ) : w' (d + 1) = w d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | d' + 3 => rw [w'_step, w_step, ih d' (by omega)]

lemma w'_pos (d : ℕ) : 0 < w' d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | d' + 3 =>
      rw [w'_step]
      have := ih d' (by omega)
      omega

def inArc (x a b : ℕ) : Bool :=
  (x != a) && (((x + 4 - a) % 4) <= ((b + 4 - a) % 4))

def top_k (a b : Fin 4) : ℕ := (a - b).val
def bot_k (a b : Fin 4) : ℕ := (b - a).val
def M_mat (a b : Fin 4) : ℕ := if a = b then 0 else top_k a b * bot_k a b

lemma card_inArc_top (a b : Fin 4) (hab : a ≠ b) :
    Fintype.card { x : Fin 4 // inArc x.val b.val a.val = true } = top_k a b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

lemma card_inArc_bot (a b : Fin 4) (hab : a ≠ b) :
    Fintype.card { x : Fin 4 // inArc x.val a.val b.val = true } = bot_k a b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

lemma M_row_sum (a : Fin 4) : ∑ b : Fin 4, M_mat a b = 10 := by
  fin_cases a <;> decide

lemma M_col_sum (b : Fin 4) : ∑ a : Fin 4, M_mat a b = 10 := by
  fin_cases b <;> decide

def NB_tab (d2 d3 : ℕ) : ℕ :=
  match d2, d3 with
  | 1, 0 => 4 | 1, 2 => 33 | 1, 3 => 12
  | 2, 0 => 5 | 2, 1 => 2  | 2, 3 => 12
  | 3, 0 => 4 | 3, 1 => 2  | 3, 2 => 1
  | _, _ => 0

lemma NB_tab_eq_fast (d2 d3 : ℕ) (h2 : d2 < 4) (h20 : d2 ≠ 0) (h3 : d3 < 4) (h32 : d3 ≠ d2) :
    NB_tab d2 d3 = NB_fast d2 d3 := by
  match d2, d3 with
  | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => decide
  | 0, _ => exact absurd rfl h20
  | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl h32
  | _ + 4, _ => omega
  | _, _ + 4 => omega

def NA_tab (d1 d2 d3 : ℕ) : ℕ :=
  match d1, d2, d3 with
  | 1, 0, 1 => 18 | 1, 0, 2 => 12 | 1, 0, 3 => 6
  | 1, 2, 0 => 62 | 1, 2, 1 => 31 | 1, 2, 3 => 95
  | 1, 3, 0 => 48 | 1, 3, 1 => 32 | 1, 3, 2 => 16
  | 2, 0, 1 => 30 | 2, 0, 2 => 20 | 2, 0, 3 => 10
  | 2, 1, 0 => 4  | 2, 1, 2 => 12 | 2, 1, 3 => 8
  | 2, 3, 0 => 57 | 2, 3, 1 => 38 | 2, 3, 2 => 19
  | 3, 0, 1 => 27 | 3, 0, 2 => 18 | 3, 0, 3 => 9
  | 3, 1, 0 => 5  | 3, 1, 2 => 15 | 3, 1, 3 => 10
  | 3, 2, 0 => 4  | 3, 2, 1 => 2  | 3, 2, 3 => 6
  | _, _, _ => 0

lemma NA_tab_eq_fast (d1 d2 d3 : ℕ)
    (h1 : d1 < 4) (h10 : d1 ≠ 0) (h2 : d2 < 4) (h21 : d2 ≠ d1) (h3 : d3 < 4) (h32 : d3 ≠ d2) :
    NA_tab d1 d2 d3 = NA_fast d1 d2 d3 := by
  match d1, d2, d3 with
  | 1, 0, 1 | 1, 0, 2 | 1, 0, 3 | 1, 2, 0 | 1, 2, 1 | 1, 2, 3 | 1, 3, 0 | 1, 3, 1 | 1, 3, 2
  | 2, 0, 1 | 2, 0, 2 | 2, 0, 3 | 2, 1, 0 | 2, 1, 2 | 2, 1, 3 | 2, 3, 0 | 2, 3, 1 | 2, 3, 2
  | 3, 0, 1 | 3, 0, 2 | 3, 0, 3 | 3, 1, 0 | 3, 1, 2 | 3, 1, 3 | 3, 2, 0 | 3, 2, 1 | 3, 2, 3 => decide
  | 0, _, _ => exact absurd rfl h10
  | 1, 1, _ | 2, 2, _ | 3, 3, _ => exact absurd rfl h21
  | _, 0, 0 | _, 1, 1 | _, 2, 2 | _, 3, 3 => exact absurd rfl h32
  | _ + 4, _, _ => omega
  | _, _ + 4, _ => omega
  | _, _, _ + 4 => omega

def NB4 (a b c : Fin 4) : ℕ :=
  if a = b ∨ b = c then 0 else NB_tab (b - a).val (c - a).val

def NA4 (a b c d : Fin 4) : ℕ :=
  if a = b ∨ b = c ∨ c = d then 0 else NA_tab (b - a).val (c - a).val (d - a).val

lemma NB4_eq_card {a b c : Fin 4} (hab : a ≠ b) (hbc : b ≠ c) :
    NB4 a b c = Fintype.card (TRBSet a b c) := by
  rw [TRBSet_card, NB4]
  simp only [hab, hbc, or_self, ↓reduceIte]
  have h1 : (b - a).val ≠ 0 := fun h => hab (sub_eq_zero.mp (Fin.ext h)).symm
  have h2 : (c - a).val ≠ (b - a).val := fun h => hbc (sub_left_inj.mp (Fin.ext h)).symm
  exact NB_tab_eq_fast _ _ (b - a).isLt h1 (c - a).isLt h2

lemma NA4_eq_card {a b c d : Fin 4} (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) :
    NA4 a b c d = Fintype.card (TRASet a b c d) := by
  rw [TRASet_card, NA4]
  simp only [hab, hbc, hcd, or_self, ↓reduceIte]
  have h1 : (b - a).val ≠ 0 := fun h => hab (sub_eq_zero.mp (Fin.ext h)).symm
  have h2 : (c - a).val ≠ (b - a).val := fun h => hbc (sub_left_inj.mp (Fin.ext h)).symm
  have h3 : (d - a).val ≠ (c - a).val := fun h => hcd (sub_left_inj.mp (Fin.ext h)).symm
  exact NA_tab_eq_fast _ _ _ (b - a).isLt h1 (c - a).isLt h2 (d - a).isLt h3

lemma EB_left_eq (b2 : Fin 4) :
    (∑ b0 : Fin 4, ∑ b1 : Fin 4, NB4 (3 - b0) (3 - b1) (3 - b2) * top_k b0 b1 * top_k b1 b2) = 158 := by
  fin_cases b2 <;> decide

lemma EB_right_eq (b0 : Fin 4) :
    (∑ b1 : Fin 4, ∑ b2 : Fin 4, NB4 b0 b1 b2 * bot_k b0 b1 * bot_k b1 b2) = 158 := by
  fin_cases b0 <;> decide

lemma EA1_left_eq (b3 : Fin 4) :
    (∑ b0 : Fin 4, ∑ b1 : Fin 4, ∑ b2 : Fin 4,
      NA4 (3 - b0) (3 - b1) (3 - b2) (3 - b3) * top_k b0 b1 * top_k b1 b2 * top_k b2 b3) = 2582 := by
  fin_cases b3 <;> decide

lemma EA2_left_eq (b3 : Fin 4) :
    (∑ b0 : Fin 4, ∑ b1 : Fin 4, ∑ b2 : Fin 4,
      NA4 b3 b2 b1 b0 * top_k b0 b1 * top_k b1 b2 * top_k b2 b3) = 2582 := by
  fin_cases b3 <;> decide

lemma EA1_right_eq (b0 : Fin 4) :
    (∑ b1 : Fin 4, ∑ b2 : Fin 4, ∑ b3 : Fin 4,
      NA4 b0 b1 b2 b3 * bot_k b0 b1 * bot_k b1 b2 * bot_k b2 b3) = 2582 := by
  fin_cases b0 <;> decide

lemma EA2_right_eq (b0 : Fin 4) :
    (∑ b1 : Fin 4, ∑ b2 : Fin 4, ∑ b3 : Fin 4,
      NA4 (3 - b3) (3 - b2) (3 - b1) (3 - b0) * bot_k b0 b1 * bot_k b1 b2 * bot_k b2 b3) = 2582 := by
  fin_cases b0 <;> decide

def vAL (b2 b3 : Fin 4) : ℕ :=
  ∑ b0 : Fin 4, ∑ b1 : Fin 4, NA4 (3 - b0) (3 - b1) (3 - b2) (3 - b3) * top_k b0 b1 * top_k b1 b2

def vAR (b2 b3 : Fin 4) : ℕ :=
  ∑ b4 : Fin 4, ∑ b5 : Fin 4, NA4 (3 - b5) (3 - b4) (3 - b3) (3 - b2) * bot_k b3 b4 * bot_k b4 b5

lemma s7_AA_eq :
    (∑ b2 : Fin 4, ∑ b3 : Fin 4, vAL b2 b3 * vAR b2 b3) = 2666688 := by
  decide

lemma s7_AA_diff :
    4 * 2582 * 2582 - 10 * 2666688 = 16 := by
  decide

/-! ### Exact small-`s` (`0 ≤ s ≤ 7`) belt sums via DP over `Fin 4` -/

def leftWeight (pL : Fin 3) (s : List (Fin 4)) : ℕ :=
  match pL, s with
  | 0, b0 :: b1 :: b2 :: _ => NB4 (3 - b0) (3 - b1) (3 - b2)
  | 1, b0 :: b1 :: b2 :: b3 :: _ => NA4 (3 - b0) (3 - b1) (3 - b2) (3 - b3)
  | 2, b0 :: b1 :: b2 :: b3 :: _ => NA4 b3 b2 b1 b0
  | _, _ => 0

def rightWeight (rType : Fin 3) (s : List (Fin 4)) : ℕ :=
  match rType, s with
  | 0, b0 :: b1 :: b2 :: _ => NB4 b0 b1 b2
  | 1, b0 :: b1 :: b2 :: b3 :: _ => NA4 b0 b1 b2 b3
  | 2, b0 :: b1 :: b2 :: b3 :: _ => NA4 (3 - b3) (3 - b2) (3 - b1) (3 - b0)
  | _, _ => 0

def dropAt (n : ℕ) (l : List α) : List α := l.drop n

def chainWeight (pL rType : Fin 3) (r_off L_len : ℕ) (seq : List (Fin 4)) : ℕ :=
  let wL := leftWeight pL seq
  let wR := rightWeight rType (seq.drop r_off)
  let topProd := (List.range r_off).foldl
    (fun acc t => acc * match seq[t]?, seq[t + 1]? with
      | some a, some b => top_k a b
      | _, _ => 0) 1
  let botProd := (List.range (seq.length - L_len)).foldl
    (fun acc dt => acc * match seq[L_len - 1 + dt]?, seq[L_len + dt]? with
      | some a, some b => bot_k a b
      | _, _ => 0) 1
  wL * wR * topProd * botProd

def allValidChains : ℕ → List (List (Fin 4))
  | 0 => [[]]
  | 1 => [0, 1, 2, 3].map fun c => [c]
  | n + 1 => (allValidChains n).flatMap fun s =>
      match s.getLast? with
      | none => []
      | some last => ([0, 1, 2, 3].filter (· ≠ last)).map fun c => s ++ [c]

def beltSumExact (pL : Fin 3) (s : ℕ) : ℕ :=
  let rType : Fin 3 := ⟨(pL.val + s) % 3, Nat.mod_lt _ (by decide)⟩
  let L_start : ℤ := -5 - pL.val
  let L_len : ℕ := if pL.val = 0 then 3 else 4
  let R_start : ℤ := (s : ℤ) - 5 - rType.val
  let R_len : ℕ := if rType.val = 0 then 3 else 4
  let L_end := L_start + 3 * (L_len - 1)
  let R_end := R_start + 3 * (R_len - 1)
  let last_blk := max L_end R_end
  let n_blks := ((last_blk - L_start) / 3).toNat + 1
  let r_off := ((R_start - L_start) / 3).toNat
  (allValidChains n_blks).foldl (fun acc seq => acc + chainWeight pL rType r_off L_len seq) 0


/-! ## Section 4: Exact 2-Variable Closed Forms (`R ≥ 6`) & Sharpness -/

/-! ### Part 4A: `Middle3x6`, `Left0_3x5`, and Phase Decomposition (`7 ≤ R ≤ C`) -/

def Middle3x6_kernel : Bool :=
  let b0 := 0
  all3ne b0 fun b1 =>
  all3ne b1 fun b2 =>
  all4 fun c0_2 =>
  all4 fun c0_3 =>
  if !(ups6 c0_2 c0_3 b1 b2 b1 b1) then true else
  all4 fun c0_1 =>
  if !(ups6 c0_1 c0_2 c0_3 b1 b1 b1 && ups6 c0_1 c0_2 b1 b1 b1 b1) then true else
  all4 fun c0_0 =>
  if !(ups6 c0_0 c0_1 c0_2 b1 b1 b0 && ups6 c0_0 c0_1 b1 b1 b1 b0) then true else
  all4 fun c0_4 =>
  if !(ups6 c0_2 c0_3 c0_4 b2 b1 b1 && ups6 c0_3 c0_4 b2 b2 b2 b1) then true else
  all4 fun c0_5 =>
  if !(ups6 c0_3 c0_4 c0_5 b2 b2 b1 && ups6 c0_4 c0_5 b2 b2 b2 b2) then true else
  (c0_2 == b1) && (c0_3 == b1) && inArc c0_4 b2 b1

lemma Middle3x6_kernel_true : Middle3x6_kernel = true := by decide

lemma Middle3x6_rect_zero {g : ℕ → ℕ → ℕ} (hb : ∀ i < 3, ∀ j < 6, g i j < 4)
    (hg : GoodRect 3 6 g) {b1 b2 : ℕ} (hb1 : b1 < 4) (hb2 : b2 < 4)
    (h01 : b1 ≠ 0) (h12 : b2 ≠ b1)
    (h10 : g 1 0 = 0) (h11 : g 1 1 = b1) (h12c : g 1 2 = b1) (h13 : g 1 3 = b1)
    (h14 : g 1 4 = b2) (h15 : g 1 5 = b2)
    (h20 : g 2 0 = b1) (h21 : g 2 1 = b1) (h22 : g 2 2 = b1) (h23 : g 2 3 = b2)
    (h24 : g 2 4 = b2) (h25 : g 2 5 = b2) :
    g 0 2 = b1 ∧ g 0 3 = b1 ∧ inArc (g 0 4) b2 b1 = true := by
  have h := Middle3x6_kernel_true
  unfold Middle3x6_kernel at h
  dsimp only at h
  have h := all3ne_elim h hb1 h01
  have h := all3ne_elim h hb2 h12
  have h := a4 h hb 0 2
  have h := a4 h hb 0 3
  have h := s1 h (by have t := u3 hg 0 2; simp only [h12c, h13, h23, h22] at t; exact t)
  have h := a4 h hb 0 1
  have h := s2 h (by have t := u2 hg 0 1; simp only [h13, h12c, h11] at t; exact t)
    (by have t := u3 hg 0 1; simp only [h12c, h22, h21, h11] at t; exact t)
  have h := a4 h hb 0 0
  have h := s2 h (by have t := u2 hg 0 0; simp only [h12c, h11, h10] at t; exact t)
    (by have t := u3 hg 0 0; simp only [h11, h21, h20, h10] at t; exact t)
  have h := a4 h hb 0 4
  have h := s2 h (by have t := u2 hg 0 2; simp only [h14, h13, h12c] at t; exact t)
    (by have t := u3 hg 0 3; simp only [h14, h24, h23, h13] at t; exact t)
  have h := a4 h hb 0 5
  have h := s2 h (by have t := u2 hg 0 3; simp only [h15, h14, h13] at t; exact t)
    (by have t := u3 hg 0 4; simp only [h15, h25, h24, h14] at t; exact t)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma inArc_shift1 (x a b : ℕ) (hx : x < 4) (ha : a < 4) (hb : b < 4) :
    inArc ((x + 1) % 4) ((a + 1) % 4) ((b + 1) % 4) = inArc x a b := by
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases hx' with rfl | rfl | rfl | rfl <;>
    rcases ha' with rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl <;> decide

lemma inArc_shiftK (k x a b : ℕ) (hx : x < 4) (ha : a < 4) (hb : b < 4) :
    inArc ((x + k) % 4) ((a + k) % 4) ((b + k) % 4) = inArc x a b := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  | succ k ih =>
    have e : ∀ z, (z + (k + 1)) % 4 = ((z + k) % 4 + 1) % 4 := fun z => by omega
    rw [e x, e a, e b, inArc_shift1 _ _ _ (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)), ih]

lemma Middle3x6_rect {g : ℕ → ℕ → ℕ} (hb : ∀ i < 3, ∀ j < 6, g i j < 4)
    (hg : GoodRect 3 6 g) {b0 b1 b2 : ℕ} (hb0 : b0 < 4) (hb1 : b1 < 4) (hb2 : b2 < 4)
    (h01 : b1 ≠ b0) (h12 : b2 ≠ b1)
    (h10 : g 1 0 = b0) (h11 : g 1 1 = b1) (h12c : g 1 2 = b1) (h13 : g 1 3 = b1)
    (h14 : g 1 4 = b2) (h15 : g 1 5 = b2)
    (h20 : g 2 0 = b1) (h21 : g 2 1 = b1) (h22 : g 2 2 = b1) (h23 : g 2 3 = b2)
    (h24 : g 2 4 = b2) (h25 : g 2 5 = b2) :
    g 0 2 = b1 ∧ g 0 3 = b1 ∧ inArc (g 0 4) b2 b1 = true := by
  let k := (4 - b0) % 4
  let g' := shiftK_fn k g
  have hb' : ∀ i < 3, ∀ j < 6, g' i j < 4 := fun i _ j _ => Nat.mod_lt _ (by omega)
  have hg' : GoodRect 3 6 g' := goodRect_shiftK k hb hg
  have res := Middle3x6_rect_zero hb' hg' (b1 := (b1 + k) % 4) (b2 := (b2 + k) % 4)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (by dsimp only [k]; omega) (by dsimp only [k]; omega)
    (by simp only [g', shiftK_fn, h10, k]; omega)
    (by simp only [g', shiftK_fn, h11])
    (by simp only [g', shiftK_fn, h12c])
    (by simp only [g', shiftK_fn, h13])
    (by simp only [g', shiftK_fn, h14])
    (by simp only [g', shiftK_fn, h15])
    (by simp only [g', shiftK_fn, h20])
    (by simp only [g', shiftK_fn, h21])
    (by simp only [g', shiftK_fn, h22])
    (by simp only [g', shiftK_fn, h23])
    (by simp only [g', shiftK_fn, h24])
    (by simp only [g', shiftK_fn, h25])
  have h02lt := hb 0 (by omega) 2 (by omega)
  have h03lt := hb 0 (by omega) 3 (by omega)
  have h04lt := hb 0 (by omega) 4 (by omega)
  have e2 : g 0 2 = b1 := by have t := res.1; simp only [g', shiftK_fn] at t; omega
  have e3 : g 0 3 = b1 := by have t := res.2.1; simp only [g', shiftK_fn] at t; omega
  have e4 : inArc (g 0 4) b2 b1 = true := by
    have t := res.2.2
    simp only [g', shiftK_fn] at t
    rwa [inArc_shiftK k (g 0 4) b2 b1 h04lt hb2 hb1] at t
  exact ⟨e2, e3, e4⟩

def Middle3x5_converse_kernel : Bool :=
  all4 fun b0 =>
  all3ne b0 fun b1 =>
  all3ne b1 fun b2 =>
  all4 fun x1 =>
  all4 fun x4 =>
  if !(inArc x1 b1 b0 && inArc x4 b2 b1) then true else
  ups6 x1 b1 b1 b1 b1 b1 &&
  ups6 b1 b1 x4 b2 b1 b1 &&
  ups6 b1 x4 b2 b2 b2 b1 &&
  ups6 b1 b1 b1 b2 b1 b1 &&
  ups6 b1 b1 b2 b2 b2 b1 &&
  ups6 b1 b2 b2 b2 b2 b2 &&
  ups6 x4 b2 b2 b2 b2 b2

lemma Middle3x5_converse_kernel_true : Middle3x5_converse_kernel = true := by decide

lemma Middle3x5_converse_rect {b0 b1 b2 x1 x4 : Fin 4}
    (h01 : b0 ≠ b1) (h12 : b1 ≠ b2)
    (hx1 : inArc x1.val b1.val b0.val = true)
    (hx4 : inArc x4.val b2.val b1.val = true) :
    let g : ℕ → ℕ → ℕ := fun i j =>
      match i, j with
      | 0, 0 => x1.val | 0, 1 => b1.val | 0, 2 => b1.val | 0, 3 => x4.val | 0, 4 => b2.val
      | 1, 0 => b1.val | 1, 1 => b1.val | 1, 2 => b1.val | 1, 3 => b2.val | 1, 4 => b2.val
      | 2, 0 => b1.val | 2, 1 => b1.val | 2, 2 => b2.val | 2, 3 => b2.val | 2, 4 => b2.val
      | _, _ => 0
    GoodRect 3 5 g := by
  have h := Middle3x5_converse_kernel_true
  unfold Middle3x5_converse_kernel at h
  have h := all4_elim h b0.isLt
  have h := all3ne_elim h b1.isLt (fun e => h01 (Fin.ext e.symm))
  have h := all3ne_elim h b2.isLt (fun e => h12 (Fin.ext e.symm))
  have h := all4_elim h x1.isLt
  have h := all4_elim h x4.isLt
  have h := s2 h hx1 hx4
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hu1, hu2⟩, hu3⟩, hu4⟩, hu4b⟩, hu5⟩, hu6⟩
  refine ⟨?_, ?_⟩
  · intro i j hi hj
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl | rfl
    · exact hu1
    · exact hu2
    · exact hu3
    · exact hu4
    · exact hu4b
    · exact hu5
  · intro i j hi hj
    have hi' : i = 0 := by omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    subst hi'
    rcases hj' with rfl | rfl | rfl | rfl
    · exact hu1
    · exact hu4
    · exact hu3
    · exact hu6

def Left0_3x5_kernel : Bool :=
  all4 fun b0 =>
  all3ne b0 fun b1 =>
  all4 fun x2 =>
  if !(ups6 b0 b0 x2 b1 b0 b0 && ups6 b0 x2 b1 b1 b1 b0 && ups6 x2 b1 b1 b1 b1 b1) then true else
  inArc x2 b1 b0

lemma Left0_3x5_kernel_true : Left0_3x5_kernel = true := by decide

lemma Left0_3x5_rect {b0 b1 x2 : Fin 4} (h01 : b0 ≠ b1)
    (h1 : ups6 b0.val b0.val x2.val b1.val b0.val b0.val = true)
    (h2 : ups6 b0.val x2.val b1.val b1.val b1.val b0.val = true)
    (h3 : ups6 x2.val b1.val b1.val b1.val b1.val b1.val = true) :
    inArc x2.val b1.val b0.val = true := by
  have h := Left0_3x5_kernel_true
  unfold Left0_3x5_kernel at h
  have h := all4_elim h b0.isLt
  have h := all3ne_elim h b1.isLt (fun e => h01 (Fin.ext e.symm))
  have h := all4_elim h x2.isLt
  exact s3 h h1 h2 h3

def Left0_converse_kernel : Bool :=
  all4 fun b0 =>
  all3ne b0 fun b1 =>
  all3ne b1 fun b2 =>
  all4 fun x2 =>
  if !(inArc x2 b1 b0) then true else
  ups6 b0 b0 x2 b1 b0 b0 &&
  ups6 b0 x2 b1 b1 b1 b0 &&
  ups6 x2 b1 b1 b1 b1 b1 &&
  ups6 b0 b0 b1 b1 b1 b0 &&
  ups6 b0 b1 b1 b1 b1 b1 &&
  ups6 b1 b1 b1 b2 b1 b1 &&
  ups6 b0 b0 b0 b1 b0 b0

lemma Left0_converse_kernel_true : Left0_converse_kernel = true := by decide

lemma Left0_converse_rect {b0 b1 b2 x2 : Fin 4} (h01 : b0 ≠ b1) (h12 : b1 ≠ b2)
    (hx2 : inArc x2.val b1.val b0.val = true) :
    let g : ℕ → ℕ → ℕ := fun i j =>
      match i, j with
      | 0, 0 => b0.val | 0, 1 => b0.val | 0, 2 => x2.val | 0, 3 => b1.val | 0, 4 => b1.val
      | 1, 0 => b0.val | 1, 1 => b0.val | 1, 2 => b1.val | 1, 3 => b1.val | 1, 4 => b1.val
      | 2, 0 => b0.val | 2, 1 => b1.val | 2, 2 => b1.val | 2, 3 => b1.val | 2, 4 => b2.val
      | _, _ => 0
    GoodRect 3 5 g := by
  have h := Left0_converse_kernel_true
  unfold Left0_converse_kernel at h
  have h := all4_elim h b0.isLt
  have h := all3ne_elim h b1.isLt (fun e => h01 (Fin.ext e.symm))
  have h := all3ne_elim h b2.isLt (fun e => h12 (Fin.ext e.symm))
  have h := all4_elim h x2.isLt
  have h := s1 h hx2
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hu1, hu2⟩, hu3⟩, hu4⟩, hu5⟩, hu6⟩, hu7⟩
  refine ⟨?_, ?_⟩
  · intro i j hi hj
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl | rfl
    · exact hu1
    · exact hu2
    · exact hu3
    · exact hu4
    · exact hu5
    · exact hu6
  · intro i j hi hj
    have hi' : i = 0 := by omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    subst hi'
    rcases hj' with rfl | rfl | rfl | rfl
    · exact hu7
    · exact hu2
    · exact hu3
    · exact hu6

lemma fDiag_lt4 {R C : ℕ} (v : Rect R C) (k : ℕ) : fDiag v k < 4 := ent_lt4 v _ _

def HasPhase {R C : ℕ} (v : Rect R C) (p : Fin 3) : Prop :=
  ∀ k, 2 ≤ k → k + 5 ≤ R + C → ((fDiag v k ≠ fDiag v (k + 1)) ↔ k % 3 = p.val)

lemma fDiag_const_band {R C : ℕ} {v : Rect R C} {p : Fin 3} (hp : HasPhase v p)
    {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b + 4 ≤ R + C)
    (hno : ∀ k, a ≤ k → k < b → k % 3 ≠ p.val) :
    fDiag v b = fDiag v a := by
  have hgen : ∀ n x, 2 ≤ x → x ≤ a + n → x + 4 ≤ R + C →
      (∀ k, a ≤ k → k < x → k % 3 ≠ p.val) → a ≤ x → fDiag v x = fDiag v a := by
    intro n
    induction n with
    | zero =>
      intro x _ hx1 _ _ hx2
      have hx_eq : x = a := by omega
      subst hx_eq; rfl
    | succ n ih =>
      intro x hx1 hx2 hx3 hno' hx4
      by_cases hlt : x ≤ a + n
      · exact ih x hx1 hlt hx3 hno' hx4
      · have hxa : x = a + n + 1 := by omega
        have hprev := ih (a + n) (by omega) (le_refl _) (by omega)
          (fun k hk1 hk2 => hno' k hk1 (by omega)) (by omega)
        have hstep : fDiag v (a + n) = fDiag v (a + n + 1) := by
          by_contra hne
          have hmod := (hp (a + n) (by omega) (by omega)).1 hne
          exact hno' (a + n) (by omega) (by omega) hmod
        rw [hxa, ← hstep, hprev]
  exact hgen (b - a) b (by omega) (by omega) hb hno hab

lemma fDiag_jump {R C : ℕ} {v : Rect R C} {p : Fin 3} (hp : HasPhase v p)
    {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k + 5 ≤ R + C) (hmod : k % 3 = p.val) :
    fDiag v k ≠ fDiag v (k + 1) :=
  (hp k hk1 hk2).2 hmod

def pLOfType (R : ℕ) (tL : Fin 3) : Fin 3 :=
  match tL with
  | 0 => ⟨(R - 6) % 3, Nat.mod_lt _ (by decide)⟩
  | 1 => ⟨(R - 7) % 3, Nat.mod_lt _ (by decide)⟩
  | 2 => ⟨(R - 5) % 3, Nat.mod_lt _ (by decide)⟩

def tROf (R C : ℕ) (tL : Fin 3) : Fin 3 :=
  ⟨(tL.val + (C - R)) % 3, Nat.mod_lt _ (by decide)⟩

def dLOf (R : ℕ) (tL : Fin 3) : ℕ := R - 5 - tL.val

def dROf (R : ℕ) (tR : Fin 3) : ℕ :=
  match tR with
  | 0 => R - 5
  | 1 => R - 7
  | 2 => R - 6

def LStart (R : ℕ) (tL : Fin 3) : ℕ := R - 5 - tL.val
def RStart (C : ℕ) (tR : Fin 3) : ℕ := C - 5 - tR.val
def LLen (tL : Fin 3) : ℕ := if tL = 0 then 3 else 4
def RLen (tR : Fin 3) : ℕ := if tR = 0 then 3 else 4

def nBlks (R C : ℕ) (tL : Fin 3) : ℕ :=
  let tR := tROf R C tL
  (RStart C tR + 3 * (RLen tR - 1) - LStart R tL) / 3 + 1

def rOff (R C : ℕ) (tL : Fin 3) : ℕ :=
  let tR := tROf R C tL
  (RStart C tR - LStart R tL) / 3

lemma blk_arith {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) :
    let tR := tROf R C tL
    LStart R tL ≤ RStart C tR ∧
    (RStart C tR - LStart R tL) % 3 = 0 ∧
    LStart R tL + 3 * (LLen tL - 1) ≤ RStart C tR + 3 * (RLen tR - 1) ∧
    3 ≤ LLen tL ∧ 3 ≤ RLen tR ∧ LLen tL ≤ nBlks R C tL ∧
    rOff R C tL + RLen tR = nBlks R C tL ∧
    LStart R tL + 3 * rOff R C tL = RStart C tR ∧
    LStart R tL + 3 * (nBlks R C tL - 1) = RStart C tR + 3 * (RLen tR - 1) ∧
    (∀ k, k ≤ RStart C tR + 3 * (RLen tR - 1) + 2 →
      RStart C tR + 3 * (RLen tR - 1) + 2 = R + C - 2 - dROf R tR) := by
  dsimp only
  have hc : (C - R) % 3 = 0 ∨ (C - R) % 3 = 1 ∨ (C - R) % 3 = 2 := by omega
  obtain ⟨q, hq⟩ : ∃ q, C = R + 3 * q + (C - R) % 3 := ⟨(C - R) / 3, by omega⟩
  have hdiv : ∀ a b, a = 3 * b → a / 3 = b := fun a b h => by subst h; omega
  have val2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have h10 : ((1 : Fin 3) = 0) ↔ False := by decide
  have h20 : ((2 : Fin 3) = 0) ↔ False := by decide
  have step_fin : ∀ (tL tR : Fin 3) (nB rO : ℕ),
      tROf R C tL = tR →
      nBlks R C tL = nB →
      rOff R C tL = rO →
      LStart R tL ≤ RStart C tR →
      (RStart C tR - LStart R tL) % 3 = 0 →
      LStart R tL + 3 * (LLen tL - 1) ≤ RStart C tR + 3 * (RLen tR - 1) →
      3 ≤ LLen tL → 3 ≤ RLen tR → LLen tL ≤ nB →
      rO + RLen tR = nB →
      LStart R tL + 3 * rO = RStart C tR →
      LStart R tL + 3 * (nB - 1) = RStart C tR + 3 * (RLen tR - 1) →
      (RStart C tR + 3 * (RLen tR - 1) + 2 = R + C - 2 - dROf R tR) →
      (LStart R tL ≤ RStart C (tROf R C tL) ∧
       (RStart C (tROf R C tL) - LStart R tL) % 3 = 0 ∧
       LStart R tL + 3 * (LLen tL - 1) ≤ RStart C (tROf R C tL) + 3 * (RLen (tROf R C tL) - 1) ∧
       3 ≤ LLen tL ∧ 3 ≤ RLen (tROf R C tL) ∧ LLen tL ≤ nBlks R C tL ∧
       rOff R C tL + RLen (tROf R C tL) = nBlks R C tL ∧
       LStart R tL + 3 * rOff R C tL = RStart C (tROf R C tL) ∧
       LStart R tL + 3 * (nBlks R C tL - 1) = RStart C (tROf R C tL) + 3 * (RLen (tROf R C tL) - 1) ∧
       (∀ k, k ≤ RStart C (tROf R C tL) + 3 * (RLen (tROf R C tL) - 1) + 2 →
         RStart C (tROf R C tL) + 3 * (RLen (tROf R C tL) - 1) + 2 = R + C - 2 - dROf R (tROf R C tL))) := by
    intro tL' tR' nB rO ht hn hr a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    rw [ht, hn, hr]
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, fun _ _ => a10⟩
  rcases (show tL = 0 ∨ tL = 1 ∨ tL = 2 by fin_cases tL <;> simp) with rfl | rfl | rfl <;>
    rcases hc with hc | hc | hc
  · have ht : tROf R C 0 = 0 := Fin.ext (by simp [tROf]; omega)
    apply step_fin 0 0 (q + 3) q ht
      (by simp only [nBlks, ht, RStart, LStart, RLen, Fin.val_zero, ↓reduceIte]; rw [hdiv _ (q + 2) (by rw [hq, hc]; omega)])
      (by simp only [rOff, ht, RStart, LStart, Fin.val_zero]; exact hdiv _ q (by rw [hq, hc]; omega))
      <;> simp only [LStart, RStart, LLen, RLen, dROf, Fin.val_zero, ↓reduceIte] <;> (try rw [hq, hc]); all_goals omega
  · have ht : tROf R C 0 = 1 := Fin.ext (by simp [tROf]; omega)
    apply step_fin 0 1 (q + 4) q ht
      (by simp only [nBlks, ht, RStart, LStart, RLen, Fin.val_zero, Fin.val_one, h10, ↓reduceIte]; rw [hdiv _ (q + 3) (by rw [hq, hc]; omega)])
      (by simp only [rOff, ht, RStart, LStart, Fin.val_zero, Fin.val_one]; exact hdiv _ q (by rw [hq, hc]; omega))
      <;> simp only [LStart, RStart, LLen, RLen, dROf, Fin.val_zero, Fin.val_one, h10, ↓reduceIte] <;> (try rw [hq, hc]); all_goals omega
  · have ht : tROf R C 0 = 2 := Fin.ext (by simp [tROf]; omega)
    apply step_fin 0 2 (q + 4) q ht
      (by simp only [nBlks, ht, RStart, LStart, RLen, Fin.val_zero, val2, h20, ↓reduceIte]; rw [hdiv _ (q + 3) (by rw [hq, hc]; omega)])
      (by simp only [rOff, ht, RStart, LStart, Fin.val_zero, val2]; exact hdiv _ q (by rw [hq, hc]; omega))
      <;> simp only [LStart, RStart, LLen, RLen, dROf, Fin.val_zero, val2, h20, ↓reduceIte] <;> (try rw [hq, hc]); all_goals omega
  · have ht : tROf R C 1 = 1 := Fin.ext (by simp [tROf]; omega)
    apply step_fin 1 1 (q + 4) q ht
      (by simp only [nBlks, ht, RStart, LStart, RLen, Fin.val_one, h10, ↓reduceIte]; rw [hdiv _ (q + 3) (by rw [hq, hc]; omega)])
      (by simp only [rOff, ht, RStart, LStart, Fin.val_one]; exact hdiv _ q (by rw [hq, hc]; omega))
      <;> simp only [LStart, RStart, LLen, RLen, dROf, Fin.val_one, h10, ↓reduceIte] <;> (try rw [hq, hc]); all_goals omega
  · have ht : tROf R C 1 = 2 := Fin.ext (by simp [tROf]; omega)
    apply step_fin 1 2 (q + 4) q ht
      (by simp only [nBlks, ht, RStart, LStart, RLen, Fin.val_one, val2, h20, ↓reduceIte]; rw [hdiv _ (q + 3) (by rw [hq, hc]; omega)])
      (by simp only [rOff, ht, RStart, LStart, Fin.val_one, val2]; exact hdiv _ q (by rw [hq, hc]; omega))
      <;> simp only [LStart, RStart, LLen, RLen, dROf, Fin.val_one, val2, h10, h20, ↓reduceIte] <;> (try rw [hq, hc]); all_goals omega
  · have ht : tROf R C 1 = 0 := Fin.ext (by simp [tROf]; omega)
    apply step_fin 1 0 (q + 4) (q + 1) ht
      (by simp only [nBlks, ht, RStart, LStart, RLen, Fin.val_zero, Fin.val_one, ↓reduceIte]; rw [hdiv _ (q + 3) (by rw [hq, hc]; omega)])
      (by simp only [rOff, ht, RStart, LStart, Fin.val_zero, Fin.val_one]; exact hdiv _ (q + 1) (by rw [hq, hc]; omega))
      <;> simp only [LStart, RStart, LLen, RLen, dROf, Fin.val_zero, Fin.val_one, h10, ↓reduceIte] <;> (try rw [hq, hc]); all_goals omega
  · have ht : tROf R C 2 = 2 := Fin.ext (by simp [tROf]; omega)
    apply step_fin 2 2 (q + 4) q ht
      (by simp only [nBlks, ht, RStart, LStart, RLen, val2, h20, ↓reduceIte]; rw [hdiv _ (q + 3) (by rw [hq, hc]; omega)])
      (by simp only [rOff, ht, RStart, LStart, val2]; exact hdiv _ q (by rw [hq, hc]; omega))
      <;> simp only [LStart, RStart, LLen, RLen, dROf, val2, h20, ↓reduceIte] <;> (try rw [hq, hc]); all_goals omega
  · have ht : tROf R C 2 = 0 := Fin.ext (by simp [tROf]; omega)
    apply step_fin 2 0 (q + 4) (q + 1) ht
      (by simp only [nBlks, ht, RStart, LStart, RLen, Fin.val_zero, val2, ↓reduceIte]; rw [hdiv _ (q + 3) (by rw [hq, hc]; omega)])
      (by simp only [rOff, ht, RStart, LStart, Fin.val_zero, val2]; exact hdiv _ (q + 1) (by rw [hq, hc]; omega))
      <;> simp only [LStart, RStart, LLen, RLen, dROf, Fin.val_zero, val2, h20, ↓reduceIte] <;> (try rw [hq, hc]); all_goals omega
  · have ht : tROf R C 2 = 1 := Fin.ext (by simp [tROf]; omega)
    apply step_fin 2 1 (q + 5) (q + 1) ht
      (by simp only [nBlks, ht, RStart, LStart, RLen, Fin.val_one, val2, h10, ↓reduceIte]; rw [hdiv _ (q + 4) (by rw [hq, hc]; omega)])
      (by simp only [rOff, ht, RStart, LStart, Fin.val_one, val2]; exact hdiv _ (q + 1) (by rw [hq, hc]; omega))
      <;> simp only [LStart, RStart, LLen, RLen, dROf, Fin.val_one, val2, h10, h20, ↓reduceIte] <;> (try rw [hq, hc]); all_goals omega

lemma pLOfType_inj (R : ℕ) (hR : 7 ≤ R) : Function.Injective (pLOfType R) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp only [pLOfType, Fin.ext_iff] at h <;> try rfl
  all_goals omega

lemma pLOfType_surj (R : ℕ) (hR : 7 ≤ R) (p : Fin 3) : ∃ tL : Fin 3, pLOfType R tL = p := by
  rcases (show p.val = (R - 6) % 3 ∨ p.val = (R - 7) % 3 ∨ p.val = (R - 5) % 3 by omega) with h | h | h
  · exact ⟨0, Fin.ext h.symm⟩
  · exact ⟨1, Fin.ext h.symm⟩
  · exact ⟨2, Fin.ext h.symm⟩

open Classical in
noncomputable def phaseIdx (R : ℕ) {C : ℕ} (v : Rect R C) : Fin 3 :=
  if HasPhase v (pLOfType R 0) then 0
  else if HasPhase v (pLOfType R 1) then 1
  else 2

open Classical in
noncomputable def Good_AD_equiv_sum {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) :
    { v : Rect R C // Good_AD R C v } ≃
      Σ tL : Fin 3, { v : Rect R C // Good_AD R C v ∧ HasPhase v (pLOfType R tL) } :=
  { toFun := fun v =>
      ⟨phaseIdx R v.1, v.1, v.2, by
        dsimp only [phaseIdx]
        split_ifs with h0 h1
        · exact h0
        · exact h1
        · rcases fDiag_period3_diff (by omega) hRC (by omega) v.2 with ⟨p, hp, _⟩
          rcases pLOfType_surj R hR p with ⟨tL, htL⟩
          rcases (show tL = 0 ∨ tL = 1 ∨ tL = 2 by fin_cases tL <;> simp) with rfl | rfl | rfl
          · exact False.elim (h0 (htL ▸ hp))
          · exact False.elim (h1 (htL ▸ hp))
          · exact htL ▸ hp⟩
    invFun := fun x => ⟨x.2.1, x.2.2.1⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun x => by
      rcases x with ⟨tL, v, hv, hp⟩
      have huniq : ∀ t1 t2 : Fin 3, HasPhase v (pLOfType R t1) → HasPhase v (pLOfType R t2) → t1 = t2 := by
        intro t1 t2 h1 h2
        exact pLOfType_inj R hR ((fDiag_period3_diff (by omega) hRC (by omega) hv).unique h1 h2)
      have hphase : phaseIdx R v = tL := by
        dsimp only [phaseIdx]
        rcases (show tL = 0 ∨ tL = 1 ∨ tL = 2 by fin_cases tL <;> simp) with rfl | rfl | rfl
        · simp [hp]
        · have hn0 : ¬ HasPhase v (pLOfType R 0) := fun h0 => by
            have := huniq 0 1 h0 hp; exact absurd this (by decide)
          simp [hn0, hp]
        · have hn0 : ¬ HasPhase v (pLOfType R 0) := fun h0 => by
            have := huniq 0 2 h0 hp; exact absurd this (by decide)
          have hn1 : ¬ HasPhase v (pLOfType R 1) := fun h1 => by
            have := huniq 1 2 h1 hp; exact absurd this (by decide)
          simp [hn0, hn1]
      have hsig : ∀ (a b : Fin 3) (h : a = b) (p1 : Good_AD R C v ∧ HasPhase v (pLOfType R a))
          (p2 : Good_AD R C v ∧ HasPhase v (pLOfType R b)),
          (⟨a, ⟨v, p1⟩⟩ : Σ t : Fin 3, { v : Rect R C // Good_AD R C v ∧ HasPhase v (pLOfType R t) }) =
            ⟨b, ⟨v, p2⟩⟩ := by
        rintro a _ rfl p1 p2; rfl
      exact hsig _ _ hphase _ _ }

lemma rect_rot180_good_AD {R C : ℕ} (_hR : 6 ≤ R) (_hC : 7 ≤ C) {v : Rect R C} (hv : Good_AD R C v) :
    Good_AD R C (rot180 v) := by
  refine ⟨rot180_goodR hv.1, fun r c hr1 hr2 hc1 hc2 => ?_⟩
  have er : r = R - 2 - (R - 2 - r) := by omega
  have ec : c = C - 2 - (C - 2 - c) := by omega
  rw [er, ec, rot180_AD_iff v (by omega) (by omega)]
  exact hv.2 (R - 2 - r) (C - 2 - c) (by omega) (by omega) (by omega) (by omega)

lemma rect_trans_neg_good_AD {R C : ℕ} {v : Rect R C} (hv : Good_AD R C v) :
    Good_AD C R (trans_neg v) := by
  refine ⟨trans_neg_goodR hv.1, fun r c hr1 hr2 hc1 hc2 => ?_⟩
  rw [trans_neg_AD_iff v (by omega) (by omega)]
  exact hv.2 c r hc1 hc2 hr1 hr2

lemma ent_rot180_diag {R C : ℕ} (hR : 6 ≤ R) (hRC : R ≤ C) (hC : 7 ≤ C)
    {v : Rect R C} (hv : Good_AD R C v) {i j : ℕ} (hij : InDm R C (R - 1 - i) (C - 1 - j)) :
    ent (rot180 v) i j = fDiag v (R + C - 2 - (i + j)) := by
  have hi : i < R := by rcases hij with ⟨h1, h2, h3, h4, h5, h6⟩; omega
  have hj : j < C := by rcases hij with ⟨h1, h2, h3, h4, h5, h6⟩; omega
  rw [ent_rot180 v hi hj, diamond_diag hR hRC hC hv hij]
  congr 1
  rcases hij with ⟨h1, h2, h3, h4, h5, h6⟩
  omega

lemma HasPhase_rot180 {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C}
    (hv : Good_AD R C v) {tL : Fin 3} (hp : HasPhase v (pLOfType R tL)) :
    HasPhase (rot180 v) (pLOfType R (match tROf R C tL with | 0 => 0 | 1 => 2 | 2 => 1)) := by
  intro k hk1 hk2
  have hin1 : InDm R C (R - 1 - iMid R C k) (C - 1 - (k - iMid R C k)) := by
    have hm := mid_in_Dm (by omega : 6 ≤ R) hRC hk1 (by omega)
    rcases hm with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hin2 : InDm R C (R - 1 - iMid R C (k + 1)) (C - 1 - ((k + 1) - iMid R C (k + 1))) := by
    have hm := mid_in_Dm (by omega : 6 ≤ R) hRC (by omega : 2 ≤ k + 1) (by omega)
    rcases hm with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have e1 : fDiag (rot180 v) k = fDiag v (R + C - 2 - k) := by
    have h := ent_rot180_diag (by omega) hRC (by omega) hv hin1
    have ei : iMid R C k + (k - iMid R C k) = k := by
      have hm := mid_in_Dm (by omega : 6 ≤ R) hRC hk1 (by omega); rcases hm with ⟨_, _, _, _⟩; omega
    rwa [ei] at h
  have e2 : fDiag (rot180 v) (k + 1) = fDiag v (R + C - 2 - (k + 1)) := by
    have h := ent_rot180_diag (by omega) hRC (by omega) hv hin2
    have ei : iMid R C (k + 1) + ((k + 1) - iMid R C (k + 1)) = k + 1 := by
      have hm := mid_in_Dm (by omega : 6 ≤ R) hRC (by omega : 2 ≤ k + 1) (by omega); rcases hm with ⟨_, _, _, _⟩; omega
    rwa [ei] at h
  rw [e1, e2]
  have ek : R + C - 2 - k = (R + C - 2 - (k + 1)) + 1 := by omega
  rw [ek, ne_comm, hp (R + C - 2 - (k + 1)) (by omega) (by omega)]
  have hc : (C - R) % 3 = 0 ∨ (C - R) % 3 = 1 ∨ (C - R) % 3 = 2 := by omega
  rcases (show tL = 0 ∨ tL = 1 ∨ tL = 2 by fin_cases tL <;> simp) with rfl | rfl | rfl <;>
    rcases hc with hc | hc | hc
  · have ht : tROf R C 0 = 0 := Fin.ext (by simp [tROf]; omega); rw [ht]; dsimp [pLOfType]; omega
  · have ht : tROf R C 0 = 1 := Fin.ext (by simp [tROf]; omega); rw [ht]; dsimp [pLOfType]; omega
  · have ht : tROf R C 0 = 2 := Fin.ext (by simp [tROf]; omega); rw [ht]; dsimp [pLOfType]; omega
  · have ht : tROf R C 1 = 1 := Fin.ext (by simp [tROf]; omega); rw [ht]; dsimp [pLOfType]; omega
  · have ht : tROf R C 1 = 2 := Fin.ext (by simp [tROf]; omega); rw [ht]; dsimp [pLOfType]; omega
  · have ht : tROf R C 1 = 0 := Fin.ext (by simp [tROf]; omega); rw [ht]; dsimp [pLOfType]; omega
  · have ht : tROf R C 2 = 2 := Fin.ext (by simp [tROf]; omega); rw [ht]; dsimp [pLOfType]; omega
  · have ht : tROf R C 2 = 0 := Fin.ext (by simp [tROf]; omega); rw [ht]; dsimp [pLOfType]; omega
  · have ht : tROf R C 2 = 1 := Fin.ext (by simp [tROf]; omega); rw [ht]; dsimp [pLOfType]; omega

/-! ### Part 4A.2: Small boundary forcing patches (`7 ≤ R ≤ C`), `ADData`, and `Rect_AD_equiv` -/

def LS1_3x5_kernel : Bool :=
  all4 fun b0 =>
  all3ne b0 fun b1 =>
  if !(ups6 b0 b0 b0 b1 b0 b0 && ups6 b0 b0 b1 b1 b1 b0 && ups6 b0 b1 b1 b1 b1 b1) then true else
  all4 fun g00 =>
  all4 fun g01 =>
  if !(ups6 g00 g01 b0 b0 b0 b0) then true else
  all4 fun g02 =>
  if !(ups6 g00 g01 g02 b0 b0 b0 && ups6 g01 g02 b0 b1 b0 b0) then true else
  all4 fun g03 =>
  if !(ups6 g01 g02 g03 b1 b0 b0 && ups6 g02 g03 b1 b1 b1 b0) then true else
  all4 fun g04 =>
  if !(ups6 g02 g03 g04 b1 b1 b0 && ups6 g03 g04 b1 b1 b1 b1) then true else
  (g01 == b0) && (g02 == b0)

lemma LS1_3x5_kernel_true : LS1_3x5_kernel = true := by decide

lemma LS1_3x5_rect {g : ℕ → ℕ → ℕ} (hb : ∀ i < 3, ∀ j < 5, g i j < 4) (hg : GoodRect 3 5 g)
    {b0 b1 : Fin 4} (h_b0_b1 : b0 ≠ b1)
    (h1_0 : g 1 0 = b0.val) (h1_1 : g 1 1 = b0.val) (h1_2 : g 1 2 = b0.val) (h1_3 : g 1 3 = b1.val) (h1_4 : g 1 4 = b1.val) (h2_0 : g 2 0 = b0.val) (h2_1 : g 2 1 = b0.val) (h2_2 : g 2 2 = b1.val) (h2_3 : g 2 3 = b1.val) (h2_4 : g 2 4 = b1.val) :
    g 0 1 = b0.val ∧ g 0 2 = b0.val := by
  have h := LS1_3x5_kernel_true
  unfold LS1_3x5_kernel at h
  have h := all4_elim h b0.isLt
  have h := all3ne_elim h b1.isLt (fun e => h_b0_b1 (Fin.ext e.symm))
  have h := s1 h (by simp only [Bool.and_eq_true]; exact ⟨⟨(by have t := u2 hg 1 0; rw [h1_0, h1_1, h1_2, h2_2, h2_1, h2_0] at t; exact t), (by have t := u2 hg 1 1; rw [h1_1, h1_2, h1_3, h2_3, h2_2, h2_1] at t; exact t)⟩, (by have t := u2 hg 1 2; rw [h1_2, h1_3, h1_4, h2_4, h2_3, h2_2] at t; exact t)⟩)
  have h := a4 h hb 0 0
  have h := a4 h hb 0 1
  have h := s1 h (by have t := u3 hg 0 0; rw [h1_1, h2_1, h2_0, h1_0] at t; exact t)
  have h := a4 h hb 0 2
  have h := s2 h (by have t := u2 hg 0 0; rw [h1_2, h1_1, h1_0] at t; exact t) (by have t := u3 hg 0 1; rw [h1_2, h2_2, h2_1, h1_1] at t; exact t)
  have h := a4 h hb 0 3
  have h := s2 h (by have t := u2 hg 0 1; rw [h1_3, h1_2, h1_1] at t; exact t) (by have t := u3 hg 0 2; rw [h1_3, h2_3, h2_2, h1_2] at t; exact t)
  have h := a4 h hb 0 4
  have h := s2 h (by have t := u2 hg 0 2; rw [h1_4, h1_3, h1_2] at t; exact t) (by have t := u3 hg 0 3; rw [h1_4, h2_4, h2_3, h1_3] at t; exact t)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

def R7T0_3x5_kernel : Bool :=
  all4 fun b0 =>
  all3ne b0 fun b1 =>
  if !(ups6 b0 b0 b0 b1 b0 b0 && ups6 b0 b0 b1 b1 b1 b0) then true else
  all4 fun g10 =>
  if !(ups6 g10 b0 b0 b0 b0 b0) then true else
  all4 fun g00 =>
  all4 fun g01 =>
  if !(ups6 g00 g01 b0 b0 b0 g10) then true else
  all4 fun g02 =>
  if !(ups6 g00 g01 g02 b0 b0 g10 && ups6 g01 g02 b0 b0 b0 b0) then true else
  all4 fun g03 =>
  if !(ups6 g01 g02 g03 b0 b0 b0 && ups6 g02 g03 b0 b1 b0 b0) then true else
  all4 fun g04 =>
  if !(ups6 g02 g03 g04 b1 b0 b0 && ups6 g03 g04 b1 b1 b1 b0) then true else
  (g02 == b0)

lemma R7T0_3x5_kernel_true : R7T0_3x5_kernel = true := by decide

lemma R7T0_3x5_rect {g : ℕ → ℕ → ℕ} (hb : ∀ i < 3, ∀ j < 5, g i j < 4) (hg : GoodRect 3 5 g)
    {b0 b1 : Fin 4} (h_b0_b1 : b0 ≠ b1)
    (h1_1 : g 1 1 = b0.val) (h1_2 : g 1 2 = b0.val) (h1_3 : g 1 3 = b0.val) (h1_4 : g 1 4 = b1.val) (h2_0 : g 2 0 = b0.val) (h2_1 : g 2 1 = b0.val) (h2_2 : g 2 2 = b0.val) (h2_3 : g 2 3 = b1.val) (h2_4 : g 2 4 = b1.val) :
    g 0 2 = b0.val := by
  have h := R7T0_3x5_kernel_true
  unfold R7T0_3x5_kernel at h
  have h := all4_elim h b0.isLt
  have h := all3ne_elim h b1.isLt (fun e => h_b0_b1 (Fin.ext e.symm))
  have h := s2 h (by have t := u2 hg 1 1; rw [h1_1, h1_2, h1_3, h2_3, h2_2, h2_1] at t; exact t) (by have t := u2 hg 1 2; rw [h1_2, h1_3, h1_4, h2_4, h2_3, h2_2] at t; exact t)
  have h := a4 h hb 1 0
  have h := s1 h (by have t := u2 hg 1 0; rw [h1_1, h1_2, h2_2, h2_1, h2_0] at t; exact t)
  have h := a4 h hb 0 0
  have h := a4 h hb 0 1
  have h := s1 h (by have t := u3 hg 0 0; rw [h1_1, h2_1, h2_0] at t; exact t)
  have h := a4 h hb 0 2
  have h := s2 h (by have t := u2 hg 0 0; rw [h1_2, h1_1] at t; exact t) (by have t := u3 hg 0 1; rw [h1_2, h2_2, h2_1, h1_1] at t; exact t)
  have h := a4 h hb 0 3
  have h := s2 h (by have t := u2 hg 0 1; rw [h1_3, h1_2, h1_1] at t; exact t) (by have t := u3 hg 0 2; rw [h1_3, h2_3, h2_2, h1_2] at t; exact t)
  have h := a4 h hb 0 4
  have h := s2 h (by have t := u2 hg 0 2; rw [h1_4, h1_3, h1_2] at t; exact t) (by have t := u3 hg 0 3; rw [h1_4, h2_4, h2_3, h1_3] at t; exact t)
  simp only [beq_iff_eq] at h
  exact h

def BL0_4x4_kernel : Bool :=
  all3ne 0 fun b1 =>
  if !(ups6 0 0 0 b1 0 0 && ups6 0 0 b1 b1 b1 0 && ups6 0 0 0 b1 0 0 && ups6 0 0 b1 b1 b1 0 && ups6 0 b1 b1 b1 b1 b1) then true else
  all4 fun x1 =>
  all4 fun x2 =>
  if !(ups6 x1 0 0 b1 0 x2) then true else
  all4 fun y3 =>
  if !(ups6 0 b1 b1 b1 b1 y3 && ups6 0 0 b1 b1 y3 0) then true else
  all4 fun x3 =>
  if !(ups6 x2 0 b1 b1 y3 x3 && ups6 x1 0 0 y3 x3 x2) then true else
  all4 fun x0 =>
  if !(ups6 x0 0 0 0 0 x1 && ups6 x0 0 0 0 x2 x1) then true else
  (x1 == 0) && (x2 == 0)

lemma BL0_4x4_kernel_true : BL0_4x4_kernel = true := by decide

lemma BL0_4x4_rect {g : ℕ → ℕ → ℕ} (hb : ∀ i < 4, ∀ j < 4, g i j < 4) (hg : GoodRect 4 4 g)
    {b0 b1 : Fin 4} (h_b0_b1 : b0 ≠ b1)
    (h0_1 : g 0 1 = b0.val) (h0_2 : g 0 2 = b0.val) (h0_3 : g 0 3 = b0.val) (h1_1 : g 1 1 = b0.val) (h1_2 : g 1 2 = b0.val) (h1_3 : g 1 3 = b1.val) (h2_1 : g 2 1 = b0.val) (h2_2 : g 2 2 = b1.val) (h2_3 : g 2 3 = b1.val) (h3_2 : g 3 2 = b1.val) (h3_3 : g 3 3 = b1.val) :
    g 1 0 = b0.val ∧ g 2 0 = b0.val := by
  let k := 4 - b0.val
  let g' := shiftK_fn k g
  have hb' : ∀ i < 4, ∀ j < 4, g' i j < 4 := fun _ _ _ _ => Nat.mod_lt _ (by decide)
  have hg' : GoodRect 4 4 g' := goodRect_shiftK k hb hg
  have hne_b1 : (b1 - b0).val ≠ 0 := fun e => h_b0_b1 (sub_eq_zero.mp (Fin.ext e)).symm
  have e_0_1 : g' 0 1 = 0 := by simp [g', shiftK_fn, h0_1, k]
  have e_0_2 : g' 0 2 = 0 := by simp [g', shiftK_fn, h0_2, k]
  have e_0_3 : g' 0 3 = 0 := by simp [g', shiftK_fn, h0_3, k]
  have e_1_1 : g' 1 1 = 0 := by simp [g', shiftK_fn, h1_1, k]
  have e_1_2 : g' 1 2 = 0 := by simp [g', shiftK_fn, h1_2, k]
  have e_1_3 : g' 1 3 = (b1 - b0).val := by simp [g', shiftK_fn, h1_3, k, sub_val_eq]
  have e_2_1 : g' 2 1 = 0 := by simp [g', shiftK_fn, h2_1, k]
  have e_2_2 : g' 2 2 = (b1 - b0).val := by simp [g', shiftK_fn, h2_2, k, sub_val_eq]
  have e_2_3 : g' 2 3 = (b1 - b0).val := by simp [g', shiftK_fn, h2_3, k, sub_val_eq]
  have e_3_2 : g' 3 2 = (b1 - b0).val := by simp [g', shiftK_fn, h3_2, k, sub_val_eq]
  have e_3_3 : g' 3 3 = (b1 - b0).val := by simp [g', shiftK_fn, h3_3, k, sub_val_eq]
  have h := BL0_4x4_kernel_true
  unfold BL0_4x4_kernel at h
  have h := all3ne_elim h (b1 - b0).isLt hne_b1
  have h := s1 h (by simp only [Bool.and_eq_true]; exact ⟨⟨⟨⟨(by have t := u2 hg' 0 1; rw [e_0_1, e_0_2, e_0_3, e_1_3, e_1_2, e_1_1] at t; exact t), (by have t := u2 hg' 1 1; rw [e_1_1, e_1_2, e_1_3, e_2_3, e_2_2, e_2_1] at t; exact t)⟩, (by have t := u3 hg' 0 1; rw [e_0_1, e_0_2, e_1_2, e_2_2, e_2_1, e_1_1] at t; exact t)⟩, (by have t := u3 hg' 0 2; rw [e_0_2, e_0_3, e_1_3, e_2_3, e_2_2, e_1_2] at t; exact t)⟩, (by have t := u3 hg' 1 2; rw [e_1_2, e_1_3, e_2_3, e_3_3, e_3_2, e_2_2] at t; exact t)⟩)
  have h := a4 h hb' 1 0
  have h := a4 h hb' 2 0
  have h := s1 h (by have t := u2 hg' 1 0; rw [e_1_1, e_1_2, e_2_2, e_2_1] at t; exact t)
  have h := a4 h hb' 3 1
  have h := s2 h (by have t := u2 hg' 2 1; rw [e_2_1, e_2_2, e_2_3, e_3_3, e_3_2] at t; exact t) (by have t := u3 hg' 1 1; rw [e_1_1, e_1_2, e_2_2, e_3_2, e_2_1] at t; exact t)
  have h := a4 h hb' 3 0
  have h := s2 h (by have t := u2 hg' 2 0; rw [e_2_1, e_2_2, e_3_2] at t; exact t) (by have t := u3 hg' 1 0; rw [e_1_1, e_2_1] at t; exact t)
  have h := a4 h hb' 0 0
  have h := s2 h (by have t := u2 hg' 0 0; rw [e_0_1, e_0_2, e_1_2, e_1_1] at t; exact t) (by have t := u3 hg' 0 0; rw [e_0_1, e_1_1, e_2_1] at t; exact t)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hc0 := hb 1 (by omega) 0 (by omega)
  have hbv0 := b0.isLt
  have hc1 := hb 2 (by omega) 0 (by omega)
  have hbv1 := b0.isLt
  have hsb := b0.isLt
  simp only [g', shiftK_fn, k] at h
  exact ⟨(by have t := h.1; omega), (by have t := h.2; omega)⟩

def BL0_bot_4x4_kernel : Bool :=
  all4 fun b1 =>
  all3ne b1 fun b2 =>
  if !(ups6 b1 b1 b1 b2 b1 b1 && ups6 b1 b1 b2 b2 b2 b1 && ups6 b1 b2 b2 b2 b2 b2 && ups6 b1 b1 b2 b2 b2 b1 && ups6 b1 b2 b2 b2 b2 b2) then true else
  all4 fun z2 =>
  if !(ups6 b1 b1 b2 b2 b2 z2 && ups6 b1 b1 b1 b2 z2 b1) then true else
  all4 fun g3 =>
  all4 fun g2 =>
  if !(ups6 b1 b1 b2 g3 g2 z2) then true else
  all4 fun g4 =>
  if !(ups6 z2 b2 b2 g4 g3 g2 && ups6 b1 b2 b2 g4 g3 b2) then true else
  all4 fun g5 =>
  if !(ups6 b2 b2 b2 g5 g4 g3 && ups6 b2 b2 b2 g5 g4 b2) then true else
  (g3 == b2) && (g4 == b2)

lemma BL0_bot_4x4_kernel_true : BL0_bot_4x4_kernel = true := by decide

lemma BL0_bot_4x4_rect {g : ℕ → ℕ → ℕ} (hb : ∀ i < 4, ∀ j < 4, g i j < 4) (hg : GoodRect 4 4 g)
    {b1 b2 : Fin 4} (h_b1_b2 : b1 ≠ b2)
    (h0_0 : g 0 0 = b1.val) (h0_1 : g 0 1 = b1.val) (h0_2 : g 0 2 = b1.val) (h0_3 : g 0 3 = b2.val) (h1_0 : g 1 0 = b1.val) (h1_1 : g 1 1 = b1.val) (h1_2 : g 1 2 = b2.val) (h1_3 : g 1 3 = b2.val) (h2_1 : g 2 1 = b2.val) (h2_2 : g 2 2 = b2.val) (h2_3 : g 2 3 = b2.val) :
    g 3 1 = b2.val ∧ g 3 2 = b2.val := by
  have h := BL0_bot_4x4_kernel_true
  unfold BL0_bot_4x4_kernel at h
  have h := all4_elim h b1.isLt
  have h := all3ne_elim h b2.isLt (fun e => h_b1_b2 (Fin.ext e.symm))
  have h := s1 h (by simp only [Bool.and_eq_true]; exact ⟨⟨⟨⟨(by have t := u2 hg 0 0; rw [h0_0, h0_1, h0_2, h1_2, h1_1, h1_0] at t; exact t), (by have t := u2 hg 0 1; rw [h0_1, h0_2, h0_3, h1_3, h1_2, h1_1] at t; exact t)⟩, (by have t := u2 hg 1 1; rw [h1_1, h1_2, h1_3, h2_3, h2_2, h2_1] at t; exact t)⟩, (by have t := u3 hg 0 1; rw [h0_1, h0_2, h1_2, h2_2, h2_1, h1_1] at t; exact t)⟩, (by have t := u3 hg 0 2; rw [h0_2, h0_3, h1_3, h2_3, h2_2, h1_2] at t; exact t)⟩)
  have h := a4 h hb 2 0
  have h := s2 h (by have t := u2 hg 1 0; rw [h1_0, h1_1, h1_2, h2_2, h2_1] at t; exact t) (by have t := u3 hg 0 0; rw [h0_0, h0_1, h1_1, h2_1, h1_0] at t; exact t)
  have h := a4 h hb 3 1
  have h := a4 h hb 3 0
  have h := s1 h (by have t := u3 hg 1 0; rw [h1_0, h1_1, h2_1] at t; exact t)
  have h := a4 h hb 3 2
  have h := s2 h (by have t := u2 hg 2 0; rw [h2_1, h2_2] at t; exact t) (by have t := u3 hg 1 1; rw [h1_1, h1_2, h2_2, h2_1] at t; exact t)
  have h := a4 h hb 3 3
  have h := s2 h (by have t := u2 hg 2 1; rw [h2_1, h2_2, h2_3] at t; exact t) (by have t := u3 hg 1 2; rw [h1_2, h1_3, h2_3, h2_2] at t; exact t)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

def BL1_4x4_kernel : Bool :=
  all3ne 0 fun b1 =>
  all3ne b1 fun b2 =>
  if !(ups6 0 0 b1 b1 b1 0 && ups6 0 b1 b1 b1 b1 b1 && ups6 0 0 b1 b1 b1 0 && ups6 0 b1 b1 b1 b1 b1 && ups6 b1 b1 b1 b2 b1 b1) then true else
  all4 fun x0 =>
  all4 fun x1 =>
  if !(ups6 x0 0 0 b1 0 x1) then true else
  all4 fun x2 =>
  if !(ups6 x1 0 b1 b1 b1 x2 && ups6 x0 0 0 b1 x2 x1) then true else
  all4 fun y3 =>
  if !(ups6 b1 b1 b1 b2 b1 y3 && ups6 0 b1 b1 b1 y3 b1) then true else
  all4 fun x3 =>
  if !(ups6 x2 b1 b1 b1 y3 x3 && ups6 x1 0 b1 y3 x3 x2) then true else
  (x0 == 0) && (x1 == 0) && (y3 == b1)

set_option maxHeartbeats 1000000 in
lemma BL1_4x4_kernel_true : BL1_4x4_kernel = true := by decide

set_option maxHeartbeats 800000 in
lemma BL1_4x4_rect {g : ℕ → ℕ → ℕ} (hb : ∀ i < 4, ∀ j < 4, g i j < 4) (hg : GoodRect 4 4 g)
    {b0 b1 b2 : Fin 4} (h_b0_b1 : b0 ≠ b1) (h_b1_b2 : b1 ≠ b2)
    (h0_1 : g 0 1 = b0.val) (h0_2 : g 0 2 = b0.val) (h0_3 : g 0 3 = b1.val) (h1_1 : g 1 1 = b0.val) (h1_2 : g 1 2 = b1.val) (h1_3 : g 1 3 = b1.val) (h2_1 : g 2 1 = b1.val) (h2_2 : g 2 2 = b1.val) (h2_3 : g 2 3 = b1.val) (h3_2 : g 3 2 = b1.val) (h3_3 : g 3 3 = b2.val) :
    g 0 0 = b0.val ∧ g 1 0 = b0.val ∧ g 3 1 = b1.val := by
  let k := 4 - b0.val
  let g' := shiftK_fn k g
  have hb' : ∀ i < 4, ∀ j < 4, g' i j < 4 := fun _ _ _ _ => Nat.mod_lt _ (by decide)
  have hg' : GoodRect 4 4 g' := goodRect_shiftK k hb hg
  have hne_b1 : (b1 - b0).val ≠ 0 := fun e => h_b0_b1 (sub_eq_zero.mp (Fin.ext e)).symm
  have hne_b2 : (b2 - b0).val ≠ (b1 - b0).val := fun e => h_b1_b2 (sub_left_inj.mp (Fin.ext e)).symm
  have e_0_1 : g' 0 1 = 0 := by simp [g', shiftK_fn, h0_1, k]
  have e_0_2 : g' 0 2 = 0 := by simp [g', shiftK_fn, h0_2, k]
  have e_0_3 : g' 0 3 = (b1 - b0).val := by simp [g', shiftK_fn, h0_3, k, sub_val_eq]
  have e_1_1 : g' 1 1 = 0 := by simp [g', shiftK_fn, h1_1, k]
  have e_1_2 : g' 1 2 = (b1 - b0).val := by simp [g', shiftK_fn, h1_2, k, sub_val_eq]
  have e_1_3 : g' 1 3 = (b1 - b0).val := by simp [g', shiftK_fn, h1_3, k, sub_val_eq]
  have e_2_1 : g' 2 1 = (b1 - b0).val := by simp [g', shiftK_fn, h2_1, k, sub_val_eq]
  have e_2_2 : g' 2 2 = (b1 - b0).val := by simp [g', shiftK_fn, h2_2, k, sub_val_eq]
  have e_2_3 : g' 2 3 = (b1 - b0).val := by simp [g', shiftK_fn, h2_3, k, sub_val_eq]
  have e_3_2 : g' 3 2 = (b1 - b0).val := by simp [g', shiftK_fn, h3_2, k, sub_val_eq]
  have e_3_3 : g' 3 3 = (b2 - b0).val := by simp [g', shiftK_fn, h3_3, k, sub_val_eq]
  have h := BL1_4x4_kernel_true
  unfold BL1_4x4_kernel at h
  have h := all3ne_elim h (b1 - b0).isLt hne_b1
  have h := all3ne_elim h (b2 - b0).isLt hne_b2
  have h := s1 h (by simp only [Bool.and_eq_true]; exact ⟨⟨⟨⟨(by have t := u2 hg' 0 1; rw [e_0_1, e_0_2, e_0_3, e_1_3, e_1_2, e_1_1] at t; exact t), (by have t := u2 hg' 1 1; rw [e_1_1, e_1_2, e_1_3, e_2_3, e_2_2, e_2_1] at t; exact t)⟩, (by have t := u3 hg' 0 1; rw [e_0_1, e_0_2, e_1_2, e_2_2, e_2_1, e_1_1] at t; exact t)⟩, (by have t := u3 hg' 0 2; rw [e_0_2, e_0_3, e_1_3, e_2_3, e_2_2, e_1_2] at t; exact t)⟩, (by have t := u3 hg' 1 2; rw [e_1_2, e_1_3, e_2_3, e_3_3, e_3_2, e_2_2] at t; exact t)⟩)
  have h := a4 h hb' 0 0
  have h := a4 h hb' 1 0
  have h := s1 h (by have t := u2 hg' 0 0; rw [e_0_1, e_0_2, e_1_2, e_1_1] at t; exact t)
  have h := a4 h hb' 2 0
  have h := s2 h (by have t := u2 hg' 1 0; rw [e_1_1, e_1_2, e_2_2, e_2_1] at t; exact t) (by have t := u3 hg' 0 0; rw [e_0_1, e_1_1, e_2_1] at t; exact t)
  have h := a4 h hb' 3 1
  have h := s2 h (by have t := u2 hg' 2 1; rw [e_2_1, e_2_2, e_2_3, e_3_3, e_3_2] at t; exact t) (by have t := u3 hg' 1 1; rw [e_1_1, e_1_2, e_2_2, e_3_2, e_2_1] at t; exact t)
  have h := a4 h hb' 3 0
  have h := s2 h (by have t := u2 hg' 2 0; rw [e_2_1, e_2_2, e_3_2] at t; exact t) (by have t := u3 hg' 1 0; rw [e_1_1, e_2_1] at t; exact t)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hc0 := hb 0 (by omega) 0 (by omega)
  have hbv0 := b0.isLt
  have hc1 := hb 1 (by omega) 0 (by omega)
  have hbv1 := b0.isLt
  have hc2 := hb 3 (by omega) 1 (by omega)
  have hbv2 := b1.isLt
  have hsb := b0.isLt
  simp only [g', shiftK_fn, k] at h
  have heq2 : (g 3 1 + (4 - b0.val)) % 4 = (b1.val + (4 - b0.val)) % 4 := by rw [h.2, sub_val_eq]
  exact ⟨(by have t := h.1.1; omega), (by have t := h.1.2; omega), (by omega)⟩

def BL1_bot_3x4_kernel : Bool :=
  all4 fun b2 =>
  all3ne b2 fun b3 =>
  if !(ups6 b2 b2 b2 b3 b2 b2 && ups6 b2 b2 b3 b3 b3 b2) then true else
  all4 fun g3 =>
  all4 fun g4 =>
  if !(ups6 b2 b2 b2 g4 g3 b2) then true else
  all4 fun g5 =>
  if !(ups6 b2 b2 b3 g5 g4 g3 && ups6 b2 b2 b3 g5 g4 b2) then true else
  all4 fun g6 =>
  if !(ups6 b2 b3 b3 g6 g5 g4 && ups6 b2 b3 b3 g6 g5 b3) then true else
  (g5 == b3) && (g6 == b3)

lemma BL1_bot_3x4_kernel_true : BL1_bot_3x4_kernel = true := by decide

lemma BL1_bot_3x4_rect {g : ℕ → ℕ → ℕ} (hb : ∀ i < 3, ∀ j < 4, g i j < 4) (hg : GoodRect 3 4 g)
    {b2 b3 : Fin 4} (h_b2_b3 : b2 ≠ b3)
    (h0_0 : g 0 0 = b2.val) (h0_1 : g 0 1 = b2.val) (h0_2 : g 0 2 = b2.val) (h0_3 : g 0 3 = b3.val) (h1_0 : g 1 0 = b2.val) (h1_1 : g 1 1 = b2.val) (h1_2 : g 1 2 = b3.val) (h1_3 : g 1 3 = b3.val) :
    g 2 2 = b3.val ∧ g 2 3 = b3.val := by
  have h := BL1_bot_3x4_kernel_true
  unfold BL1_bot_3x4_kernel at h
  have h := all4_elim h b2.isLt
  have h := all3ne_elim h b3.isLt (fun e => h_b2_b3 (Fin.ext e.symm))
  have h := s2 h (by have t := u2 hg 0 0; rw [h0_0, h0_1, h0_2, h1_2, h1_1, h1_0] at t; exact t) (by have t := u2 hg 0 1; rw [h0_1, h0_2, h0_3, h1_3, h1_2, h1_1] at t; exact t)
  have h := a4 h hb 2 0
  have h := a4 h hb 2 1
  have h := s1 h (by have t := u3 hg 0 0; rw [h0_0, h0_1, h1_1, h1_0] at t; exact t)
  have h := a4 h hb 2 2
  have h := s2 h (by have t := u2 hg 1 0; rw [h1_0, h1_1, h1_2] at t; exact t) (by have t := u3 hg 0 1; rw [h0_1, h0_2, h1_2, h1_1] at t; exact t)
  have h := a4 h hb 2 3
  have h := s2 h (by have t := u2 hg 1 1; rw [h1_1, h1_2, h1_3] at t; exact t) (by have t := u3 hg 0 2; rw [h0_2, h0_3, h1_3, h1_2] at t; exact t)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

def BL2_3x4_kernel : Bool :=
  all3ne 0 fun b1 =>
  if !(ups6 0 0 b1 b1 b1 0 && ups6 0 b1 b1 b1 b1 b1 && ups6 0 0 b1 b1 b1 0 && ups6 0 b1 b1 b1 b1 b1) then true else
  all4 fun x0 =>
  all4 fun x1 =>
  if !(ups6 x0 0 0 b1 0 x1) then true else
  all4 fun x2 =>
  if !(ups6 x1 0 b1 b1 b1 x2 && ups6 x0 0 0 b1 x2 x1) then true else
  (x0 == 0) && (x1 == 0)

lemma BL2_3x4_kernel_true : BL2_3x4_kernel = true := by decide

lemma BL2_3x4_rect {g : ℕ → ℕ → ℕ} (hb : ∀ i < 3, ∀ j < 4, g i j < 4) (hg : GoodRect 3 4 g)
    {b0 b1 : Fin 4} (h_b0_b1 : b0 ≠ b1)
    (h0_1 : g 0 1 = b0.val) (h0_2 : g 0 2 = b0.val) (h0_3 : g 0 3 = b1.val) (h1_1 : g 1 1 = b0.val) (h1_2 : g 1 2 = b1.val) (h1_3 : g 1 3 = b1.val) (h2_1 : g 2 1 = b1.val) (h2_2 : g 2 2 = b1.val) (h2_3 : g 2 3 = b1.val) :
    g 0 0 = b0.val ∧ g 1 0 = b0.val := by
  let k := 4 - b0.val
  let g' := shiftK_fn k g
  have hb' : ∀ i < 3, ∀ j < 4, g' i j < 4 := fun _ _ _ _ => Nat.mod_lt _ (by decide)
  have hg' : GoodRect 3 4 g' := goodRect_shiftK k hb hg
  have hne_b1 : (b1 - b0).val ≠ 0 := fun e => h_b0_b1 (sub_eq_zero.mp (Fin.ext e)).symm
  have e_0_1 : g' 0 1 = 0 := by simp [g', shiftK_fn, h0_1, k]
  have e_0_2 : g' 0 2 = 0 := by simp [g', shiftK_fn, h0_2, k]
  have e_0_3 : g' 0 3 = (b1 - b0).val := by simp [g', shiftK_fn, h0_3, k, sub_val_eq]
  have e_1_1 : g' 1 1 = 0 := by simp [g', shiftK_fn, h1_1, k]
  have e_1_2 : g' 1 2 = (b1 - b0).val := by simp [g', shiftK_fn, h1_2, k, sub_val_eq]
  have e_1_3 : g' 1 3 = (b1 - b0).val := by simp [g', shiftK_fn, h1_3, k, sub_val_eq]
  have e_2_1 : g' 2 1 = (b1 - b0).val := by simp [g', shiftK_fn, h2_1, k, sub_val_eq]
  have e_2_2 : g' 2 2 = (b1 - b0).val := by simp [g', shiftK_fn, h2_2, k, sub_val_eq]
  have e_2_3 : g' 2 3 = (b1 - b0).val := by simp [g', shiftK_fn, h2_3, k, sub_val_eq]
  have h := BL2_3x4_kernel_true
  unfold BL2_3x4_kernel at h
  have h := all3ne_elim h (b1 - b0).isLt hne_b1
  have h := s1 h (by simp only [Bool.and_eq_true]; exact ⟨⟨⟨(by have t := u2 hg' 0 1; rw [e_0_1, e_0_2, e_0_3, e_1_3, e_1_2, e_1_1] at t; exact t), (by have t := u2 hg' 1 1; rw [e_1_1, e_1_2, e_1_3, e_2_3, e_2_2, e_2_1] at t; exact t)⟩, (by have t := u3 hg' 0 1; rw [e_0_1, e_0_2, e_1_2, e_2_2, e_2_1, e_1_1] at t; exact t)⟩, (by have t := u3 hg' 0 2; rw [e_0_2, e_0_3, e_1_3, e_2_3, e_2_2, e_1_2] at t; exact t)⟩)
  have h := a4 h hb' 0 0
  have h := a4 h hb' 1 0
  have h := s1 h (by have t := u2 hg' 0 0; rw [e_0_1, e_0_2, e_1_2, e_1_1] at t; exact t)
  have h := a4 h hb' 2 0
  have h := s2 h (by have t := u2 hg' 1 0; rw [e_1_1, e_1_2, e_2_2, e_2_1] at t; exact t) (by have t := u3 hg' 0 0; rw [e_0_1, e_1_1, e_2_1] at t; exact t)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hc0 := hb 0 (by omega) 0 (by omega)
  have hbv0 := b0.isLt
  have hc1 := hb 1 (by omega) 0 (by omega)
  have hbv1 := b0.isLt
  have hsb := b0.isLt
  simp only [g', shiftK_fn, k] at h
  exact ⟨(by have t := h.1; omega), (by have t := h.2; omega)⟩

def BL2_bot_3x4_kernel : Bool :=
  all4 fun b2 =>
  all3ne b2 fun b3 =>
  if !(ups6 b2 b2 b3 b3 b3 b2) then true else
  all4 fun rB2 =>
  if !(ups6 b2 b2 b2 b3 b2 rB2) then true else
  all4 fun g2 =>
  all4 fun g3 =>
  if !(ups6 b2 b2 b2 g3 g2 rB2) then true else
  all4 fun g4 =>
  if !(ups6 rB2 b2 b3 g4 g3 g2 && ups6 b2 b2 b3 g4 g3 b2) then true else
  all4 fun g5 =>
  if !(ups6 b2 b3 b3 g5 g4 g3 && ups6 b2 b3 b3 g5 g4 b3) then true else
  (g4 == b3) && (g5 == b3)

lemma BL2_bot_3x4_kernel_true : BL2_bot_3x4_kernel = true := by decide

lemma BL2_bot_3x4_rect {g : ℕ → ℕ → ℕ} (hb : ∀ i < 3, ∀ j < 4, g i j < 4) (hg : GoodRect 3 4 g)
    {b2 b3 : Fin 4} (h_b2_b3 : b2 ≠ b3)
    (h0_0 : g 0 0 = b2.val) (h0_1 : g 0 1 = b2.val) (h0_2 : g 0 2 = b2.val) (h0_3 : g 0 3 = b3.val) (h1_1 : g 1 1 = b2.val) (h1_2 : g 1 2 = b3.val) (h1_3 : g 1 3 = b3.val) :
    g 2 2 = b3.val ∧ g 2 3 = b3.val := by
  have h := BL2_bot_3x4_kernel_true
  unfold BL2_bot_3x4_kernel at h
  have h := all4_elim h b2.isLt
  have h := all3ne_elim h b3.isLt (fun e => h_b2_b3 (Fin.ext e.symm))
  have h := s1 h (by have t := u2 hg 0 1; rw [h0_1, h0_2, h0_3, h1_3, h1_2, h1_1] at t; exact t)
  have h := a4 h hb 1 0
  have h := s1 h (by have t := u2 hg 0 0; rw [h0_0, h0_1, h0_2, h1_2, h1_1] at t; exact t)
  have h := a4 h hb 2 0
  have h := a4 h hb 2 1
  have h := s1 h (by have t := u3 hg 0 0; rw [h0_0, h0_1, h1_1] at t; exact t)
  have h := a4 h hb 2 2
  have h := s2 h (by have t := u2 hg 1 0; rw [h1_1, h1_2] at t; exact t) (by have t := u3 hg 0 1; rw [h0_1, h0_2, h1_2, h1_1] at t; exact t)
  have h := a4 h hb 2 3
  have h := s2 h (by have t := u2 hg 1 1; rw [h1_1, h1_2, h1_3] at t; exact t) (by have t := u3 hg 0 2; rw [h0_2, h0_3, h1_3, h1_2] at t; exact t)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

def inArc_row0_kernel : Bool :=
  all4 fun b1 => all3ne b1 fun b2 => all4 fun x =>
  if !(inArc x b2 b1) then true else
  ups6 b1 b1 x b2 b1 b1 && ups6 b1 x b2 b2 b2 b1 && ups6 x b2 b2 b2 b2 b2

lemma inArc_row0_kernel_true : inArc_row0_kernel = true := by decide

lemma inArc_ups6_row0 {b1 b2 x : Fin 4} (h12 : b1 ≠ b2) (hx : inArc x.val b2.val b1.val = true) :
    ups6 b1.val b1.val x.val b2.val b1.val b1.val = true ∧
    ups6 b1.val x.val b2.val b2.val b2.val b1.val = true ∧
    ups6 x.val b2.val b2.val b2.val b2.val b2.val = true := by
  have h := inArc_row0_kernel_true
  unfold inArc_row0_kernel at h
  have h := all4_elim h b1.isLt
  have h := all3ne_elim h b2.isLt (fun e => h12 (Fin.ext e.symm))
  have h := all4_elim h x.isLt
  have hs := s1 h hx
  simp only [Bool.and_eq_true] at hs
  exact ⟨hs.1.1, hs.1.2, hs.2⟩

def inArc_bot_kernel : Bool :=
  all4 fun b1 => all3ne b1 fun b2 => all4 fun x =>
  if !(inArc x b1 b2) then true else
  ups6 b1 b1 b1 x b1 b1 && ups6 b1 b1 b2 b2 x b1 && ups6 b1 b2 b2 b2 b2 x

lemma inArc_bot_kernel_true : inArc_bot_kernel = true := by decide

lemma inArc_ups6_bot {b1 b2 x : Fin 4} (h12 : b1 ≠ b2) (hx : inArc x.val b1.val b2.val = true) :
    ups6 b1.val b1.val b1.val x.val b1.val b1.val = true ∧
    ups6 b1.val b1.val b2.val b2.val x.val b1.val = true ∧
    ups6 b1.val b2.val b2.val b2.val b2.val x.val = true := by
  have h := inArc_bot_kernel_true
  unfold inArc_bot_kernel at h
  have h := all4_elim h b1.isLt
  have h := all3ne_elim h b2.isLt (fun e => h12 (Fin.ext e.symm))
  have h := all4_elim h x.isLt
  have hs := s1 h hx
  simp only [Bool.and_eq_true] at hs
  exact ⟨hs.1.1, hs.1.2, hs.2⟩

def bNatOf {R C : ℕ} (v : Rect R C) (tL : Fin 3) (m : ℕ) : Fin 4 :=
  ⟨fDiag v (if m = 0 then LStart R tL + 2 else LStart R tL + 3 * m), fDiag_lt4 v _⟩

lemma pLOfType_jump_iff {R : ℕ} (_hR : 7 ≤ R) (tL : Fin 3) (m r : ℕ) :
    (LStart R tL + 3 * m + r) % 3 = (pLOfType R tL).val ↔ r % 3 = 2 := by
  rcases (show tL = 0 ∨ tL = 1 ∨ tL = 2 by fin_cases tL <;> simp) with rfl | rfl | rfl <;>
    simp [LStart, pLOfType] <;> omega

lemma fDiag_eq_bNat {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C}
    {tL : Fin 3} (hp : HasPhase v (pLOfType R tL)) {k : ℕ}
    (hk1 : max 2 (LStart R tL) ≤ k) (hk2 : k ≤ R + C - 4) :
    fDiag v k = (bNatOf v tL ((k - LStart R tL) / 3)).val := by
  dsimp only [bNatOf]
  let m := (k - LStart R tL) / 3
  let r := (k - LStart R tL) % 3
  have hkr : k = LStart R tL + 3 * m + r := by dsimp [m, r]; omega
  have hr2 : r ≤ 2 := by dsimp [r]; omega
  by_cases hmz : m = 0
  · rw [if_pos hmz]
    have hle : k ≤ LStart R tL + 2 := by rw [hkr, hmz]; omega
    have hno : ∀ x, k ≤ x → x < LStart R tL + 2 → x % 3 ≠ (pLOfType R tL).val := by
      intro x hx1 hx2 hmod
      have hx_eq : x = LStart R tL + 3 * 0 + (x - LStart R tL) := by omega
      rw [hx_eq] at hmod
      have := (pLOfType_jump_iff hR tL 0 (x - LStart R tL)).mp hmod
      omega
    have htop : LStart R tL + 2 + 4 ≤ R + C := by
      rcases (show tL = 0 ∨ tL = 1 ∨ tL = 2 by fin_cases tL <;> simp) with rfl | rfl | rfl <;>
        simp [LStart] <;> omega
    exact (fDiag_const_band hp (by omega) hle htop hno).symm
  · rw [if_neg hmz]
    have ha1 : 2 ≤ LStart R tL + 3 * ((k - LStart R tL) / 3) := by omega
    have hno : ∀ x, LStart R tL + 3 * ((k - LStart R tL) / 3) ≤ x → x < k → x % 3 ≠ (pLOfType R tL).val := by
      intro x hx1 hx2 hmod
      have hx_eq : x = LStart R tL + 3 * ((k - LStart R tL) / 3) + (x - (LStart R tL + 3 * ((k - LStart R tL) / 3))) := by omega
      rw [hx_eq] at hmod
      have := (pLOfType_jump_iff hR tL ((k - LStart R tL) / 3) (x - (LStart R tL + 3 * ((k - LStart R tL) / 3)))).mp hmod
      omega
    have he := fDiag_const_band hp ha1 (by omega) (by omega) hno
    exact he

lemma bNatOf_ne {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C}
    {tL : Fin 3} (hp : HasPhase v (pLOfType R tL)) {m : ℕ} (hm : m + 1 < nBlks R C tL) :
    bNatOf v tL m ≠ bNatOf v tL (m + 1) := by
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hk_end : LStart R tL + 3 * m + 2 ≤ R + C - 5 := by
    have h1 := hba.2.2.2.2.2.2.2.2.2 _ (le_refl _)
    rw [← hba.2.2.2.2.2.2.2.2.1] at h1
    omega
  have e1 : (bNatOf v tL m).val = fDiag v (LStart R tL + 3 * m + 2) := by
    rw [fDiag_eq_bNat hR hRC hp (by omega) (by omega)]
    have hdiv : (LStart R tL + 3 * m + 2 - LStart R tL) / 3 = m := by omega
    rw [hdiv]
  have e2 : (bNatOf v tL (m + 1)).val = fDiag v (LStart R tL + 3 * m + 3) := by
    rw [fDiag_eq_bNat hR hRC hp (by omega) (by omega)]
    have hdiv : (LStart R tL + 3 * m + 3 - LStart R tL) / 3 = m + 1 := by omega
    rw [hdiv]
  intro heq
  apply fDiag_jump hp (by omega : 2 ≤ LStart R tL + 3 * m + 2) (by omega)
    ((pLOfType_jump_iff hR tL m 2).mpr rfl)
  rw [← e1, ← e2, heq]

lemma ent_InDm_eq {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    {tL : Fin 3} (hp : HasPhase v (pLOfType R tL)) {i j : ℕ} (hij : InDm R C i j)
    (hk1 : LStart R tL ≤ i + j) (hk2 : i + j ≤ R + C - 4) :
    ent v i j = (bNatOf v tL ((i + j - LStart R tL) / 3)).val := by
  have hk1' : max 2 (LStart R tL) ≤ i + j := by
    rcases hij with ⟨hi1, _, _, _, _, _⟩; exact max_le (by omega) hk1
  rw [diamond_diag (by omega) hRC (by omega) hv hij, fDiag_eq_bNat hR hRC hp hk1' hk2]

lemma goodRect_sub {R C H W : ℕ} {g : ℕ → ℕ → ℕ} (hg : GoodRect R C g)
    (r0 c0 : ℕ) (hr : r0 + H ≤ R) (hc : c0 + W ≤ C) :
    GoodRect H W (fun i j => g (r0 + i) (c0 + j)) :=
  hg.subgrid hr hc

lemma goodRect_of_goodR {R C : ℕ} {v : Rect R C} (hv : GoodR R C v) : GoodRect R C (ent v) := hv

lemma goodR_of_goodRect {R C : ℕ} (v : Rect R C) (hg : GoodRect R C (ent v)) : GoodR R C v := hg

lemma goodRect_rot180 {H W : ℕ} {g : ℕ → ℕ → ℕ} (hg : GoodRect H W g) :
    GoodRect H W (fun i j => g (H - 1 - i) (W - 1 - j)) := by
  refine ⟨fun {i j} hi hj => ?_, fun {i j} hi hj => ?_⟩
  · have h := hg.ups23 (i := H - 2 - i) (j := W - 3 - j) (by omega) (by omega)
    rw [← ups6_rot180] at h
    rw [← h]; congr 2 <;> omega
  · have h := hg.ups32 (i := H - 3 - i) (j := W - 2 - j) (by omega) (by omega)
    rw [← ups6_rot180] at h
    rw [← h]; congr 2 <;> omega

lemma goodRect_trans_neg {H W : ℕ} {g : ℕ → ℕ → ℕ} (hb : ∀ i < H, ∀ j < W, g i j < 4)
    (hg : GoodRect H W g) :
    GoodRect W H (fun i j => 3 - g j i) := by
  refine ⟨fun {i j} hi hj => ?_, fun {i j} hi hj => ?_⟩
  · have h := hg.ups32 (i := j) (j := i) (by omega) (by omega)
    rw [← ups6_rev _ _ _ _ _ _ (hb _ (by omega) _ (by omega)) (hb _ (by omega) _ (by omega))
      (hb _ (by omega) _ (by omega)) (hb _ (by omega) _ (by omega))
      (hb _ (by omega) _ (by omega)) (hb _ (by omega) _ (by omega))] at h
    exact h
  · have h := hg.ups23 (i := j) (j := i) (by omega) (by omega)
    rw [← ups6_rev _ _ _ _ _ _ (hb _ (by omega) _ (by omega)) (hb _ (by omega) _ (by omega))
      (hb _ (by omega) _ (by omega)) (hb _ (by omega) _ (by omega))
      (hb _ (by omega) _ (by omega)) (hb _ (by omega) _ (by omega))] at h
    exact h

def BL2_mid_4x4_kernel : Bool :=
  all4 fun b1 => all3ne b1 fun b2 => all3ne b2 fun b3 =>
  all4 fun x20 =>
  if !(ups6 b1 b1 b2 b2 b2 x20 && ups6 b1 b1 b1 b2 x20 b1) then true else
  all4 fun x31 =>
  if !(ups6 b2 b2 b2 b3 b2 x31 && ups6 b1 b2 b2 b2 x31 b2) then true else
  all4 fun x30 =>
  if !(ups6 x20 b2 b2 b2 x31 x30 && ups6 b1 b1 b2 x31 x30 x20) then true else
  x31 == b2

lemma BL2_mid_4x4_kernel_true : BL2_mid_4x4_kernel = true := by decide

lemma BL2_mid_4x4_rect {g : ℕ → ℕ → ℕ} (hb : ∀ i < 4, ∀ j < 4, g i j < 4) (hg : GoodRect 4 4 g)
    {b1 b2 b3 : Fin 4} (h12 : b1 ≠ b2) (h23 : b2 ≠ b3)
    (h00 : g 0 0 = b1.val) (h01 : g 0 1 = b1.val) (h02 : g 0 2 = b1.val) (h03 : g 0 3 = b2.val)
    (h10 : g 1 0 = b1.val) (h11 : g 1 1 = b1.val) (h12c : g 1 2 = b2.val) (h13 : g 1 3 = b2.val)
    (h21 : g 2 1 = b2.val) (h22 : g 2 2 = b2.val) (h23c : g 2 3 = b2.val)
    (h32 : g 3 2 = b2.val) (h33 : g 3 3 = b3.val) :
    g 3 1 = b2.val := by
  have h := BL2_mid_4x4_kernel_true
  unfold BL2_mid_4x4_kernel at h
  have h := all4_elim h b1.isLt
  have h := all3ne_elim h b2.isLt (fun e => h12 (Fin.ext e.symm))
  have h := all3ne_elim h b3.isLt (fun e => h23 (Fin.ext e.symm))
  have h := a4 h hb 2 0
  have h := s2 h (by have t := u2 hg 1 0; rw [h10, h11, h12c, h22, h21] at t; exact t)
    (by have t := u3 hg 0 0; rw [h00, h01, h11, h21, h10] at t; exact t)
  have h := a4 h hb 3 1
  have h := s2 h (by have t := u2 hg 2 1; rw [h21, h22, h23c, h33, h32] at t; exact t)
    (by have t := u3 hg 1 1; rw [h11, h12c, h22, h32, h21] at t; exact t)
  have h := a4 h hb 3 0
  have h := s2 h (by have t := u2 hg 2 0; rw [h21, h22, h32] at t; exact t)
    (by have t := u3 hg 1 0; rw [h10, h11, h21] at t; exact t)
  simp only [beq_iff_eq] at h
  exact h

def leftB0Free {R C : ℕ} (v : Rect R C) : FreeB8 :=
  (⟨3 - ent v (R - 2) 2, by have := ent_lt4 v (R - 2) 2; omega⟩,
   ⟨3 - ent v (R - 1) 2, by have := ent_lt4 v (R - 1) 2; omega⟩,
   ⟨3 - ent v (R - 3) 1, by have := ent_lt4 v (R - 3) 1; omega⟩,
   ⟨3 - ent v (R - 2) 1, by have := ent_lt4 v (R - 2) 1; omega⟩,
   ⟨3 - ent v (R - 1) 1, by have := ent_lt4 v (R - 1) 1; omega⟩,
   ⟨3 - ent v (R - 3) 0, by have := ent_lt4 v (R - 3) 0; omega⟩,
   ⟨3 - ent v (R - 2) 0, by have := ent_lt4 v (R - 2) 0; omega⟩,
   ⟨3 - ent v (R - 1) 0, by have := ent_lt4 v (R - 1) 0; omega⟩)

def leftA1Free {R C : ℕ} (v : Rect R C) : FreeA10 :=
  (⟨3 - ent v (R - 1) 4, by have := ent_lt4 v (R - 1) 4; omega⟩,
   ⟨3 - ent v (R - 1) 3, by have := ent_lt4 v (R - 1) 3; omega⟩,
   ⟨3 - ent v (R - 2) 2, by have := ent_lt4 v (R - 2) 2; omega⟩,
   ⟨3 - ent v (R - 1) 2, by have := ent_lt4 v (R - 1) 2; omega⟩,
   ⟨3 - ent v (R - 2) 1, by have := ent_lt4 v (R - 2) 1; omega⟩,
   ⟨3 - ent v (R - 1) 1, by have := ent_lt4 v (R - 1) 1; omega⟩,
   ⟨3 - ent v (R - 4) 0, by have := ent_lt4 v (R - 4) 0; omega⟩,
   ⟨3 - ent v (R - 3) 0, by have := ent_lt4 v (R - 3) 0; omega⟩,
   ⟨3 - ent v (R - 2) 0, by have := ent_lt4 v (R - 2) 0; omega⟩,
   ⟨3 - ent v (R - 1) 0, by have := ent_lt4 v (R - 1) 0; omega⟩)

def leftA2Free {R C : ℕ} (v : Rect R C) : FreeA10 :=
  (⟨ent v (R - 5) 0, ent_lt4 v _ _⟩,
   ⟨ent v (R - 4) 0, ent_lt4 v _ _⟩,
   ⟨ent v (R - 3) 1, ent_lt4 v _ _⟩,
   ⟨ent v (R - 3) 0, ent_lt4 v _ _⟩,
   ⟨ent v (R - 2) 1, ent_lt4 v _ _⟩,
   ⟨ent v (R - 2) 0, ent_lt4 v _ _⟩,
   ⟨ent v (R - 1) 3, ent_lt4 v _ _⟩,
   ⟨ent v (R - 1) 2, ent_lt4 v _ _⟩,
   ⟨ent v (R - 1) 1, ent_lt4 v _ _⟩,
   ⟨ent v (R - 1) 0, ent_lt4 v _ _⟩)

lemma val_three_sub (x : Fin 4) : (3 - x).val = 3 - x.val := by fin_cases x <;> rfl

lemma LeftEnd_0 {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    (hp : HasPhase v (pLOfType R 0)) :
    let b0 := bNatOf v 0 0; let b1 := bNatOf v 0 1; let b2 := bNatOf v 0 2
    TRB_pred ((3 - b1) - (3 - b0)).val ((3 - b2) - (3 - b0)).val
      ((leftB0Free v).1 - (3 - b0)).val ((leftB0Free v).2.1 - (3 - b0)).val
      ((leftB0Free v).2.2.1 - (3 - b0)).val ((leftB0Free v).2.2.2.1 - (3 - b0)).val
      ((leftB0Free v).2.2.2.2.1 - (3 - b0)).val ((leftB0Free v).2.2.2.2.2.1 - (3 - b0)).val
      ((leftB0Free v).2.2.2.2.2.2.1 - (3 - b0)).val ((leftB0Free v).2.2.2.2.2.2.2 - (3 - b0)).val = true ∧
    ent v (R - 5) 0 = b0.val ∧ ent v (R - 4) 0 = b0.val ∧
    ent v (R - 1) 3 = b2.val ∧ ent v (R - 1) 4 = b2.val := by
  dsimp only
  have hba := blk_arith hR hRC 0
  have hnB : 3 ≤ nBlks R C 0 := by
    have := hba.2.2.2.1; have := hba.2.2.2.2.2.1; dsimp [LLen] at *; omega
  have h01 : bNatOf v 0 0 ≠ bNatOf v 0 1 := bNatOf_ne hR hRC hp (by omega)
  have h12 : bNatOf v 0 1 ≠ bNatOf v 0 2 := bNatOf_ne hR hRC hp (by omega)
  have hgood : GoodRect R C (ent v) := goodRect_of_goodR hv.1
  have hdm : ∀ i j m, InDm R C i j → R - 5 + 3 * m ≤ i + j → i + j ≤ R - 5 + 3 * m + 2 →
      i + j ≤ R + C - 4 → ent v i j = (bNatOf v 0 m).val := by
    intro i j m hij h1 h2 hs
    have heq := ent_InDm_eq hR hRC hv hp hij (by simp [LStart]; omega) hs
    have hdiv : (i + j - LStart R 0) / 3 = m := by simp [LStart]; omega
    rwa [hdiv] at heq
  have eR6_1 := hdm (R - 6) 1 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR6_2 := hdm (R - 6) 2 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR6_3 := hdm (R - 6) 3 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR5_1 := hdm (R - 5) 1 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR5_2 := hdm (R - 5) 2 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR5_3 := hdm (R - 5) 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR4_1 := hdm (R - 4) 1 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR4_2 := hdm (R - 4) 2 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR4_3 := hdm (R - 4) 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR4_4 := hdm (R - 4) 4 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR4_5 := hdm (R - 4) 5 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR3_2 := hdm (R - 3) 2 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR3_3 := hdm (R - 3) 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR3_4 := hdm (R - 3) 4 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR3_5 := hdm (R - 3) 5 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR2_3 := hdm (R - 2) 3 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR2_4 := hdm (R - 2) 4 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR2_5 := hdm (R - 2) 5 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have hcol0 := BL0_4x4_rect (g := fun i j => ent v (R - 6 + i) j)
    (fun _ _ _ _ => ent_lt4 v _ _) (by simpa only [Nat.zero_add] using goodRect_sub hgood (H := 4) (W := 4) (R - 6) 0 (by omega) (by omega)) h01
    (by simpa [show R - 6 + 0 = R - 6 by omega] using eR6_1)
    (by simpa [show R - 6 + 0 = R - 6 by omega] using eR6_2)
    (by simpa [show R - 6 + 0 = R - 6 by omega] using eR6_3)
    (by simpa [show R - 6 + 1 = R - 5 by omega] using eR5_1)
    (by simpa [show R - 6 + 1 = R - 5 by omega] using eR5_2)
    (by simpa [show R - 6 + 1 = R - 5 by omega] using eR5_3)
    (by simpa [show R - 6 + 2 = R - 4 by omega] using eR4_1)
    (by simpa [show R - 6 + 2 = R - 4 by omega] using eR4_2)
    (by simpa [show R - 6 + 2 = R - 4 by omega] using eR4_3)
    (by simpa [show R - 6 + 3 = R - 3 by omega] using eR3_2)
    (by simpa [show R - 6 + 3 = R - 3 by omega] using eR3_3)
  have eR5_0 : ent v (R - 5) 0 = (bNatOf v 0 0).val := by simpa [show R - 6 + 1 = R - 5 by omega] using hcol0.1
  have eR4_0 : ent v (R - 4) 0 = (bNatOf v 0 0).val := by simpa [show R - 6 + 2 = R - 4 by omega] using hcol0.2
  have hbot := BL0_bot_4x4_rect (g := fun i j => ent v (R - 4 + i) (2 + j))
    (fun _ _ _ _ => ent_lt4 v _ _) (goodRect_sub hgood (H := 4) (W := 4) (R - 4) 2 (by omega) (by omega)) h12
    (by simpa [show R - 4 + 0 = R - 4 by omega] using eR4_2)
    (by simpa [show R - 4 + 0 = R - 4 by omega] using eR4_3)
    (by simpa [show R - 4 + 0 = R - 4 by omega] using eR4_4)
    (by simpa [show R - 4 + 0 = R - 4 by omega] using eR4_5)
    (by simpa [show R - 4 + 1 = R - 3 by omega] using eR3_2)
    (by simpa [show R - 4 + 1 = R - 3 by omega] using eR3_3)
    (by simpa [show R - 4 + 1 = R - 3 by omega] using eR3_4)
    (by simpa [show R - 4 + 1 = R - 3 by omega] using eR3_5)
    (by simpa [show R - 4 + 2 = R - 2 by omega] using eR2_3)
    (by simpa [show R - 4 + 2 = R - 2 by omega] using eR2_4)
    (by simpa [show R - 4 + 2 = R - 2 by omega] using eR2_5)
  have eR1_3 : ent v (R - 1) 3 = (bNatOf v 0 2).val := by simpa [show R - 4 + 3 = R - 1 by omega] using hbot.1
  have eR1_4 : ent v (R - 1) 4 = (bNatOf v 0 2).val := by simpa [show R - 4 + 3 = R - 1 by omega] using hbot.2
  refine ⟨?_, eR5_0, eR4_0, eR1_3, eR1_4⟩
  let gBL : ℕ → ℕ → ℕ := fun a b => 3 - ent v (R - 5 + b) a
  have hgBL : GoodRect 5 5 gBL := by
    have hsub : GoodRect 5 5 (fun i j => ent v (R - 5 + i) j) := by
      simpa only [Nat.zero_add] using goodRect_sub hgood (H := 5) (W := 5) (R - 5) 0 (by omega) (by omega)
    exact goodRect_trans_neg (fun _ _ _ _ => ent_lt4 v _ _) hsub
  exact TRB_to_pred (3 - bNatOf v 0 0) (3 - bNatOf v 0 1) (3 - bNatOf v 0 2) (leftB0Free v)
    (fun i _ j _ => by dsimp [gBL]; omega) hgBL
    (by simp [gBL, eR5_0, val_three_sub])
    (by simp [gBL, show R - 5 + 1 = R - 4 by omega, eR4_0, val_three_sub])
    (by simp [gBL, eR5_1, val_three_sub])
    (by simp [gBL, show R - 5 + 1 = R - 4 by omega, eR4_1, val_three_sub])
    (by simp [gBL, eR5_2, val_three_sub])
    (by simp [gBL, show R - 5 + 1 = R - 4 by omega, eR4_2, val_three_sub])
    (by simp [gBL, show R - 5 + 2 = R - 3 by omega, eR3_2, val_three_sub])
    (by simp [gBL, show R - 5 + 1 = R - 4 by omega, eR4_3, val_three_sub])
    (by simp [gBL, show R - 5 + 2 = R - 3 by omega, eR3_3, val_three_sub])
    (by simp [gBL, show R - 5 + 3 = R - 2 by omega, eR2_3, val_three_sub])
    (by simp [gBL, show R - 5 + 4 = R - 1 by omega, eR1_3, val_three_sub])
    (by simp [gBL, show R - 5 + 2 = R - 3 by omega, eR3_4, val_three_sub])
    (by simp [gBL, show R - 5 + 3 = R - 2 by omega, eR2_4, val_three_sub])
    (by simp [gBL, show R - 5 + 4 = R - 1 by omega, eR1_4, val_three_sub])
    (by simp [gBL, leftB0Free, show R - 5 + 3 = R - 2 by omega])
    (by simp [gBL, leftB0Free, show R - 5 + 4 = R - 1 by omega])
    (by simp [gBL, leftB0Free, show R - 5 + 2 = R - 3 by omega])
    (by simp [gBL, leftB0Free, show R - 5 + 3 = R - 2 by omega])
    (by simp [gBL, leftB0Free, show R - 5 + 4 = R - 1 by omega])
    (by simp [gBL, leftB0Free, show R - 5 + 2 = R - 3 by omega])
    (by simp [gBL, leftB0Free, show R - 5 + 3 = R - 2 by omega])
    (by simp [gBL, leftB0Free, show R - 5 + 4 = R - 1 by omega])

lemma LeftEnd_1 {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    (hp : HasPhase v (pLOfType R 1)) :
    let b0 := bNatOf v 1 0; let b1 := bNatOf v 1 1; let b2 := bNatOf v 1 2; let b3 := bNatOf v 1 3
    TRA_pred ((3 - b1) - (3 - b0)).val ((3 - b2) - (3 - b0)).val ((3 - b3) - (3 - b0)).val
      ((leftA1Free v).1 - (3 - b0)).val ((leftA1Free v).2.1 - (3 - b0)).val
      ((leftA1Free v).2.2.1 - (3 - b0)).val ((leftA1Free v).2.2.2.1 - (3 - b0)).val
      ((leftA1Free v).2.2.2.2.1 - (3 - b0)).val ((leftA1Free v).2.2.2.2.2.1 - (3 - b0)).val
      ((leftA1Free v).2.2.2.2.2.2.1 - (3 - b0)).val ((leftA1Free v).2.2.2.2.2.2.2.1 - (3 - b0)).val
      ((leftA1Free v).2.2.2.2.2.2.2.2.1 - (3 - b0)).val ((leftA1Free v).2.2.2.2.2.2.2.2.2 - (3 - b0)).val = true ∧
    ent v (R - 6) 0 = b0.val ∧ ent v (R - 5) 0 = b0.val ∧
    ent v (R - 3) 1 = b1.val ∧ ent v (R - 1) 5 = b3.val ∧ ent v (R - 1) 6 = b3.val := by
  dsimp only
  have hba := blk_arith hR hRC 1
  have hnB : 4 ≤ nBlks R C 1 := by
    have := hba.2.2.2.1; have := hba.2.2.2.2.2.1; dsimp [LLen] at *; omega
  have h01 : bNatOf v 1 0 ≠ bNatOf v 1 1 := bNatOf_ne hR hRC hp (by omega)
  have h12 : bNatOf v 1 1 ≠ bNatOf v 1 2 := bNatOf_ne hR hRC hp (by omega)
  have h23 : bNatOf v 1 2 ≠ bNatOf v 1 3 := bNatOf_ne hR hRC hp (by omega)
  have hgood : GoodRect R C (ent v) := goodRect_of_goodR hv.1
  have hdm : ∀ i j m, InDm R C i j → R - 6 + 3 * m ≤ i + j → i + j ≤ R - 6 + 3 * m + 2 →
      i + j ≤ R + C - 4 → ent v i j = (bNatOf v 1 m).val := by
    intro i j m hij h1 h2 hs
    have heq := ent_InDm_eq hR hRC hv hp hij (by simp [LStart]; omega) hs
    have hdiv : (i + j - LStart R 1) / 3 = m := by simp [LStart]; omega
    rwa [hdiv] at heq
  have eR6_1 := hdm (R - 6) 1 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR6_2 := hdm (R - 6) 2 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR6_3 := hdm (R - 6) 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR5_1 := hdm (R - 5) 1 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR5_2 := hdm (R - 5) 2 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR5_3 := hdm (R - 5) 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR4_1 := hdm (R - 4) 1 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR4_2 := hdm (R - 4) 2 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR4_3 := hdm (R - 4) 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR3_2 := hdm (R - 3) 2 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR3_3 := hdm (R - 3) 3 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR3_4 := hdm (R - 3) 4 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR3_5 := hdm (R - 3) 5 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR2_3 := hdm (R - 2) 3 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR2_4 := hdm (R - 2) 4 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR2_5 := hdm (R - 2) 5 3 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have hleft := BL1_4x4_rect (g := fun i j => ent v (R - 6 + i) j)
    (fun _ _ _ _ => ent_lt4 v _ _) (by simpa only [Nat.zero_add] using goodRect_sub hgood (H := 4) (W := 4) (R - 6) 0 (by omega) (by omega)) h01 h12
    (by simpa [show R - 6 + 0 = R - 6 by omega] using eR6_1)
    (by simpa [show R - 6 + 0 = R - 6 by omega] using eR6_2)
    (by simpa [show R - 6 + 0 = R - 6 by omega] using eR6_3)
    (by simpa [show R - 6 + 1 = R - 5 by omega] using eR5_1)
    (by simpa [show R - 6 + 1 = R - 5 by omega] using eR5_2)
    (by simpa [show R - 6 + 1 = R - 5 by omega] using eR5_3)
    (by simpa [show R - 6 + 2 = R - 4 by omega] using eR4_1)
    (by simpa [show R - 6 + 2 = R - 4 by omega] using eR4_2)
    (by simpa [show R - 6 + 2 = R - 4 by omega] using eR4_3)
    (by simpa [show R - 6 + 3 = R - 3 by omega] using eR3_2)
    (by simpa [show R - 6 + 3 = R - 3 by omega] using eR3_3)
  have eR6_0 : ent v (R - 6) 0 = (bNatOf v 1 0).val := by simpa [show R - 6 + 0 = R - 6 by omega] using hleft.1
  have eR5_0 : ent v (R - 5) 0 = (bNatOf v 1 0).val := by simpa [show R - 6 + 1 = R - 5 by omega] using hleft.2.1
  have eR3_1 : ent v (R - 3) 1 = (bNatOf v 1 1).val := by simpa [show R - 6 + 3 = R - 3 by omega] using hleft.2.2
  have hbot : ent v (R - 2) 6 = (bNatOf v 1 3).val ∧
      ent v (R - 1) 5 = (bNatOf v 1 3).val ∧ ent v (R - 1) 6 = (bNatOf v 1 3).val := by
    by_cases hC8 : 8 ≤ C
    · have eR3_6 := hdm (R - 3) 6 3 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
      have eR2_6 := hdm (R - 2) 6 3 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
      have hb := BL1_bot_3x4_rect (g := fun i j => ent v (R - 3 + i) (3 + j))
        (fun _ _ _ _ => ent_lt4 v _ _) (goodRect_sub hgood (H := 3) (W := 4) (R - 3) 3 (by omega) (by omega)) h23
        (by simpa [show R - 3 + 0 = R - 3 by omega] using eR3_3)
        (by simpa [show R - 3 + 0 = R - 3 by omega] using eR3_4)
        (by simpa [show R - 3 + 0 = R - 3 by omega] using eR3_5)
        (by simpa [show R - 3 + 0 = R - 3 by omega] using eR3_6)
        (by simpa [show R - 3 + 1 = R - 2 by omega] using eR2_3)
        (by simpa [show R - 3 + 1 = R - 2 by omega] using eR2_4)
        (by simpa [show R - 3 + 1 = R - 2 by omega] using eR2_5)
        (by simpa [show R - 3 + 1 = R - 2 by omega] using eR2_6)
      exact ⟨eR2_6,
             by simpa [show R - 3 + 2 = R - 1 by omega] using hb.1,
             by simpa [show R - 3 + 2 = R - 1 by omega] using hb.2⟩
    · have hC7 : C = 7 := by omega
      have hR7 : R = 7 := by omega
      subst hC7 hR7
      have ha := Am755_rect_shift (bNatOf v 1 1) (bNatOf v 1 2) (bNatOf v 1 3) h12 h23
        (g := fun i j => ent v (2 + i) (2 + j))
        (fun _ _ _ _ => ent_lt4 v _ _) (goodRect_sub hgood (H := 5) (W := 5) 2 2 (by omega) (by omega))
        (hdm 2 2 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        (hdm 2 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        (hdm 2 4 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        (hdm 3 2 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        (hdm 3 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        (hdm 3 4 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        (hdm 3 5 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        (hdm 4 2 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        (hdm 4 3 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        (hdm 4 4 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        (hdm 4 5 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        (hdm 5 3 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        (hdm 5 4 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        (hdm 5 5 3 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
      exact ⟨ha.1, ha.2.1, ha.2.2⟩
  refine ⟨?_, eR6_0, eR5_0, eR3_1, hbot.2.1, hbot.2.2⟩
  let gBL : ℕ → ℕ → ℕ := fun a b => 3 - ent v (R - 6 + b) a
  have hgBL : GoodRect 7 6 gBL := by
    have hsub : GoodRect 6 7 (fun i j => ent v (R - 6 + i) j) := by
      simpa only [Nat.zero_add] using goodRect_sub hgood (H := 6) (W := 7) (R - 6) 0 (by omega) (by omega)
    exact goodRect_trans_neg (fun _ _ _ _ => ent_lt4 v _ _) hsub
  exact TRA_to_pred (3 - bNatOf v 1 0) (3 - bNatOf v 1 1) (3 - bNatOf v 1 2) (3 - bNatOf v 1 3) (leftA1Free v)
    (fun i _ j _ => by dsimp [gBL]; omega) hgBL
    (by simp [gBL, eR6_0, val_three_sub])
    (by simp [gBL, show R - 6 + 1 = R - 5 by omega, eR5_0, val_three_sub])
    (by simp [gBL, eR6_1, val_three_sub])
    (by simp [gBL, show R - 6 + 1 = R - 5 by omega, eR5_1, val_three_sub])
    (by simp [gBL, show R - 6 + 2 = R - 4 by omega, eR4_1, val_three_sub])
    (by simp [gBL, show R - 6 + 3 = R - 3 by omega, eR3_1, val_three_sub])
    (by simp [gBL, show R - 6 + 1 = R - 5 by omega, eR5_2, val_three_sub])
    (by simp [gBL, show R - 6 + 2 = R - 4 by omega, eR4_2, val_three_sub])
    (by simp [gBL, show R - 6 + 3 = R - 3 by omega, eR3_2, val_three_sub])
    (by simp [gBL, show R - 6 + 2 = R - 4 by omega, eR4_3, val_three_sub])
    (by simp [gBL, show R - 6 + 3 = R - 3 by omega, eR3_3, val_three_sub])
    (by simp [gBL, show R - 6 + 4 = R - 2 by omega, eR2_3, val_three_sub])
    (by simp [gBL, show R - 6 + 3 = R - 3 by omega, eR3_4, val_three_sub])
    (by simp [gBL, show R - 6 + 4 = R - 2 by omega, eR2_4, val_three_sub])
    (by simp [gBL, show R - 6 + 3 = R - 3 by omega, eR3_5, val_three_sub])
    (by simp [gBL, show R - 6 + 4 = R - 2 by omega, eR2_5, val_three_sub])
    (by simp [gBL, show R - 6 + 5 = R - 1 by omega, hbot.2.1, val_three_sub])
    (by simp [gBL, show R - 6 + 4 = R - 2 by omega, hbot.1, val_three_sub])
    (by simp [gBL, show R - 6 + 5 = R - 1 by omega, hbot.2.2, val_three_sub])
    (by simp [gBL, leftA1Free, show R - 6 + 5 = R - 1 by omega])
    (by simp [gBL, leftA1Free, show R - 6 + 5 = R - 1 by omega])
    (by simp [gBL, leftA1Free, show R - 6 + 4 = R - 2 by omega])
    (by simp [gBL, leftA1Free, show R - 6 + 5 = R - 1 by omega])
    (by simp [gBL, leftA1Free, show R - 6 + 4 = R - 2 by omega])
    (by simp [gBL, leftA1Free, show R - 6 + 5 = R - 1 by omega])
    (by simp [gBL, leftA1Free, show R - 6 + 2 = R - 4 by omega])
    (by simp [gBL, leftA1Free, show R - 6 + 3 = R - 3 by omega])
    (by simp [gBL, leftA1Free, show R - 6 + 4 = R - 2 by omega])
    (by simp [gBL, leftA1Free, show R - 6 + 5 = R - 1 by omega])

def K02_3x4_kernel : Bool :=
  all4 fun b0 => all3ne b0 fun b1 =>
  all4 fun g03 => all4 fun g04 =>
  if !(ups6 b0 g03 g04 b1 b0 b0 && ups6 g03 g04 b1 b1 b1 b0 && ups6 b0 g03 b0 b1 b0 b0) then true else
  g03 == b0

lemma K02_3x4_kernel_true : K02_3x4_kernel = true := by decide

lemma K02_3x4_rect {g : ℕ → ℕ → ℕ} (hb : ∀ i < 3, ∀ j < 4, g i j < 4) (hg : GoodRect 3 4 g)
    {b0 b1 : Fin 4} (h01 : b0 ≠ b1)
    (h00 : g 0 0 = b0.val) (h03 : g 0 3 = b1.val)
    (h10 : g 1 0 = b0.val) (h11 : g 1 1 = b0.val) (h12 : g 1 2 = b1.val) (h13 : g 1 3 = b1.val)
    (h20 : g 2 0 = b0.val) (h21 : g 2 1 = b1.val) :
    g 0 1 = b0.val := by
  have h := K02_3x4_kernel_true
  unfold K02_3x4_kernel at h
  have h := all4_elim h b0.isLt
  have h := all3ne_elim h b1.isLt (fun e => h01 (Fin.ext e.symm))
  have h := a4 h hb 0 1
  have h := a4 h hb 0 2
  have h := s3 h
    (by have t := u2 hg 0 0; rw [h00, h12, h11, h10] at t; exact t)
    (by have t := u2 hg 0 1; rw [h03, h13, h12, h11] at t; exact t)
    (by have t := u3 hg 0 0; rw [h00, h11, h21, h20, h10] at t; exact t)
  simp only [beq_iff_eq] at h
  exact h

lemma LeftEnd_2 {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    (hp : HasPhase v (pLOfType R 2)) :
    let b0 := bNatOf v 2 0; let b1 := bNatOf v 2 1; let b2 := bNatOf v 2 2; let b3 := bNatOf v 2 3
    TRA_pred (b2 - b3).val (b1 - b3).val (b0 - b3).val
      ((leftA2Free v).1 - b3).val ((leftA2Free v).2.1 - b3).val
      ((leftA2Free v).2.2.1 - b3).val ((leftA2Free v).2.2.2.1 - b3).val
      ((leftA2Free v).2.2.2.2.1 - b3).val ((leftA2Free v).2.2.2.2.2.1 - b3).val
      ((leftA2Free v).2.2.2.2.2.2.1 - b3).val ((leftA2Free v).2.2.2.2.2.2.2.1 - b3).val
      ((leftA2Free v).2.2.2.2.2.2.2.2.1 - b3).val ((leftA2Free v).2.2.2.2.2.2.2.2.2 - b3).val = true ∧
    ent v (R - 7) 0 = b0.val ∧ ent v (R - 7) 1 = b0.val ∧ ent v (R - 6) 0 = b0.val ∧
    ent v (R - 2) 2 = b2.val ∧ ent v (R - 1) 4 = b3.val ∧ ent v (R - 1) 5 = b3.val := by
  dsimp only
  have hba := blk_arith hR hRC 2
  have hnB : 4 ≤ nBlks R C 2 := by
    have := hba.2.2.2.1; have := hba.2.2.2.2.2.1; dsimp [LLen] at *; omega
  have h01 : bNatOf v 2 0 ≠ bNatOf v 2 1 := bNatOf_ne hR hRC hp (by omega)
  have h12 : bNatOf v 2 1 ≠ bNatOf v 2 2 := bNatOf_ne hR hRC hp (by omega)
  have h23 : bNatOf v 2 2 ≠ bNatOf v 2 3 := bNatOf_ne hR hRC hp (by omega)
  have hgood : GoodRect R C (ent v) := goodRect_of_goodR hv.1
  have hdm : ∀ i j m, InDm R C i j → R - 7 + 3 * m ≤ i + j → i + j ≤ R - 7 + 3 * m + 2 →
      i + j ≤ R + C - 4 → ent v i j = (bNatOf v 2 m).val := by
    intro i j m hij h1 h2 hs
    have heq := ent_InDm_eq hR hRC hv hp hij (by simp [LStart]; omega) hs
    have hdiv : (i + j - LStart R 2) / 3 = m := by simp [LStart]; omega
    rwa [hdiv] at heq
  have eR6_1 := hdm (R - 6) 1 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR6_2 := hdm (R - 6) 2 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR5_1 := hdm (R - 5) 1 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR5_2 := hdm (R - 5) 2 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR4_1 := hdm (R - 4) 1 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR4_2 := hdm (R - 4) 2 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR4_3 := hdm (R - 4) 3 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR4_4 := hdm (R - 4) 4 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR3_2 := hdm (R - 3) 2 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR3_3 := hdm (R - 3) 3 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR3_4 := hdm (R - 3) 4 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR3_5 := hdm (R - 3) 5 3 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR2_3 := hdm (R - 2) 3 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR2_4 := hdm (R - 2) 4 3 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have eR2_5 := hdm (R - 2) 5 3 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
  have hmid := BL2_mid_4x4_rect (g := fun i j => ent v (R - 5 + i) (1 + j))
    (fun _ _ _ _ => ent_lt4 v _ _) (goodRect_sub hgood (H := 4) (W := 4) (R - 5) 1 (by omega) (by omega)) h12 h23
    (by simpa [show R - 5 + 0 = R - 5 by omega] using eR5_1)
    (by simpa [show R - 5 + 0 = R - 5 by omega] using eR5_2)
    (by simpa [show R - 5 + 0 = R - 5 by omega] using hdm (R - 5) 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
    (by simpa [show R - 5 + 0 = R - 5 by omega] using hdm (R - 5) 4 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
    (by simpa [show R - 5 + 1 = R - 4 by omega] using eR4_1)
    (by simpa [show R - 5 + 1 = R - 4 by omega] using eR4_2)
    (by simpa [show R - 5 + 1 = R - 4 by omega] using eR4_3)
    (by simpa [show R - 5 + 1 = R - 4 by omega] using eR4_4)
    (by simpa [show R - 5 + 2 = R - 3 by omega] using eR3_2)
    (by simpa [show R - 5 + 2 = R - 3 by omega] using eR3_3)
    (by simpa [show R - 5 + 2 = R - 3 by omega] using eR3_4)
    (by simpa [show R - 5 + 3 = R - 2 by omega] using eR2_3)
    (by simpa [show R - 5 + 3 = R - 2 by omega] using eR2_4)
  have eR2_2 : ent v (R - 2) 2 = (bNatOf v 2 2).val := by
    simpa [show R - 5 + 3 = R - 2 by omega] using hmid
  have hbot := BL2_bot_3x4_rect (g := fun i j => ent v (R - 3 + i) (2 + j))
    (fun _ _ _ _ => ent_lt4 v _ _) (goodRect_sub hgood (H := 3) (W := 4) (R - 3) 2 (by omega) (by omega)) h23
    (by simpa [show R - 3 + 0 = R - 3 by omega] using eR3_2)
    (by simpa [show R - 3 + 0 = R - 3 by omega] using eR3_3)
    (by simpa [show R - 3 + 0 = R - 3 by omega] using eR3_4)
    (by simpa [show R - 3 + 0 = R - 3 by omega] using eR3_5)
    (by simpa [show R - 3 + 1 = R - 2 by omega] using eR2_3)
    (by simpa [show R - 3 + 1 = R - 2 by omega] using eR2_4)
    (by simpa [show R - 3 + 1 = R - 2 by omega] using eR2_5)
  have eR1_4 : ent v (R - 1) 4 = (bNatOf v 2 3).val := by
    simpa [show R - 3 + 2 = R - 1 by omega] using hbot.1
  have eR1_5 : ent v (R - 1) 5 = (bNatOf v 2 3).val := by
    simpa [show R - 3 + 2 = R - 1 by omega] using hbot.2
  have htop : ent v (R - 7) 0 = (bNatOf v 2 0).val ∧
      ent v (R - 7) 1 = (bNatOf v 2 0).val ∧ ent v (R - 6) 0 = (bNatOf v 2 0).val := by
    by_cases hR8 : 8 ≤ R
    · have eR7_1 := hdm (R - 7) 1 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
      have eR7_2 := hdm (R - 7) 2 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
      have eR7_3 := hdm (R - 7) 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
      have eR6_3 := hdm (R - 6) 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
      have eR5_3 := hdm (R - 5) 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)
      have hl := BL2_3x4_rect (g := fun i j => ent v (R - 7 + i) j)
        (fun _ _ _ _ => ent_lt4 v _ _) (by simpa only [Nat.zero_add] using goodRect_sub hgood (H := 3) (W := 4) (R - 7) 0 (by omega) (by omega)) h01
        (by simpa [show R - 7 + 0 = R - 7 by omega] using eR7_1)
        (by simpa [show R - 7 + 0 = R - 7 by omega] using eR7_2)
        (by simpa [show R - 7 + 0 = R - 7 by omega] using eR7_3)
        (by simpa [show R - 7 + 1 = R - 6 by omega] using eR6_1)
        (by simpa [show R - 7 + 1 = R - 6 by omega] using eR6_2)
        (by simpa [show R - 7 + 1 = R - 6 by omega] using eR6_3)
        (by simpa [show R - 7 + 2 = R - 5 by omega] using eR5_1)
        (by simpa [show R - 7 + 2 = R - 5 by omega] using eR5_2)
        (by simpa [show R - 7 + 2 = R - 5 by omega] using eR5_3)
      exact ⟨by simpa [show R - 7 + 0 = R - 7 by omega] using hl.1,
             eR7_1,
             by simpa [show R - 7 + 1 = R - 6 by omega] using hl.2⟩
    · have hR7 : R = 7 := by omega
      subst hR7
      let g5 : ℕ → ℕ → ℕ := fun i j => ent v (4 - i) (4 - j)
      have hg5_0 := goodRect_rot180 (goodRect_sub hgood (H := 5) (W := 5) 0 0 (by omega) (by omega))
      have hg5 : GoodRect 5 5 g5 :=
        ⟨fun {i j} hi hj => by have h := hg5_0.ups23 hi hj; rw [← h]; dsimp only [g5]; congr 2 <;> omega,
         fun {i j} hi hj => by have h := hg5_0.ups32 hi hj; rw [← h]; dsimp only [g5]; congr 2 <;> omega⟩
      have ha := Am755_rect_shift (bNatOf v 2 2) (bNatOf v 2 1) (bNatOf v 2 0) h12.symm h01.symm
        (g := g5) (fun _ _ _ _ => ent_lt4 v _ _) hg5
        (by simpa [g5] using eR3_4) (by simpa [g5] using eR3_3) (by simpa [g5] using eR3_2)
        (by simpa [g5] using eR4_4) (by simpa [g5] using eR4_3)
        (by simpa [g5] using eR4_2) (by simpa [g5] using eR4_1)
        (by simpa [g5] using hdm 2 4 2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        (by simpa [g5] using hdm 2 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        (by simpa [g5] using eR5_2) (by simpa [g5] using eR5_1)
        (by simpa [g5] using hdm 1 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        (by simpa [g5] using eR6_2) (by simpa [g5] using eR6_1)
      exact ⟨by simpa [g5] using ha.2.2, by simpa [g5] using ha.2.1, by simpa [g5] using ha.1⟩
  refine ⟨?_, htop.1, htop.2.1, htop.2.2, eR2_2, eR1_4, eR1_5⟩
  let gBL : ℕ → ℕ → ℕ := fun a b => ent v (R - 1 - a) (5 - b)
  have hgBL0 := goodRect_rot180 (goodRect_sub hgood (H := 7) (W := 6) (R - 7) 0 (by omega) (by omega))
  have hgBL : GoodRect 7 6 gBL :=
    ⟨fun {i j} hi hj => by have h := hgBL0.ups23 hi hj; rw [← h]; dsimp only [gBL]; congr 2 <;> omega,
     fun {i j} hi hj => by have h := hgBL0.ups32 hi hj; rw [← h]; dsimp only [gBL]; congr 2 <;> omega⟩
  exact TRA_to_pred (bNatOf v 2 3) (bNatOf v 2 2) (bNatOf v 2 1) (bNatOf v 2 0) (leftA2Free v)
    (fun _ _ _ _ => ent_lt4 v _ _) hgBL
    (by simp [gBL, eR1_5])
    (by simp [gBL, eR1_4])
    (by simp [gBL, show R - 1 - 1 = R - 2 by omega, eR2_5])
    (by simp [gBL, show R - 1 - 1 = R - 2 by omega, eR2_4])
    (by simp [gBL, show R - 1 - 1 = R - 2 by omega, eR2_3])
    (by simp [gBL, show R - 1 - 1 = R - 2 by omega, eR2_2])
    (by simp [gBL, show R - 1 - 2 = R - 3 by omega, eR3_4])
    (by simp [gBL, show R - 1 - 2 = R - 3 by omega, eR3_3])
    (by simp [gBL, show R - 1 - 2 = R - 3 by omega, eR3_2])
    (by simp [gBL, show R - 1 - 3 = R - 4 by omega, eR4_3])
    (by simp [gBL, show R - 1 - 3 = R - 4 by omega, eR4_2])
    (by simp [gBL, show R - 1 - 3 = R - 4 by omega, eR4_1])
    (by simp [gBL, show R - 1 - 4 = R - 5 by omega, eR5_2])
    (by simp [gBL, show R - 1 - 4 = R - 5 by omega, eR5_1])
    (by simp [gBL, show R - 1 - 5 = R - 6 by omega, eR6_2])
    (by simp [gBL, show R - 1 - 5 = R - 6 by omega, eR6_1])
    (by simp [gBL, show R - 1 - 5 = R - 6 by omega, htop.2.2])
    (by simp [gBL, show R - 1 - 6 = R - 7 by omega, htop.2.1])
    (by simp [gBL, show R - 1 - 6 = R - 7 by omega, htop.1])
    (by simp [gBL, leftA2Free, show R - 1 - 4 = R - 5 by omega])
    (by simp [gBL, leftA2Free, show R - 1 - 3 = R - 4 by omega])
    (by simp [gBL, leftA2Free, show R - 1 - 2 = R - 3 by omega])
    (by simp [gBL, leftA2Free, show R - 1 - 2 = R - 3 by omega])
    (by simp [gBL, leftA2Free, show R - 1 - 1 = R - 2 by omega])
    (by simp [gBL, leftA2Free, show R - 1 - 1 = R - 2 by omega])
    (by simp [gBL, leftA2Free])
    (by simp [gBL, leftA2Free])
    (by simp [gBL, leftA2Free])
    (by simp [gBL, leftA2Free])

lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp

lemma fin3_val_0 : ((0 : Fin 3) : ℕ) = 0 := rfl
lemma fin3_val_1 : ((1 : Fin 3) : ℕ) = 1 := rfl
lemma fin3_val_2 : ((2 : Fin 3) : ℕ) = 2 := rfl

lemma tROf_val_eq (R C : ℕ) (tL : Fin 3) :
    (tROf R C tL).val = (tL.val + (C - R) % 3) % 3 := by
  simp [tROf, Nat.add_mod]

def tRToDual : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 2
  | 2 => 1

lemma LLen_0 : LLen 0 = 3 := rfl
lemma LLen_1 : LLen 1 = 4 := rfl
lemma LLen_2 : LLen 2 = 4 := rfl
lemma RLen_0 : RLen 0 = 3 := rfl
lemma RLen_1 : RLen 1 = 4 := rfl
lemma RLen_2 : RLen 2 = 4 := rfl

lemma RLen_tRToDual (t : Fin 3) : RLen (tRToDual t) = LLen t := by
  rcases fin3_cases t with rfl | rfl | rfl <;> rfl

lemma tROf_tRToDual_cancel (R C : ℕ) (tL : Fin 3) :
    tROf R C (tRToDual (tROf R C tL)) = tRToDual tL := by
  have hc : (C - R) % 3 = 0 ∨ (C - R) % 3 = 1 ∨ (C - R) % 3 = 2 := by omega
  have hcalc : ∀ (x y : Fin 3) (c : ℕ), c < 3 → (C - R) % 3 = c →
      (x.val + c) % 3 = y.val → tROf R C x = y := by
    intro x y c _ hcr hxy; apply Fin.ext; rw [tROf_val_eq, hcr, hxy]
  rcases hc with hc | hc | hc <;> rcases fin3_cases tL with rfl | rfl | rfl
  · rw [hcalc 0 0 0 (by omega) hc rfl]; exact hcalc 0 0 0 (by omega) hc rfl
  · rw [hcalc 1 1 0 (by omega) hc rfl]; exact hcalc 2 2 0 (by omega) hc rfl
  · rw [hcalc 2 2 0 (by omega) hc rfl]; exact hcalc 1 1 0 (by omega) hc rfl
  · rw [hcalc 0 1 1 (by omega) hc rfl]; exact hcalc 2 0 1 (by omega) hc rfl
  · rw [hcalc 1 2 1 (by omega) hc rfl]; exact hcalc 1 2 1 (by omega) hc rfl
  · rw [hcalc 2 0 1 (by omega) hc rfl]; exact hcalc 0 1 1 (by omega) hc rfl
  · rw [hcalc 0 2 2 (by omega) hc rfl]; exact hcalc 1 0 2 (by omega) hc rfl
  · rw [hcalc 1 0 2 (by omega) hc rfl]; exact hcalc 0 2 2 (by omega) hc rfl
  · rw [hcalc 2 1 2 (by omega) hc rfl]; exact hcalc 2 1 2 (by omega) hc rfl

lemma bNatOf_rot180 {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    {tL : Fin 3} (hp : HasPhase v (pLOfType R tL)) {m' : ℕ} (hm' : m' < nBlks R C tL) :
    bNatOf (rot180 v) (tRToDual (tROf R C tL)) m' = bNatOf v tL (nBlks R C tL - 1 - m') := by
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hp' := HasPhase_rot180 hR hRC hv hp
  change HasPhase (rot180 v) (pLOfType R (tRToDual (tROf R C tL))) at hp'
  have hba' := blk_arith hR hRC (tRToDual (tROf R C tL))
  dsimp only at hba'
  let tL' := tRToDual (tROf R C tL)
  let k' := if m' = 0 then LStart R tL' + 2 else LStart R tL' + 3 * m'
  have hcancel : tROf R C tL' = tRToDual tL := tROf_tRToDual_cancel R C tL
  have hn_eq : nBlks R C tL = nBlks R C tL' := by
    have he1 := hba.2.2.2.2.2.2.2.2.1
    have he2 := hba'.2.2.2.2.2.2.2.2.1
    change LStart R tL' + 3 * (nBlks R C tL' - 1) = RStart C (tROf R C tL') + 3 * (RLen (tROf R C tL') - 1) at he2
    rw [hcancel] at he2
    dsimp only [tL'] at he2 ⊢
    rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at he1 he2 ⊢ <;>
      rcases fin3_cases tL with rfl | rfl | rfl <;>
      simp only [tRToDual, LStart, RStart, RLen_0, RLen_1, RLen_2, fin3_val_0, fin3_val_1, fin3_val_2] at he1 he2 ⊢ <;> omega
  have hmax : LStart R tL' + 3 * (nBlks R C tL' - 1) ≤ R + C - 4 := by
    have h1 := hba'.2.2.2.2.2.2.2.2.1
    change LStart R tL' + 3 * (nBlks R C tL' - 1) = RStart C (tROf R C tL') + 3 * (RLen (tROf R C tL') - 1) at h1
    rw [hcancel] at h1
    rcases fin3_cases (tRToDual tL) with ht | ht | ht <;> rw [ht] at h1 <;>
      simp only [RStart, RLen_0, RLen_1, RLen_2, fin3_val_0, fin3_val_1, fin3_val_2] at h1 <;> omega
  have hmax_dual : LStart R tL + 3 * (nBlks R C tL - 1) ≤ R + C - 4 := by
    have h1 := hba.2.2.2.2.2.2.2.2.1
    rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at h1 <;>
      simp only [RStart, RLen_0, RLen_1, RLen_2, fin3_val_0, fin3_val_1, fin3_val_2] at h1 <;> omega
  have hk_mid1 : 2 ≤ k' := by
    by_cases hm0 : m' = 0 <;> simp only [k', tL', hm0, ↓reduceIte]
    · rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] <;>
        simp [tRToDual, LStart, fin3_val_0, fin3_val_1, fin3_val_2] <;> omega
    · omega
  have hk_mid2 : k' + 4 ≤ R + C := by
    by_cases hm0 : m' = 0 <;> simp only [k', hm0, ↓reduceIte]
    · dsimp only [tL']
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] <;>
        simp [tRToDual, LStart, fin3_val_0, fin3_val_1, fin3_val_2] <;> omega
    · have hle : m' ≤ nBlks R C tL' - 1 := by omega
      omega
  have hm_in : InDm R C (R - 1 - iMid R C k') (C - 1 - (k' - iMid R C k')) := by
    have hmid := mid_in_Dm (by omega : 6 ≤ R) hRC hk_mid1 hk_mid2
    rcases hmid with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hf := ent_rot180_diag (by omega : 6 ≤ R) hRC (by omega : 7 ≤ C) hv hm_in
  have eik : iMid R C k' + (k' - iMid R C k') = k' := by
    have hmid := mid_in_Dm (by omega : 6 ≤ R) hRC hk_mid1 hk_mid2
    rcases hmid with ⟨_, _, _, _⟩; omega
  have hf' : fDiag (rot180 v) k' = fDiag v (R + C - 2 - k') := by
    change ent (rot180 v) (iMid R C k') (k' - iMid R C k') = _
    rwa [eik] at hf
  have hsum_eq : R + C - 2 - k' =
      (if m' = 0 then LStart R tL + 3 * (nBlks R C tL - 1) else LStart R tL + 3 * (nBlks R C tL - 1 - m') + 2) := by
    have he1 := hba.2.2.2.2.2.2.2.2.1
    dsimp only [k', tL']
    by_cases hm0 : m' = 0 <;> simp only [hm0, ↓reduceIte] <;>
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at he1 ⊢ <;>
      rcases fin3_cases tL with rfl | rfl | rfl <;>
      simp only [tRToDual, LStart, RStart, RLen_0, RLen_1, RLen_2, fin3_val_0, fin3_val_1, fin3_val_2] at he1 ⊢ <;> omega
  have hbd2 : max 2 (LStart R tL) ≤ R + C - 2 - k' := by
    rw [hsum_eq]; split_ifs with hm0
    · apply max_le
      · rcases fin3_cases tL with rfl | rfl | rfl <;> have := hba.2.2.2.2.2.1 <;>
          simp [LStart, LLen, fin3_val_0, fin3_val_1, fin3_val_2] at * <;> omega
      · omega
    · omega
  have hbd3 : R + C - 2 - k' ≤ R + C - 4 := by
    rw [hsum_eq]; split_ifs with hm0
    · exact hmax_dual
    · omega
  apply Fin.ext
  change fDiag (rot180 v) k' = (bNatOf v tL (nBlks R C tL - 1 - m')).val
  rw [hf', fDiag_eq_bNat hR hRC hp hbd2 hbd3, hsum_eq]
  split_ifs with hm0
  · subst hm0; simp
  · have hdiv2 : (LStart R tL + 3 * (nBlks R C tL - 1 - m') + 2 - LStart R tL) / 3 = nBlks R C tL - 1 - m' := by omega
    rw [hdiv2]

def rightB0Free {R C : ℕ} (v : Rect R C) : FreeB8 := leftB0Free (rot180 v)
def rightA1Free {R C : ℕ} (v : Rect R C) : FreeA10 := leftA1Free (rot180 v)
def rightA2Free {R C : ℕ} (v : Rect R C) : FreeA10 := leftA2Free (rot180 v)

lemma RightEnd_row0 {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    {tL : Fin 3} (hp : HasPhase v (pLOfType R tL)) :
    ent v 0 (RStart C (tROf R C tL)) = (bNatOf v tL (rOff R C tL)).val ∧
    ent v 0 (RStart C (tROf R C tL) + 1) = (bNatOf v tL (rOff R C tL)).val := by
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hv' := rect_rot180_good_AD (by omega) (by omega) hv
  have hp' := HasPhase_rot180 hR hRC hv hp
  change HasPhase (rot180 v) (pLOfType R (tRToDual (tROf R C tL))) at hp'
  have he : ∀ j, j < C → ent v 0 (C - 1 - j) = ent (rot180 v) (R - 1) j := by
    intro j hj
    rw [ent_rot180 v (by omega : R - 1 < R) hj]
    congr 1; omega
  rcases fin3_cases (tROf R C tL) with hht | hht | hht
  · have hm : 2 < nBlks R C tL := by have := hba.2.2.2.2.1; have := hba.2.2.2.2.2.2.1; rw [hht] at *; dsimp [RLen] at *; omega
    have hb := bNatOf_rot180 hR hRC hv hp hm
    rw [hht] at hb
    have hle := LeftEnd_0 hR hRC hv' (by simpa [hht, tRToDual] using hp')
    have h0 : ent v 0 (C - 5) = ent (rot180 v) (R - 1) 4 := by
      simpa [show C - 1 - 4 = C - 5 by omega] using he 4 (by omega)
    have h1 : ent v 0 (C - 4) = ent (rot180 v) (R - 1) 3 := by
      simpa [show C - 1 - 3 = C - 4 by omega] using he 3 (by omega)
    have hrO : nBlks R C tL - 1 - 2 = rOff R C tL := by
      have := hba.2.2.2.2.2.2.1; rw [hht] at this; dsimp [RLen] at this; omega
    rw [hrO] at hb
    rw [hht]
    simp only [RStart, fin3_val_0, Nat.sub_zero]
    simp only [hht, tRToDual] at hb
    rw [show C - 5 + 1 = C - 4 by omega]
    exact ⟨by rw [h0, hle.2.2.2.2, hb], by rw [h1, hle.2.2.2.1, hb]⟩
  · have hm : 3 < nBlks R C tL := by have := hba.2.2.2.2.1; have := hba.2.2.2.2.2.2.1; rw [hht] at *; dsimp [RLen] at *; omega
    have hb := bNatOf_rot180 hR hRC hv hp hm
    rw [hht] at hb
    have hle := LeftEnd_2 hR hRC hv' (by simpa [hht, tRToDual] using hp')
    have h0 : ent v 0 (C - 6) = ent (rot180 v) (R - 1) 5 := by
      simpa [show C - 1 - 5 = C - 6 by omega] using he 5 (by omega)
    have h1 : ent v 0 (C - 5) = ent (rot180 v) (R - 1) 4 := by
      simpa [show C - 1 - 4 = C - 5 by omega] using he 4 (by omega)
    have hrO : nBlks R C tL - 1 - 3 = rOff R C tL := by
      have := hba.2.2.2.2.2.2.1; rw [hht] at this; dsimp [RLen] at this; omega
    rw [hrO] at hb
    rw [hht]
    simp only [RStart, fin3_val_1]
    simp only [hht, tRToDual] at hb
    rw [show C - 5 - 1 = C - 6 by omega, show C - 6 + 1 = C - 5 by omega]
    exact ⟨by rw [h0, hle.2.2.2.2.2.2, hb], by rw [h1, hle.2.2.2.2.2.1, hb]⟩
  · have hm : 3 < nBlks R C tL := by have := hba.2.2.2.2.1; have := hba.2.2.2.2.2.2.1; rw [hht] at *; dsimp [RLen] at *; omega
    have hb := bNatOf_rot180 hR hRC hv hp hm
    rw [hht] at hb
    have hle := LeftEnd_1 hR hRC hv' (by simpa [hht, tRToDual] using hp')
    have h0 : ent v 0 (C - 7) = ent (rot180 v) (R - 1) 6 := by
      simpa [show C - 1 - 6 = C - 7 by omega] using he 6 (by omega)
    have h1 : ent v 0 (C - 6) = ent (rot180 v) (R - 1) 5 := by
      simpa [show C - 1 - 5 = C - 6 by omega] using he 5 (by omega)
    have hrO : nBlks R C tL - 1 - 3 = rOff R C tL := by
      have := hba.2.2.2.2.2.2.1; rw [hht] at this; dsimp [RLen] at this; omega
    rw [hrO] at hb
    rw [hht]
    simp only [RStart, fin3_val_2]
    simp only [hht, tRToDual] at hb
    rw [show C - 5 - 2 = C - 7 by omega, show C - 7 + 1 = C - 6 by omega]
    exact ⟨by rw [h0, hle.2.2.2.2.2, hb], by rw [h1, hle.2.2.2.2.1, hb]⟩

lemma row0_forced {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    {tL : Fin 3} (hp : HasPhase v (pLOfType R tL)) :
    ∀ m, m < rOff R C tL →
      ent v 0 (LStart R tL + 3 * m) = (bNatOf v tL m).val ∧
      ent v 0 (LStart R tL + 3 * m + 1) = (bNatOf v tL m).val ∧
      inArc (ent v 0 (LStart R tL + 3 * m + 2)) (bNatOf v tL (m + 1)).val (bNatOf v tL m).val = true := by
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hgood : GoodRect R C (ent v) := goodRect_of_goodR hv.1
  have hdm : ∀ i j m, InDm R C i j → LStart R tL + 3 * m ≤ i + j → i + j ≤ LStart R tL + 3 * m + 2 →
      i + j ≤ R + C - 4 → ent v i j = (bNatOf v tL m).val := by
    intro i j m hij h1 h2 hs
    have heq := ent_InDm_eq hR hRC hv hp hij (by omega) hs
    have hdiv : (i + j - LStart R tL) / 3 = m := by omega
    rwa [hdiv] at heq
  have hstep_m : ∀ m, m < rOff R C tL →
      ent v 0 (LStart R tL + 3 * m + 3) = (bNatOf v tL (m + 1)).val →
      ent v 0 (LStart R tL + 3 * m + 4) = (bNatOf v tL (m + 1)).val →
      ent v 0 (LStart R tL + 3 * m) = (bNatOf v tL m).val ∧
      ent v 0 (LStart R tL + 3 * m + 1) = (bNatOf v tL m).val ∧
      inArc (ent v 0 (LStart R tL + 3 * m + 2)) (bNatOf v tL (m + 1)).val (bNatOf v tL m).val = true := by
    intro m hm he3 he4
    have hk_bd : LStart R tL + 3 * m + 4 ≤ C - 4 := by
      have h1 : LStart R tL + 3 * (rOff R C tL) = RStart C (tROf R C tL) := hba.2.2.2.2.2.2.2.1
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;>
        rw [ht] at h1 <;> simp [RStart] at h1 <;> omega
    have hne : bNatOf v tL (m + 1) ≠ bNatOf v tL m :=
      (bNatOf_ne hR hRC hp (by have := hba.2.2.2.2.1; have := hba.2.2.2.2.2.2.1; omega)).symm
    by_cases hk3 : 3 ≤ LStart R tL + 3 * m
    · let k0 := LStart R tL + 3 * m
      have e10 : ent v 1 (k0 - 2) ≠ (bNatOf v tL m).val := by
        have hk1 : 2 ≤ k0 - 1 := by omega
        have hk2 : (k0 - 1) + 5 ≤ R + C := by omega
        have hin : InDm R C 1 (k0 - 2) := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        rw [diamond_diag (by omega) hRC (by omega) hv hin, show 1 + (k0 - 2) = k0 - 1 by omega]
        have hmod : (k0 - 1) % 3 = (pLOfType R tL).val := by
          rcases fin3_cases tL with rfl | rfl | rfl <;>
            · simp only [k0, LStart, pLOfType, fin3_val_0, fin3_val_1, fin3_val_2] at hk3 ⊢; omega
        have hjp : fDiag v (k0 - 1) ≠ fDiag v k0 := by
          have hj := fDiag_jump hp hk1 hk2 hmod
          simpa [show k0 - 1 + 1 = k0 by omega] using hj
        have ebm : (bNatOf v tL m).val = fDiag v k0 := by
          rw [fDiag_eq_bNat hR hRC hp (by dsimp only [k0]; omega) (by omega)]
          have hdiv : (k0 - LStart R tL) / 3 = m := by dsimp only [k0]; omega
          rw [hdiv]
        rwa [ebm]
      have hm3 := Middle3x6_rect (g := fun i j => ent v i (k0 - 2 + j))
        (fun _ _ _ _ => ent_lt4 v _ _) (by simpa only [Nat.zero_add] using goodRect_sub hgood (H := 3) (W := 6) 0 (k0 - 2) (by omega) (by omega))
        (ent_lt4 v 1 (k0 - 2)) (bNatOf v tL m).isLt (bNatOf v tL (m + 1)).isLt
        e10.symm (fun e => hne (Fin.ext e))
        rfl
        (by simpa [show k0 - 2 + 1 = k0 - 1 by omega] using hdm 1 (k0 - 1) m ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by dsimp only [k0]; omega) (by dsimp only [k0]; omega) (by omega))
        (by simpa [show k0 - 2 + 2 = k0 by omega] using hdm 1 k0 m ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by dsimp only [k0]; omega) (by dsimp only [k0]; omega) (by omega))
        (by simpa [show k0 - 2 + 3 = k0 + 1 by omega] using hdm 1 (k0 + 1) m ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by dsimp only [k0]; omega) (by dsimp only [k0]; omega) (by omega))
        (by simpa [show k0 - 2 + 4 = k0 + 2 by omega] using hdm 1 (k0 + 2) (m + 1) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by dsimp only [k0]; omega) (by dsimp only [k0]; omega) (by omega))
        (by simpa [show k0 - 2 + 5 = k0 + 3 by omega] using hdm 1 (k0 + 3) (m + 1) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by dsimp only [k0]; omega) (by dsimp only [k0]; omega) (by omega))
        (by simpa using hdm 2 (k0 - 2) m ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by dsimp only [k0]; omega) (by dsimp only [k0]; omega) (by omega))
        (by simpa [show k0 - 2 + 1 = k0 - 1 by omega] using hdm 2 (k0 - 1) m ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by dsimp only [k0]; omega) (by dsimp only [k0]; omega) (by omega))
        (by simpa [show k0 - 2 + 2 = k0 by omega] using hdm 2 k0 m ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by dsimp only [k0]; omega) (by dsimp only [k0]; omega) (by omega))
        (by simpa [show k0 - 2 + 3 = k0 + 1 by omega] using hdm 2 (k0 + 1) (m + 1) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by dsimp only [k0]; omega) (by dsimp only [k0]; omega) (by omega))
        (by simpa [show k0 - 2 + 4 = k0 + 2 by omega] using hdm 2 (k0 + 2) (m + 1) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by dsimp only [k0]; omega) (by dsimp only [k0]; omega) (by omega))
        (by simpa [show k0 - 2 + 5 = k0 + 3 by omega] using hdm 2 (k0 + 3) (m + 1) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by dsimp only [k0]; omega) (by dsimp only [k0]; omega) (by omega))
      exact ⟨by simpa [show k0 - 2 + 2 = k0 by omega] using hm3.1,
             by simpa [show k0 - 2 + 3 = k0 + 1 by omega] using hm3.2.1,
             by simpa [show k0 - 2 + 4 = k0 + 2 by omega] using hm3.2.2⟩
    · have hm0 : m = 0 := by
        have : LStart R tL < 3 := by omega
        rcases fin3_cases tL with rfl | rfl | rfl <;> simp [LStart] at * <;> omega
      subst hm0
      have hk_cases : LStart R tL = 2 ∨ LStart R tL = 1 ∨ LStart R tL = 0 := by omega
      rcases hk_cases with h2 | h1 | h0
      · have e20 : ent v 2 0 = (bNatOf v tL 0).val := by
          rcases fin3_cases tL with rfl | rfl | rfl <;> simp [LStart] at h2
          · have hR7 : R = 7 := by omega
            have hl := LeftEnd_0 hR hRC hv hp
            simpa [hR7] using hl.2.1
          · have hR8 : R = 8 := by omega
            have hl := LeftEnd_1 hR hRC hv hp
            simpa [hR8] using hl.2.1
          · have hR9 : R = 9 := by omega
            have hl := LeftEnd_2 hR hRC hv hp
            simpa [hR9] using hl.2.1
        have e02 : ent v 0 2 = (bNatOf v tL 0).val := R7T0_3x5_rect
          (g := fun i j => ent v i j) (fun _ _ _ _ => ent_lt4 v _ _)
          (by simpa only [Nat.zero_add] using goodRect_sub hgood (H := 3) (W := 5) 0 0 (by omega) (by omega)) hne.symm
          (hdm 1 1 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
          (hdm 1 2 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
          (hdm 1 3 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
          (hdm 1 4 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
          e20
          (hdm 2 1 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
          (hdm 2 2 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
          (hdm 2 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
          (hdm 2 4 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        have he3' : ent v 0 5 = (bNatOf v tL 1).val := by simpa [h2] using he3
        have he4' : ent v 0 6 = (bNatOf v tL 1).val := by simpa [h2] using he4
        have e03 : ent v 0 3 = (bNatOf v tL 0).val := by
          have hk := K02_3x4_rect (g := fun i j => ent v i (2 + j))
            (fun _ _ _ _ => ent_lt4 v _ _) (by simpa only [Nat.zero_add] using goodRect_sub hgood (H := 3) (W := 4) 0 2 (by omega) (by omega)) hne.symm
            e02 he3'
            (hdm 1 2 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
            (hdm 1 3 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
            (hdm 1 4 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
            (hdm 1 5 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
            (hdm 2 2 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
            (hdm 2 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
          simpa using hk
        have harc : inArc (ent v 0 4) (bNatOf v tL 1).val (bNatOf v tL 0).val = true := by
          let x2 : Fin 4 := ⟨ent v 0 4, ent_lt4 v 0 4⟩
          have u0 := hgood.ups23 (i := 0) (j := 2) (by omega) (by omega)
          have u1 := hgood.ups23 (i := 0) (j := 3) (by omega) (by omega)
          have u2' := hgood.ups23 (i := 0) (j := 4) (by omega) (by omega)
          rw [e02, e03,
            hdm 1 4 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 3 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 2 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)] at u0
          rw [e03, he3',
            hdm 1 5 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 4 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 3 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)] at u1
          rw [he3', he4',
            hdm 1 6 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 5 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 4 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)] at u2'
          exact Left0_3x5_rect (x2 := x2) hne.symm u0 u1 u2'
        simpa [h2] using And.intro e02 (And.intro e03 harc)
      · have e12_20 : ent v 1 0 = (bNatOf v tL 0).val ∧ ent v 2 0 = (bNatOf v tL 0).val := by
          rcases fin3_cases tL with rfl | rfl | rfl
          · simp [LStart, fin3_val_0] at h1; omega
          · simp [LStart, fin3_val_1] at h1
            have hR7 : R = 7 := by omega
            have hl := LeftEnd_1 hR hRC hv hp
            exact ⟨by simpa [hR7] using hl.2.1, by simpa [hR7] using hl.2.2.1⟩
          · simp [LStart, fin3_val_2] at h1
            have hR8 : R = 8 := by omega
            have hl := LeftEnd_2 hR hRC hv hp
            exact ⟨by simpa [hR8] using hl.2.1, by simpa [hR8] using hl.2.2.2.1⟩
        have e012 := LS1_3x5_rect (g := fun i j => ent v i j) (fun _ _ _ _ => ent_lt4 v _ _)
          (by simpa only [Nat.zero_add] using goodRect_sub hgood (H := 3) (W := 5) 0 0 (by omega) (by omega)) hne.symm
          e12_20.1
          (hdm 1 1 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
          (hdm 1 2 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
          (hdm 1 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
          (hdm 1 4 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
          e12_20.2
          (hdm 2 1 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
          (hdm 2 2 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
          (hdm 2 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
          (hdm 2 4 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega))
        have he3' : ent v 0 4 = (bNatOf v tL 1).val := by simpa [h1] using he3
        have he4' : ent v 0 5 = (bNatOf v tL 1).val := by simpa [h1] using he4
        have harc : inArc (ent v 0 3) (bNatOf v tL 1).val (bNatOf v tL 0).val = true := by
          let x2 : Fin 4 := ⟨ent v 0 3, ent_lt4 v 0 3⟩
          have u0 := hgood.ups23 (i := 0) (j := 1) (by omega) (by omega)
          have u1 := hgood.ups23 (i := 0) (j := 2) (by omega) (by omega)
          have u2' := hgood.ups23 (i := 0) (j := 3) (by omega) (by omega)
          rw [e012.1, e012.2,
            hdm 1 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 2 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 1 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)] at u0
          rw [e012.2, he3',
            hdm 1 4 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 2 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)] at u1
          rw [he3', he4',
            hdm 1 5 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 4 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)] at u2'
          exact Left0_3x5_rect (x2 := x2) hne.symm u0 u1 u2'
        simpa [h1] using And.intro e012.1 (And.intro e012.2 harc)
      · have ht2 : tL = 2 ∧ R = 7 := by
          rcases fin3_cases tL with rfl | rfl | rfl
          · simp [LStart, fin3_val_0] at h0; omega
          · simp [LStart, fin3_val_1] at h0; omega
          · simp [LStart, fin3_val_2] at h0; exact ⟨rfl, by omega⟩
        rcases ht2 with ⟨rfl, hR7⟩
        have hl := LeftEnd_2 hR hRC hv hp
        have e00 : ent v 0 0 = (bNatOf v 2 0).val := by simpa [hR7] using hl.2.1
        have e01 : ent v 0 1 = (bNatOf v 2 0).val := by simpa [hR7] using hl.2.2.1
        have e10 : ent v 1 0 = (bNatOf v 2 0).val := by simpa [hR7] using hl.2.2.2.1
        have he3' : ent v 0 3 = (bNatOf v 2 1).val := by simpa [h0] using he3
        have he4' : ent v 0 4 = (bNatOf v 2 1).val := by simpa [h0] using he4
        have harc : inArc (ent v 0 2) (bNatOf v 2 1).val (bNatOf v 2 0).val = true := by
          let x2 : Fin 4 := ⟨ent v 0 2, ent_lt4 v 0 2⟩
          have u0 := hgood.ups23 (i := 0) (j := 0) (by omega) (by omega)
          have u1 := hgood.ups23 (i := 0) (j := 1) (by omega) (by omega)
          have u2' := hgood.ups23 (i := 0) (j := 2) (by omega) (by omega)
          rw [e00, e01, e10,
            hdm 1 2 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 1 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)] at u0
          rw [e01, he3',
            hdm 1 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 2 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 1 0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)] at u1
          rw [he3', he4',
            hdm 1 4 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 3 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega),
            hdm 1 2 1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)] at u2'
          exact Left0_3x5_rect (x2 := x2) hne.symm u0 u1 u2'
        simpa [h0] using And.intro e00 (And.intro e01 harc)
  have hstep : ∀ d m, m < rOff R C tL → rOff R C tL - 1 - m = d →
      ent v 0 (LStart R tL + 3 * m) = (bNatOf v tL m).val ∧
      ent v 0 (LStart R tL + 3 * m + 1) = (bNatOf v tL m).val ∧
      inArc (ent v 0 (LStart R tL + 3 * m + 2)) (bNatOf v tL (m + 1)).val (bNatOf v tL m).val = true := by
    intro d
    induction d with
    | zero =>
      intro m hm hd
      have hm1 : m + 1 = rOff R C tL := by omega
      have h034 := RightEnd_row0 hR hRC hv hp
      exact hstep_m m hm
        (by simpa [← hm1, ← hba.2.2.2.2.2.2.2.1, Nat.mul_add, Nat.add_assoc] using h034.1)
        (by simpa [← hm1, ← hba.2.2.2.2.2.2.2.1, Nat.mul_add, Nat.add_assoc] using h034.2)
    | succ d ih =>
      intro m hm hd
      have hnxt := ih (m + 1) (by omega) (by omega)
      exact hstep_m m hm
        (by simpa [Nat.mul_add, Nat.add_assoc] using hnxt.1)
        (by simpa [Nat.mul_add, Nat.add_assoc] using hnxt.2.1)
  exact fun m hm => hstep (rOff R C tL - 1 - m) m hm rfl

lemma rowR1_forced {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    {tL : Fin 3} (hp : HasPhase v (pLOfType R tL)) :
    ∀ m, LLen tL ≤ m → m < nBlks R C tL →
      let j0 := LStart R tL + 3 * m - (R - 1)
      inArc (ent v (R - 1) j0) (bNatOf v tL (m - 1)).val (bNatOf v tL m).val = true ∧
      ent v (R - 1) (j0 + 1) = (bNatOf v tL m).val ∧
      ent v (R - 1) (j0 + 2) = (bNatOf v tL m).val := by
  intro m hm1 hm2
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hv' := rect_rot180_good_AD (by omega) (by omega) hv
  have hp' := HasPhase_rot180 hR hRC hv hp
  change HasPhase (rot180 v) (pLOfType R (tRToDual (tROf R C tL))) at hp'
  have hba' := blk_arith hR hRC (tRToDual (tROf R C tL))
  dsimp only at hba'
  let m' := nBlks R C tL - 1 - m
  have hcancel : tROf R C (tRToDual (tROf R C tL)) = tRToDual tL := tROf_tRToDual_cancel R C tL
  have hn_eq : nBlks R C tL = nBlks R C (tRToDual (tROf R C tL)) := by
    have he1 := hba.2.2.2.2.2.2.2.2.1
    have he2 := hba'.2.2.2.2.2.2.2.2.1
    rw [hcancel] at he2
    rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at he1 he2 ⊢ <;>
      rcases fin3_cases tL with rfl | rfl | rfl <;>
      simp only [tRToDual, LStart, RStart, RLen_0, RLen_1, RLen_2, fin3_val_0, fin3_val_1, fin3_val_2] at he1 he2 ⊢ <;> omega
  have hLL : R - 1 ≤ LStart R tL + 3 * m := by
    rcases fin3_cases tL with rfl | rfl | rfl <;> simp [LStart, LLen_0, LLen_1, LLen_2, fin3_val_0, fin3_val_1, fin3_val_2] at hm1 ⊢ <;> omega
  have hm'_lt : m' < rOff R C (tRToDual (tROf R C tL)) := by
    have hr1 : LLen tL = RLen (tROf R C (tRToDual (tROf R C tL))) := by
      rw [hcancel, RLen_tRToDual]
    have hro := hba'.2.2.2.2.2.2.1
    omega
  have hr0 := row0_forced hR hRC hv' hp' m' hm'_lt
  have hcol : LStart R (tRToDual (tROf R C tL)) + 3 * m' + 2 + (LStart R tL + 3 * m - (R - 1)) = C - 1 := by
    have he1 := hba.2.2.2.2.2.2.2.2.1
    rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at he1 ⊢ <;>
      rcases fin3_cases tL with rfl | rfl | rfl <;>
      simp only [tRToDual, LStart, RStart, RLen_0, RLen_1, RLen_2, fin3_val_0, fin3_val_1, fin3_val_2] at he1 hLL ⊢ <;> omega
  have hltC : LStart R (tRToDual (tROf R C tL)) + 3 * m' + 2 < C := by
    have he2 := hba'.2.2.2.2.2.2.2.1
    rcases fin3_cases (tROf R C (tRToDual (tROf R C tL))) with ht | ht | ht <;>
      rw [ht] at he2 <;> simp [RStart] at he2 <;> omega
  have hm'_nB : m' < nBlks R C tL := by omega
  have hm'1_nB : m' + 1 < nBlks R C tL := by
    have := hba.2.2.2.1; omega
  have hb0 : bNatOf (rot180 v) (tRToDual (tROf R C tL)) m' = bNatOf v tL m := by
    have h1 := bNatOf_rot180 hR hRC hv hp hm'_nB
    simpa [m', show nBlks R C tL - 1 - (nBlks R C tL - 1 - m) = m by omega] using h1
  have hb1 : bNatOf (rot180 v) (tRToDual (tROf R C tL)) (m' + 1) = bNatOf v tL (m - 1) := by
    have h1 := bNatOf_rot180 hR hRC hv hp hm'1_nB
    simpa [m', show nBlks R C tL - 1 - (nBlks R C tL - 1 - m + 1) = m - 1 by omega] using h1
  have e0 : ent v (R - 1) (LStart R tL + 3 * m - (R - 1)) =
      ent (rot180 v) 0 (LStart R (tRToDual (tROf R C tL)) + 3 * m' + 2) := by
    rw [ent_rot180 v (by omega : 0 < R) hltC]
    congr 1 <;> omega
  have e1 : ent v (R - 1) (LStart R tL + 3 * m - (R - 1) + 1) =
      ent (rot180 v) 0 (LStart R (tRToDual (tROf R C tL)) + 3 * m' + 1) := by
    rw [ent_rot180 v (by omega : 0 < R) (by omega)]
    congr 1 <;> omega
  have e2 : ent v (R - 1) (LStart R tL + 3 * m - (R - 1) + 2) =
      ent (rot180 v) 0 (LStart R (tRToDual (tROf R C tL)) + 3 * m') := by
    rw [ent_rot180 v (by omega : 0 < R) (by omega)]
    congr 1 <;> omega
  dsimp only
  rw [e0, e1, e2, ← hb0, ← hb1]
  exact ⟨hr0.2.2, hr0.2.1, hr0.1⟩

lemma NB4_rev_symm (a b c : Fin 4) : NB4 (3 - c) (3 - b) (3 - a) = NB4 a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

def bAt {nB : ℕ} (b : Fin nB → Fin 4) (m : ℕ) : Fin 4 :=
  if hm : m < nB then b ⟨m, hm⟩ else 0

lemma bAt_lt {nB : ℕ} (b : Fin nB → Fin 4) {m : ℕ} (hm : m < nB) :
    bAt b m = b ⟨m, hm⟩ := by
  simp [bAt, hm]

lemma nBlks_ge3 {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) : 3 ≤ nBlks R C tL := by
  have := (blk_arith hR hRC tL).2.2.2.1
  have := (blk_arith hR hRC tL).2.2.2.2.2.1
  omega

lemma LLen_le_nBlks {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) : LLen tL ≤ nBlks R C tL :=
  (blk_arith hR hRC tL).2.2.2.2.2.1

lemma rOff_add_RLen {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) :
    rOff R C tL + RLen (tROf R C tL) = nBlks R C tL :=
  (blk_arith hR hRC tL).2.2.2.2.2.2.1

abbrev LeftBeltSet (tL : Fin 3) {nB : ℕ} (b : Fin nB → Fin 4) : Type :=
  match tL with
  | 0 => TRBSet (3 - bAt b 0) (3 - bAt b 1) (3 - bAt b 2)
  | 1 => TRASet (3 - bAt b 0) (3 - bAt b 1) (3 - bAt b 2) (3 - bAt b 3)
  | 2 => TRASet (bAt b 3) (bAt b 2) (bAt b 1) (bAt b 0)

instance instFintypeLeftBeltSet (tL : Fin 3) {nB : ℕ} (b : Fin nB → Fin 4) :
    Fintype (LeftBeltSet tL b) :=
  match tL with
  | 0 => by dsimp only [LeftBeltSet]; exact inferInstance
  | 1 => by dsimp only [LeftBeltSet]; exact inferInstance
  | 2 => by dsimp only [LeftBeltSet]; exact inferInstance

abbrev RightBeltSet (tR : Fin 3) {nB : ℕ} (rO : ℕ) (b : Fin nB → Fin 4) : Type :=
  match tR with
  | 0 => TRBSet (3 - bAt b (rO + 2)) (3 - bAt b (rO + 1)) (3 - bAt b rO)
  | 1 => TRASet (bAt b rO) (bAt b (rO + 1)) (bAt b (rO + 2)) (bAt b (rO + 3))
  | 2 => TRASet (3 - bAt b (rO + 3)) (3 - bAt b (rO + 2)) (3 - bAt b (rO + 1)) (3 - bAt b rO)

instance instFintypeRightBeltSet (tR : Fin 3) {nB : ℕ} (rO : ℕ) (b : Fin nB → Fin 4) :
    Fintype (RightBeltSet tR rO b) :=
  match tR with
  | 0 => by dsimp only [RightBeltSet]; exact inferInstance
  | 1 => by dsimp only [RightBeltSet]; exact inferInstance
  | 2 => by dsimp only [RightBeltSet]; exact inferInstance

lemma LeftBeltSet_card (tL : Fin 3) {nB : ℕ} (hLL : LLen tL ≤ nB) (b : Fin nB → Fin 4)
    (hb : ∀ m : ℕ, (hm : m + 1 < nB) → b ⟨m, by omega⟩ ≠ b ⟨m + 1, hm⟩) :
    Fintype.card (LeftBeltSet tL b) =
      match tL with
      | 0 => NB4 (3 - bAt b 0) (3 - bAt b 1) (3 - bAt b 2)
      | 1 => NA4 (3 - bAt b 0) (3 - bAt b 1) (3 - bAt b 2) (3 - bAt b 3)
      | 2 => NA4 (bAt b 3) (bAt b 2) (bAt b 1) (bAt b 0) := by
  have hne : ∀ {x y : Fin 4}, x ≠ y → (3 - x) ≠ (3 - y) := fun h e => h (by
    have := congrArg (fun z : Fin 4 => 3 - z) e
    simpa [sub_sub_cancel] using this)
  have hba : ∀ m (hm : m + 1 < nB), bAt b m ≠ bAt b (m + 1) := by
    intro m hm; simpa [bAt, hm, Nat.lt_trans (Nat.lt_succ_self m) hm] using hb m hm
  rcases fin3_cases tL with rfl | rfl | rfl
  · convert (NB4_eq_card (hne (hba 0 (by rw [LLen_0] at hLL; omega))) (hne (hba 1 (by rw [LLen_0] at hLL; omega)))).symm
  · convert (NA4_eq_card (hne (hba 0 (by rw [LLen_1] at hLL; omega)))
                      (hne (hba 1 (by rw [LLen_1] at hLL; omega)))
                      (hne (hba 2 (by rw [LLen_1] at hLL; omega)))).symm
  · convert (NA4_eq_card (hba 2 (by rw [LLen_2] at hLL; omega)).symm
                      (hba 1 (by rw [LLen_2] at hLL; omega)).symm
                      (hba 0 (by rw [LLen_2] at hLL; omega)).symm).symm

lemma RightBeltSet_card (tR : Fin 3) {nB rO : ℕ} (hrO : rO + RLen tR = nB) (b : Fin nB → Fin 4)
    (hb : ∀ m : ℕ, (hm : m + 1 < nB) → b ⟨m, by omega⟩ ≠ b ⟨m + 1, hm⟩) :
    Fintype.card (RightBeltSet tR rO b) =
      match tR with
      | 0 => NB4 (bAt b rO) (bAt b (rO + 1)) (bAt b (rO + 2))
      | 1 => NA4 (bAt b rO) (bAt b (rO + 1)) (bAt b (rO + 2)) (bAt b (rO + 3))
      | 2 => NA4 (3 - bAt b (rO + 3)) (3 - bAt b (rO + 2)) (3 - bAt b (rO + 1)) (3 - bAt b rO) := by
  have hne : ∀ {x y : Fin 4}, x ≠ y → (3 - x) ≠ (3 - y) := fun h e => h (by
    have := congrArg (fun z : Fin 4 => 3 - z) e
    simpa [sub_sub_cancel] using this)
  have hba : ∀ m (hm : m + 1 < nB), bAt b m ≠ bAt b (m + 1) := by
    intro m hm; simpa [bAt, hm, Nat.lt_trans (Nat.lt_succ_self m) hm] using hb m hm
  rcases fin3_cases tR with rfl | rfl | rfl
  · rw [← NB4_rev_symm]
    convert (NB4_eq_card (hne (hba (rO + 1) (by rw [RLen_0] at hrO; omega)).symm)
                        (hne (hba rO (by rw [RLen_0] at hrO; omega)).symm)).symm
  · convert (NA4_eq_card (hba rO (by rw [RLen_1] at hrO; omega))
                      (hba (rO + 1) (by rw [RLen_1] at hrO; omega))
                      (hba (rO + 2) (by rw [RLen_1] at hrO; omega))).symm
  · convert (NA4_eq_card (hne (hba (rO + 2) (by rw [RLen_2] at hrO; omega)).symm)
                      (hne (hba (rO + 1) (by rw [RLen_2] at hrO; omega)).symm)
                      (hne (hba rO (by rw [RLen_2] at hrO; omega)).symm)).symm

abbrev ValidChain (nB : ℕ) : Type :=
  { b : Fin nB → Fin 4 // ∀ m : ℕ, (hm : m + 1 < nB) → b ⟨m, by omega⟩ ≠ b ⟨m + 1, hm⟩ }

abbrev ADData (R C : ℕ) (tL : Fin 3) : Type :=
  Σ bc : ValidChain (nBlks R C tL),
    TSet (LStart R tL) (bAt bc.1 0) ×
    TSet (dROf R (tROf R C tL)) (bAt bc.1 (nBlks R C tL - 1)) ×
    LeftBeltSet tL bc.1 ×
    RightBeltSet (tROf R C tL) (rOff R C tL) bc.1 ×
    (∀ m : Fin (rOff R C tL),
      { x : Fin 4 // inArc x.val (bAt bc.1 (m.val + 1)).val (bAt bc.1 m.val).val = true }) ×
    (∀ m : Fin (nBlks R C tL - LLen tL),
      { x : Fin 4 // inArc x.val (bAt bc.1 (LLen tL + m.val - 1)).val (bAt bc.1 (LLen tL + m.val)).val = true })

lemma card_AD_chain_pi_top {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3)
    (b : Fin (nBlks R C tL) → Fin 4)
    (hb : ∀ m : ℕ, (hm : m + 1 < nBlks R C tL) → b ⟨m, by omega⟩ ≠ b ⟨m + 1, hm⟩) :
    Fintype.card (∀ m : Fin (rOff R C tL),
      { x : Fin 4 // inArc x.val (bAt b (m.val + 1)).val (bAt b m.val).val = true }) =
      ∏ m : Fin (rOff R C tL), top_k (bAt b m.val) (bAt b (m.val + 1)) := by
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun m _ => ?_
  have hrO := (blk_arith hR hRC tL).2.2.2.2.2.2.1
  have hRL := (blk_arith hR hRC tL).2.2.2.2.1
  have hm1 : m.val + 1 < nBlks R C tL := by omega
  have hm0 : m.val < nBlks R C tL := by omega
  have hne : bAt b m.val ≠ bAt b (m.val + 1) := by
    simpa [bAt, hm0, hm1] using hb m.val hm1
  exact card_inArc_top (bAt b m.val) (bAt b (m.val + 1)) hne

lemma card_AD_chain_pi_bot {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3)
    (b : Fin (nBlks R C tL) → Fin 4)
    (hb : ∀ m : ℕ, (hm : m + 1 < nBlks R C tL) → b ⟨m, by omega⟩ ≠ b ⟨m + 1, hm⟩) :
    Fintype.card (∀ m : Fin (nBlks R C tL - LLen tL),
      { x : Fin 4 // inArc x.val (bAt b (LLen tL + m.val - 1)).val (bAt b (LLen tL + m.val)).val = true }) =
      ∏ m : Fin (nBlks R C tL - LLen tL), bot_k (bAt b (LLen tL + m.val - 1)) (bAt b (LLen tL + m.val)) := by
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun m _ => ?_
  have hLLg : 3 ≤ LLen tL := (blk_arith hR hRC tL).2.2.2.1
  have hm1 : LLen tL + m.val < nBlks R C tL := by omega
  have hm0 : LLen tL + m.val - 1 < nBlks R C tL := by omega
  have hne : bAt b (LLen tL + m.val - 1) ≠ bAt b (LLen tL + m.val) := by
    have heq : LLen tL + m.val = (LLen tL + m.val - 1) + 1 := by omega
    rw [heq]
    simpa [bAt, hm0, heq ▸ hm1] using hb (LLen tL + m.val - 1) (by omega)
  exact card_inArc_bot (bAt b (LLen tL + m.val - 1)) (bAt b (LLen tL + m.val)) hne

def blVal0 (b0 b1 b2 : Fin 4) (p : FreeB8) (di j : ℕ) : ℕ :=
  match di, j with
  | 1, 2 => 3 - p.1.val
  | 0, 2 => 3 - p.2.1.val
  | 2, 1 => 3 - p.2.2.1.val
  | 1, 1 => 3 - p.2.2.2.1.val
  | 0, 1 => 3 - p.2.2.2.2.1.val
  | 2, 0 => 3 - p.2.2.2.2.2.1.val
  | 1, 0 => 3 - p.2.2.2.2.2.2.1.val
  | 0, 0 => 3 - p.2.2.2.2.2.2.2.val
  | _, _ => bandVal0 b0.val b1.val b2.val (4 - di + j)

lemma three_sub_sub (x : Fin 4) : 3 - (3 - x.val) = x.val := by fin_cases x <;> rfl

lemma blVal0_lt4 (b0 b1 b2 : Fin 4) (p : FreeB8) (di j : ℕ) : blVal0 b0 b1 b2 p di j < 4 := by
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt
  unfold blVal0 bandVal0
  split
  all_goals repeat' split_ifs
  all_goals omega

lemma blVal0_good {b0 b1 b2 : Fin 4} (h01 : b0 ≠ b1) (h12 : b1 ≠ b2)
    (p : TRBSet (3 - b0) (3 - b1) (3 - b2)) :
    GoodRect 5 5 (fun i j => blVal0 b0 b1 b2 p.1 (4 - i) j) := by
  let gT : ℕ → ℕ → ℕ := fun a b => 3 - blVal0 b0 b1 b2 p.1 (4 - b) a
  have hne : ∀ {x y : Fin 4}, x ≠ y → (3 - x) ≠ (3 - y) := fun h e => h (by
    have := congrArg (fun z : Fin 4 => 3 - z) e
    simpa [sub_sub_cancel] using this)
  have hgT : GoodRect 5 5 gT := by
    apply TRB_of_pred (3 - b0) (3 - b1) (3 - b2) p.1 p.2
    · intro s hs
      have := bandVal0_ups (3 - b0) (3 - b1) (3 - b2) (hne h01) (hne h12) ⟨s, by omega⟩
      simpa [bandVal0, val_three_sub] using this
    · intro s hs
      have := bandVal0_ups (3 - b0) (3 - b1) (3 - b2) (hne h01) (hne h12) ⟨s, by omega⟩
      simpa [bandVal0, val_three_sub] using this
    all_goals
      try simp only [val_three_sub]
      first | rfl | (simp [gT, blVal0, three_sub_sub])
  have htr := goodRect_trans_neg (fun i _ j _ => by dsimp [gT]; have := blVal0_lt4 b0 b1 b2 p.1 (4 - j) i; omega) hgT
  refine ⟨fun {i j} hi hj => ?_, fun {i j} hi hj => ?_⟩
  · have h := htr.ups23 hi hj
    have hlt : ∀ u v, blVal0 b0 b1 b2 p.1 (4 - u) v < 4 := fun u v => blVal0_lt4 b0 b1 b2 p.1 (4 - u) v
    have hc : ∀ u v, 3 - (3 - blVal0 b0 b1 b2 p.1 (4 - u) v) = blVal0 b0 b1 b2 p.1 (4 - u) v :=
      fun u v => by have := hlt u v; omega
    dsimp only [gT] at h
    rwa [hc, hc, hc, hc, hc, hc] at h
  · have h := htr.ups32 hi hj
    have hlt : ∀ u v, blVal0 b0 b1 b2 p.1 (4 - u) v < 4 := fun u v => blVal0_lt4 b0 b1 b2 p.1 (4 - u) v
    have hc : ∀ u v, 3 - (3 - blVal0 b0 b1 b2 p.1 (4 - u) v) = blVal0 b0 b1 b2 p.1 (4 - u) v :=
      fun u v => by have := hlt u v; omega
    dsimp only [gT] at h
    rwa [hc, hc, hc, hc, hc, hc] at h

def blVal1 (b0 b1 b2 b3 : Fin 4) (p : FreeA10) (di j : ℕ) : ℕ :=
  match di, j with
  | 0, 4 => 3 - p.1.val
  | 0, 3 => 3 - p.2.1.val
  | 1, 2 => 3 - p.2.2.1.val
  | 0, 2 => 3 - p.2.2.2.1.val
  | 1, 1 => 3 - p.2.2.2.2.1.val
  | 0, 1 => 3 - p.2.2.2.2.2.1.val
  | 3, 0 => 3 - p.2.2.2.2.2.2.1.val
  | 2, 0 => 3 - p.2.2.2.2.2.2.2.1.val
  | 1, 0 => 3 - p.2.2.2.2.2.2.2.2.1.val
  | 0, 0 => 3 - p.2.2.2.2.2.2.2.2.2.val
  | _, _ => bandVal1 b0.val b1.val b2.val b3.val (5 - di + j)

lemma blVal1_lt4 (b0 b1 b2 b3 : Fin 4) (p : FreeA10) (di j : ℕ) : blVal1 b0 b1 b2 b3 p di j < 4 := by
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
  unfold blVal1 bandVal1
  split
  all_goals repeat' split_ifs
  all_goals omega

lemma blVal1_good {b0 b1 b2 b3 : Fin 4} (h01 : b0 ≠ b1) (h12 : b1 ≠ b2) (h23 : b2 ≠ b3)
    (p : TRASet (3 - b0) (3 - b1) (3 - b2) (3 - b3)) :
    GoodRect 6 7 (fun i j => blVal1 b0 b1 b2 b3 p.1 (5 - i) j) := by
  let gT : ℕ → ℕ → ℕ := fun a b => 3 - blVal1 b0 b1 b2 b3 p.1 (5 - b) a
  have hne : ∀ {x y : Fin 4}, x ≠ y → (3 - x) ≠ (3 - y) := fun h e => h (by
    have := congrArg (fun z : Fin 4 => 3 - z) e
    simpa [sub_sub_cancel] using this)
  have hgT : GoodRect 7 6 gT := by
    apply TRA_of_pred (3 - b0) (3 - b1) (3 - b2) (3 - b3) p.1 p.2
    · intro s hs
      have := bandVal1_ups (3 - b0) (3 - b1) (3 - b2) (3 - b3) (hne h01) (hne h12) (hne h23) ⟨s, by omega⟩
      simpa [bandVal1, val_three_sub] using this
    · intro s hs
      have := bandVal1_ups (3 - b0) (3 - b1) (3 - b2) (3 - b3) (hne h01) (hne h12) (hne h23) ⟨s, by omega⟩
      simpa [bandVal1, val_three_sub] using this
    all_goals
      try simp only [val_three_sub]
      first | rfl | (simp [gT, blVal1, three_sub_sub])
  have htr := goodRect_trans_neg (fun i _ j _ => by dsimp [gT]; have := blVal1_lt4 b0 b1 b2 b3 p.1 (5 - j) i; omega) hgT
  refine ⟨fun {i j} hi hj => ?_, fun {i j} hi hj => ?_⟩
  · have h := htr.ups23 hi hj
    have hlt : ∀ u v, blVal1 b0 b1 b2 b3 p.1 (5 - u) v < 4 := fun u v => blVal1_lt4 b0 b1 b2 b3 p.1 (5 - u) v
    have hc : ∀ u v, 3 - (3 - blVal1 b0 b1 b2 b3 p.1 (5 - u) v) = blVal1 b0 b1 b2 b3 p.1 (5 - u) v :=
      fun u v => by have := hlt u v; omega
    dsimp only [gT] at h
    rwa [hc, hc, hc, hc, hc, hc] at h
  · have h := htr.ups32 hi hj
    have hlt : ∀ u v, blVal1 b0 b1 b2 b3 p.1 (5 - u) v < 4 := fun u v => blVal1_lt4 b0 b1 b2 b3 p.1 (5 - u) v
    have hc : ∀ u v, 3 - (3 - blVal1 b0 b1 b2 b3 p.1 (5 - u) v) = blVal1 b0 b1 b2 b3 p.1 (5 - u) v :=
      fun u v => by have := hlt u v; omega
    dsimp only [gT] at h
    rwa [hc, hc, hc, hc, hc, hc] at h

def blVal2 (b0 b1 b2 b3 : Fin 4) (p : FreeA10) (di j : ℕ) : ℕ :=
  match di, j with
  | 4, 0 => p.1.val
  | 3, 0 => p.2.1.val
  | 2, 1 => p.2.2.1.val
  | 2, 0 => p.2.2.2.1.val
  | 1, 1 => p.2.2.2.2.1.val
  | 1, 0 => p.2.2.2.2.2.1.val
  | 0, 3 => p.2.2.2.2.2.2.1.val
  | 0, 2 => p.2.2.2.2.2.2.2.1.val
  | 0, 1 => p.2.2.2.2.2.2.2.2.1.val
  | 0, 0 => p.2.2.2.2.2.2.2.2.2.val
  | _, _ => bandVal1 b0.val b1.val b2.val b3.val (6 - di + j)

lemma blVal2_lt4 (b0 b1 b2 b3 : Fin 4) (p : FreeA10) (di j : ℕ) : blVal2 b0 b1 b2 b3 p di j < 4 := by
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
  have hp1 := p.1.isLt; have hp2 := p.2.1.isLt; have hp3 := p.2.2.1.isLt; have hp4 := p.2.2.2.1.isLt
  have hp5 := p.2.2.2.2.1.isLt; have hp6 := p.2.2.2.2.2.1.isLt; have hp7 := p.2.2.2.2.2.2.1.isLt
  have hp8 := p.2.2.2.2.2.2.2.1.isLt; have hp9 := p.2.2.2.2.2.2.2.2.1.isLt; have hp10 := p.2.2.2.2.2.2.2.2.2.isLt
  unfold blVal2 bandVal1
  split
  all_goals repeat' split_ifs
  all_goals omega

lemma blVal2_good {b0 b1 b2 b3 : Fin 4} (h01 : b0 ≠ b1) (h12 : b1 ≠ b2) (h23 : b2 ≠ b3)
    (p : TRASet b3 b2 b1 b0) :
    GoodRect 7 6 (fun i j => blVal2 b0 b1 b2 b3 p.1 (6 - i) j) := by
  let gT : ℕ → ℕ → ℕ := fun a b => blVal2 b0 b1 b2 b3 p.1 a (5 - b)
  have hgT : GoodRect 7 6 gT := by
    apply TRA_of_pred b3 b2 b1 b0 p.1 p.2
    · intro s hs
      have := bandVal1_ups b3 b2 b1 b0 h23.symm h12.symm h01.symm ⟨s, by omega⟩
      simpa [bandVal1] using this
    · intro s hs
      have := bandVal1_ups b3 b2 b1 b0 h23.symm h12.symm h01.symm ⟨s, by omega⟩
      simpa [bandVal1] using this
    all_goals dsimp only [gT, blVal2, bandVal1]; rfl
  have hrot := goodRect_rot180 hgT
  refine ⟨fun {i j} hi hj => ?_, fun {i j} hi hj => ?_⟩
  · have h := hrot.ups23 hi hj
    have e1 : 7 - 1 - i = 6 - i := by omega
    have e2 : 7 - 1 - (i + 1) = 6 - (i + 1) := by omega
    have e3 : 5 - (6 - 1 - j) = j := by omega
    have e4 : 5 - (6 - 1 - (j + 1)) = j + 1 := by omega
    have e5 : 5 - (6 - 1 - (j + 2)) = j + 2 := by omega
    simpa only [gT, e1, e2, e3, e4, e5] using h
  · have h := hrot.ups32 hi hj
    have e1 : 7 - 1 - i = 6 - i := by omega
    have e2 : 7 - 1 - (i + 1) = 6 - (i + 1) := by omega
    have e3 : 7 - 1 - (i + 2) = 6 - (i + 2) := by omega
    have e4 : 5 - (6 - 1 - j) = j := by omega
    have e5 : 5 - (6 - 1 - (j + 1)) = j + 1 := by omega
    simpa only [gT, e1, e2, e3, e4, e5] using h

def blRegionVal (R : ℕ) (tL : Fin 3) {nB : ℕ} (b : Fin nB → Fin 4)
    (xBL : LeftBeltSet tL b) (i j : ℕ) : ℕ :=
  match tL, xBL with
  | 0, xBL => blVal0 (bAt b 0) (bAt b 1) (bAt b 2) xBL.1 (R - 1 - i) j
  | 1, xBL => blVal1 (bAt b 0) (bAt b 1) (bAt b 2) (bAt b 3) xBL.1 (R - 1 - i) j
  | 2, xBL => blVal2 (bAt b 0) (bAt b 1) (bAt b 2) (bAt b 3) xBL.1 (R - 1 - i) j

lemma blRegionVal_lt4 (R : ℕ) (tL : Fin 3) {nB : ℕ} (b : Fin nB → Fin 4)
    (xBL : LeftBeltSet tL b) (i j : ℕ) : blRegionVal R tL b xBL i j < 4 := by
  rcases fin3_cases tL with rfl | rfl | rfl <;> dsimp only [blRegionVal]
  · exact blVal0_lt4 _ _ _ _ _ _
  · exact blVal1_lt4 _ _ _ _ _ _ _
  · exact blVal2_lt4 _ _ _ _ _ _ _

def trRegionVal (C : ℕ) (tR : Fin 3) {nB : ℕ} (rO : ℕ) (b : Fin nB → Fin 4)
    (xTR : RightBeltSet tR rO b) (i j : ℕ) : ℕ :=
  match tR, xTR with
  | 0, xTR => blVal0 (bAt b (rO + 2)) (bAt b (rO + 1)) (bAt b rO) xTR.1 i (C - 1 - j)
  | 1, xTR => blVal2 (bAt b (rO + 3)) (bAt b (rO + 2)) (bAt b (rO + 1)) (bAt b rO) xTR.1 i (C - 1 - j)
  | 2, xTR => blVal1 (bAt b (rO + 3)) (bAt b (rO + 2)) (bAt b (rO + 1)) (bAt b rO) xTR.1 i (C - 1 - j)

lemma trRegionVal_lt4 (C : ℕ) (tR : Fin 3) {nB : ℕ} (rO : ℕ) (b : Fin nB → Fin 4)
    (xTR : RightBeltSet tR rO b) (i j : ℕ) : trRegionVal C tR rO b xTR i j < 4 := by
  rcases fin3_cases tR with rfl | rfl | rfl <;> dsimp only [trRegionVal]
  · exact blVal0_lt4 _ _ _ _ _ _
  · exact blVal2_lt4 _ _ _ _ _ _ _
  · exact blVal1_lt4 _ _ _ _ _ _ _

def glueEntry (R C : ℕ) (tL : Fin 3) (d : ADData R C tL) (i j : ℕ) : ℕ :=
  let bc := d.1
  let dL := d.2.1
  let dR := d.2.2.1
  let xBL := d.2.2.2.1
  let xTR := d.2.2.2.2.1
  let xTop := d.2.2.2.2.2.1
  let xBot := d.2.2.2.2.2.2
  let tR := tROf R C tL
  let nB := nBlks R C tL
  let rO := rOff R C tL
  if i + j < LStart R tL then
    extT (LStart R tL) (bAt bc.1 0) dL.1 i j
  else if R + C - 2 - dROf R tR < i + j then
    extT (dROf R tR) (bAt bc.1 (nB - 1)) dR.1 (R - 1 - i) (C - 1 - j)
  else if j = 0 ∨ (1 ≤ i ∧ i + 5 > R + j) ∨ (i = R - 1 ∧ j + (R - 1) < LStart R tL + 3 * LLen tL) then
    blRegionVal R tL bc.1 xBL i j
  else if j = C - 1 ∨ (i ≤ R - 2 ∧ j + 5 > C + i) ∨ (i = 0 ∧ RStart C tR ≤ j) then
    trRegionVal C tR rO bc.1 xTR i j
  else if i = 0 then
    let m := (j - LStart R tL) / 3
    if (j - LStart R tL) % 3 = 2 then
      if hm : m < rO then (xTop ⟨m, hm⟩).1.val else 0
    else (bAt bc.1 m).val
  else if i = R - 1 then
    let m := (R - 1 + j - LStart R tL) / 3
    if (R - 1 + j - LStart R tL) % 3 = 0 then
      if hm : m - LLen tL < nB - LLen tL then (xBot ⟨m - LLen tL, hm⟩).1.val else 0
    else (bAt bc.1 m).val
  else
    (bAt bc.1 ((i + j - LStart R tL) / 3)).val

lemma glueEntry_lt4 (R C : ℕ) (tL : Fin 3) (d : ADData R C tL) (i j : ℕ) :
    glueEntry R C tL d i j < 4 := by
  dsimp only [glueEntry]
  split_ifs
  · exact extT_lt4 _ _ _
  · exact extT_lt4 _ _ _
  · exact blRegionVal_lt4 _ _ _ _ _ _
  · exact trRegionVal_lt4 _ _ _ _ _ _ _
  · exact (d.2.2.2.2.2.1 _).1.isLt
  · omega
  · exact Fin.isLt _
  · exact (d.2.2.2.2.2.2 _).1.isLt
  · omega
  · exact Fin.isLt _
  · exact Fin.isLt _

def glueRect (R C : ℕ) (tL : Fin 3) (d : ADData R C tL) : Rect R C :=
  fun i j => ⟨glueEntry R C tL d i.val j.val, glueEntry_lt4 R C tL d i.val j.val⟩

lemma ent_glueRect (R C : ℕ) (tL : Fin 3) (d : ADData R C tL) {i j : ℕ} (hi : i < R) (hj : j < C) :
    ent (glueRect R C tL d) i j = glueEntry R C tL d i j := by
  simp [ent, glueRect, hi, hj]

lemma glueEntry_inDm {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL)
    {i j : ℕ} (hij : InDm R C i j) (hk1 : LStart R tL ≤ i + j)
    (hk2 : i + j ≤ R + C - 2 - dROf R (tROf R C tL)) :
    glueEntry R C tL d i j = (bAt d.1.1 ((i + j - LStart R tL) / 3)).val := by
  rcases hij with ⟨hi1, hi2, hj1, hj2, hsub1, hsub2⟩
  dsimp only [glueEntry]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma trRegionVal_eq_b0 {C : ℕ} (hC : 7 ≤ C) (tR : Fin 3) {nB rO : ℕ} (hr0 : rO = 0)
    (b : Fin nB → Fin 4) (xTR : RightBeltSet tR rO b) {j : ℕ} (hj1 : RStart C tR ≤ j) (hj2 : j ≤ RStart C tR + 1) :
    trRegionVal C tR rO b xTR 0 j = (bAt b 0).val := by
  subst hr0
  rcases fin3_cases tR with rfl | rfl | rfl <;> dsimp only [trRegionVal]
  · have ej : C - 1 - j = 4 ∨ C - 1 - j = 3 := by simp [RStart, fin3_val_0] at hj1 hj2; omega
    rcases ej with ej | ej <;> simp [ej, blVal0, bandVal0]
  · have ej : C - 1 - j = 5 ∨ C - 1 - j = 4 := by simp [RStart, fin3_val_1] at hj1 hj2; omega
    rcases ej with ej | ej <;> simp [ej, blVal2, bandVal1]
  · have ej : C - 1 - j = 6 ∨ C - 1 - j = 5 := by simp [RStart, fin3_val_2] at hj1 hj2; omega
    rcases ej with ej | ej <;> simp [ej, blVal1, bandVal1]

lemma trRegionVal_eq_last {C : ℕ} (hC : 7 ≤ C) (tR : Fin 3) {nB rO : ℕ} (hrO : rO + RLen tR = nB)
    (b : Fin nB → Fin 4) (xTR : RightBeltSet tR rO b) {i j : ℕ} (hjC : j < C)
    (hsum1 : RLen tR - 1 ≤ i + j - (C - 1 - (RLen tR - 1)))
    (h_edge : (tR = 0 ∧ i + (C - 1 - j) ≤ 4 ∧ 4 - i + (C - 1 - j) ≤ 1) ∨
              (tR = 1 ∧ i + (C - 1 - j) ≤ 6 ∧ 6 - i + (C - 1 - j) ≤ 1) ∨
              (tR = 2 ∧ i + (C - 1 - j) ≤ 5 ∧ 5 - i + (C - 1 - j) ≤ 1)) :
    trRegionVal C tR rO b xTR i j = (bAt b (nB - 1)).val := by
  have _ := hsum1
  rcases h_edge with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;> dsimp only [trRegionVal]
  · rw [RLen_0] at hrO
    have e : (i = 4 ∧ C - 1 - j = 0) ∨ (i = 3 ∧ (C - 1 - j = 0 ∨ C - 1 - j = 1)) := by omega
    rcases e with ⟨rfl, ej⟩ | ⟨rfl, ej | ej⟩ <;>
      simp [ej, blVal0, bandVal0, show rO + 2 = nB - 1 by omega]
  · rw [RLen_1] at hrO
    have e : (i = 6 ∧ C - 1 - j = 0) ∨ (i = 5 ∧ (C - 1 - j = 0 ∨ C - 1 - j = 1)) := by omega
    rcases e with ⟨rfl, ej⟩ | ⟨rfl, ej | ej⟩ <;>
      simp [ej, blVal2, bandVal1, show rO + 3 = nB - 1 by omega]
  · rw [RLen_2] at hrO
    have e : (i = 5 ∧ C - 1 - j = 0) ∨ (i = 4 ∧ (C - 1 - j = 0 ∨ C - 1 - j = 1)) := by omega
    rcases e with ⟨rfl, ej⟩ | ⟨rfl, ej | ej⟩ <;>
      simp [ej, blVal1, bandVal1, show rO + 3 = nB - 1 by omega]

lemma blVal0_eq_band (b0 b1 b2 : Fin 4) (p : FreeB8) {di j : ℕ}
    (hj : 1 ≤ j) (hdi : 1 ≤ di) (hdj : 4 ≤ di + j) :
    blVal0 b0 b1 b2 p di j = bandVal0 b0.val b1.val b2.val (4 - di + j) := by
  unfold blVal0; split
  all_goals first | exfalso; omega | rfl

lemma blVal1_eq_band (b0 b1 b2 b3 : Fin 4) (p : FreeA10) {di j : ℕ}
    (hj : 1 ≤ j) (hdi : 1 ≤ di) (hdj : 4 ≤ di + j) :
    blVal1 b0 b1 b2 b3 p di j = bandVal1 b0.val b1.val b2.val b3.val (5 - di + j) := by
  unfold blVal1; split
  all_goals first | exfalso; omega | rfl

lemma blVal2_eq_band (b0 b1 b2 b3 : Fin 4) (p : FreeA10) {di j : ℕ}
    (hj : 1 ≤ j) (hdi : 1 ≤ di) (hdj : 4 ≤ di + j) :
    blVal2 b0 b1 b2 b3 p di j = bandVal1 b0.val b1.val b2.val b3.val (6 - di + j) := by
  unfold blVal2; split
  all_goals first | exfalso; omega | rfl

lemma bandVal0_at_div (b0 b1 b2 : ℕ) {n : ℕ} (hn : n ≤ 8) :
    bandVal0 b0 b1 b2 n = if n / 3 = 0 then b0 else if n / 3 = 1 then b1 else b2 := by
  interval_cases n <;> rfl

lemma bandVal1_at_div (b0 b1 b2 b3 : ℕ) {n : ℕ} (hn : n ≤ 11) :
    bandVal1 b0 b1 b2 b3 n = if n / 3 = 0 then b0 else if n / 3 = 1 then b1 else if n / 3 = 2 then b2 else b3 := by
  interval_cases n <;> rfl

lemma glueEntry_TL {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL)
    {i j : ℕ} (hi : i < R) (hj : j < C) (hk : i + j ≤ LStart R tL + 2)
    (h11 : i + j = LStart R tL + 2 → 1 ≤ i ∧ 1 ≤ j) :
    glueEntry R C tL d i j = extT (LStart R tL) (bAt d.1.1 0) d.2.1.1 i j := by
  by_cases hk0 : i + j < LStart R tL
  · dsimp only [glueEntry]; rw [if_pos hk0]
  · have hge : LStart R tL ≤ i + j := by omega
    rw [extT_mid _ i j hge hk]
    have hba := blk_arith hR hRC tL
    dsimp only at hba
    have hbr : i + j ≤ R + C - 2 - dROf R (tROf R C tL) := by
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] <;>
        rcases fin3_cases tL with rfl | rfl | rfl <;> simp [dROf, LStart] at hk ⊢ <;> omega
    by_cases hk2 : i + j = LStart R tL + 2
    · obtain ⟨hi1, hj1⟩ := h11 hk2
      have hij : InDm R C i j := by
        refine ⟨hi1, ?_, hj1, ?_, ?_, ?_⟩ <;>
          rcases fin3_cases tL with rfl | rfl | rfl <;> simp [LStart] at hk2 <;> omega
      rw [glueEntry_inDm hR hRC tL d hij hge hbr, show (i + j - LStart R tL) / 3 = 0 by omega]
    · have hk1 : i + j ≤ LStart R tL + 1 := by omega
      dsimp only [glueEntry]
      rw [if_neg hk0, if_neg (by omega)]
      by_cases hBL : j = 0 ∨ (1 ≤ i ∧ i + 5 > R + j) ∨ (i = R - 1 ∧ j + (R - 1) < LStart R tL + 3 * LLen tL)
      · rw [if_pos hBL]
        rcases fin3_cases tL with rfl | rfl | rfl <;>
          dsimp only [blRegionVal, LStart, LLen_0, LLen_1, LLen_2, fin3_val_0, fin3_val_1, fin3_val_2] at hBL hk0 hk1 ⊢
        · have e1 : R - 1 - i = 4 ∨ R - 1 - i = 3 := by omega
          have e2 : j = 0 ∨ j = 1 := by omega
          rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
            simp [e1, e2, blVal0, bandVal0] <;> omega
        · have e1 : R - 1 - i = 5 ∨ R - 1 - i = 4 := by omega
          have e2 : j = 0 ∨ j = 1 := by omega
          rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
            simp [e1, e2, blVal1, bandVal1] <;> omega
        · have e1 : R - 1 - i = 6 ∨ R - 1 - i = 5 := by omega
          have e2 : j = 0 ∨ j = 1 := by omega
          rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
            simp [e1, e2, blVal2, bandVal1] <;> omega
      rw [if_neg hBL]
      by_cases hTR : j = C - 1 ∨ (i ≤ R - 2 ∧ j + 5 > C + i) ∨ (i = 0 ∧ RStart C (tROf R C tL) ≤ j)
      · rw [if_pos hTR]
        have hi0' : i = 0 ∧ RStart C (tROf R C tL) ≤ j := by
          rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at hTR ⊢ <;>
            rcases fin3_cases tL with rfl | rfl | rfl <;>
            simp only [RStart, LStart, fin3_val_0, fin3_val_1, fin3_val_2] at hTR hk1 ⊢ <;> omega
        have hRS := hba.2.2.2.2.2.2.2.1
        have hr0 : rOff R C tL = 0 := by omega
        have hj2 : j ≤ RStart C (tROf R C tL) + 1 := by omega
        rw [hi0'.1]
        exact trRegionVal_eq_b0 (by omega) (tROf R C tL) hr0 d.1.1 d.2.2.2.2.1 hi0'.2 hj2
      rw [if_neg hTR]
      by_cases hi0 : i = 0
      · rw [if_pos hi0]
        have hm : (j - LStart R tL) / 3 = 0 := by omega
        have hr : (j - LStart R tL) % 3 ≠ 2 := by omega
        rw [if_neg hr, hm]
      rw [if_neg hi0]
      have hniR : i ≠ R - 1 := by
        rcases fin3_cases tL with rfl | rfl | rfl <;>
          simp only [LStart, fin3_val_0, fin3_val_1, fin3_val_2] at hk1 <;> omega
      rw [if_neg hniR, show (i + j - LStart R tL) / 3 = 0 by omega]

private lemma br_bl_cases {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) {i j : ℕ}
    (hk1 : R + C - 2 - dROf R (tROf R C tL) ≤ i + j + 1)
    (hsum : i + j ≤ R + C - 2 - dROf R (tROf R C tL))
    (hi : i < R)
    (hBL : j = 0 ∨ (1 ≤ i ∧ i + 5 > R + j) ∨ (i = R - 1 ∧ j + (R - 1) < LStart R tL + 3 * LLen tL)) :
    i = R - 1 ∧
      ((tL = 0 ∧ (j = 3 ∨ j = 4)) ∨ (tL = 1 ∧ (j = 5 ∨ j = 6)) ∨ (tL = 2 ∧ (j = 4 ∨ j = 5))) := by
  have hd0 : dROf R 0 = R - 5 := rfl
  have hd1 : dROf R 1 = R - 7 := rfl
  have hd2 : dROf R 2 = R - 6 := rfl
  have hc : (C - R) % 3 = 0 ∨ (C - R) % 3 = 1 ∨ (C - R) % 3 = 2 := by omega
  have hcalc : ∀ (x y : Fin 3) (c : ℕ), c < 3 → (C - R) % 3 = c → (x.val + c) % 3 = y.val → tROf R C x = y := by
    intro x y c _ hcr hxy; apply Fin.ext; rw [tROf_val_eq, hcr, hxy]
  rcases fin3_cases tL with rfl | rfl | rfl <;> rcases hc with hc | hc | hc
  · rw [hcalc 0 0 0 (by omega) hc rfl, hd0] at hk1 hsum
    simp only [LStart, LLen_0, fin3_val_0] at hBL
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR, hjL⟩
    · exfalso; omega
    · exact ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩
    · exact ⟨hiR, Or.inl ⟨rfl, by omega⟩⟩
  · rw [hcalc 0 1 1 (by omega) hc rfl, hd1] at hk1 hsum
    simp only [LStart, LLen_0, fin3_val_0] at hBL
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR, hjL⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rw [hcalc 0 2 2 (by omega) hc rfl, hd2] at hk1 hsum
    simp only [LStart, LLen_0, fin3_val_0] at hBL
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR, hjL⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rw [hcalc 1 1 0 (by omega) hc rfl, hd1] at hk1 hsum
    simp only [LStart, LLen_1, fin3_val_1] at hBL
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR, hjL⟩
    · exfalso; omega
    · exfalso; omega
    · exact ⟨hiR, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
  · rw [hcalc 1 2 1 (by omega) hc rfl, hd2] at hk1 hsum
    simp only [LStart, LLen_1, fin3_val_1] at hBL
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR, hjL⟩
    · exfalso; omega
    · exfalso; omega
    · exact ⟨hiR, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
  · rw [hcalc 1 0 2 (by omega) hc rfl, hd0] at hk1 hsum
    simp only [LStart, LLen_1, fin3_val_1] at hBL
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR, hjL⟩
    · exfalso; omega
    · exfalso; omega
    · exact ⟨hiR, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
  · rw [hcalc 2 2 0 (by omega) hc rfl, hd2] at hk1 hsum
    simp only [LStart, LLen_2, fin3_val_2] at hBL
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR, hjL⟩
    · exfalso; omega
    · exfalso; omega
    · exact ⟨hiR, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩
  · rw [hcalc 2 0 1 (by omega) hc rfl, hd0] at hk1 hsum
    simp only [LStart, LLen_2, fin3_val_2] at hBL
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR, hjL⟩
    · exfalso; omega
    · exfalso; omega
    · exact ⟨hiR, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩
  · rw [hcalc 2 1 2 (by omega) hc rfl, hd1] at hk1 hsum
    simp only [LStart, LLen_2, fin3_val_2] at hBL
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR, hjL⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega

private lemma br_nBlks {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) {j : ℕ}
    (hk1 : R + C - 2 - dROf R (tROf R C tL) ≤ R - 1 + j + 1)
    (hsum : R - 1 + j ≤ R + C - 2 - dROf R (tROf R C tL))
    (he1 : LStart R tL + 3 * (nBlks R C tL - 1) = RStart C (tROf R C tL) + 3 * (RLen (tROf R C tL) - 1))
    (h10 : RStart C (tROf R C tL) + 3 * (RLen (tROf R C tL) - 1) + 2 = R + C - 2 - dROf R (tROf R C tL))
    (hj : (tL = 0 ∧ j ≤ 4) ∨ (tL = 1 ∧ 5 ≤ j ∧ j ≤ 6) ∨ (tL = 2 ∧ 4 ≤ j ∧ j ≤ 5)) :
    nBlks R C tL - 1 = if tL = 0 then 2 else 3 := by
  have hd0 : dROf R 0 = R - 5 := rfl
  have hd1 : dROf R 1 = R - 7 := rfl
  have hd2 : dROf R 2 = R - 6 := rfl
  have hcomb : LStart R tL + 3 * (nBlks R C tL - 1) + 2 = R + C - 2 - dROf R (tROf R C tL) := by omega
  rcases hj with ⟨rfl, hj0⟩ | ⟨rfl, hj1⟩ | ⟨rfl, hj2⟩
  · rw [if_pos rfl]
    have hls : LStart R 0 = R - 5 := rfl; rw [hls] at hcomb
    rcases fin3_cases (tROf R C 0) with ht | ht | ht
    · rw [ht, hd0] at hcomb hk1 hsum; omega
    · rw [ht, hd1] at hk1; omega
    · rw [ht, hd2] at hcomb hk1 hsum; omega
  · rw [if_neg (by decide)]
    have hls : LStart R 1 = R - 6 := rfl; rw [hls] at hcomb
    rcases fin3_cases (tROf R C 1) with ht | ht | ht
    · rw [ht, hd0] at hcomb hk1 hsum; omega
    · rw [ht, hd1] at hcomb hk1 hsum; omega
    · rw [ht, hd2] at hcomb hk1 hsum; omega
  · rw [if_neg (by decide)]
    have hls : LStart R 2 = R - 7 := rfl; rw [hls] at hcomb
    rcases fin3_cases (tROf R C 2) with ht | ht | ht
    · rw [ht, hd0] at hcomb hk1 hsum; omega
    · have hmodC := congrArg Fin.val ht; rw [tROf_val_eq] at hmodC
      simp only [fin3_val_1, fin3_val_2] at hmodC
      rw [ht, hd1] at hk1; omega
    · rw [ht, hd2] at hcomb hk1 hsum; omega

lemma glueEntry_BR {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL)
    {i j : ℕ} (hi : i < R) (hj : j < C)
    (hk : R + C - 2 - dROf R (tROf R C tL) ≤ i + j + 2)
    (h11 : R + C - 2 - dROf R (tROf R C tL) = i + j + 2 → i + 1 < R ∧ j + 1 < C) :
    glueEntry R C tL d i j =
      extT (dROf R (tROf R C tL)) (bAt d.1.1 (nBlks R C tL - 1)) d.2.2.1.1 (R - 1 - i) (C - 1 - j) := by
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have he1 := hba.2.2.2.2.2.2.2.2.1
  have h10 := hba.2.2.2.2.2.2.2.2.2 _ (le_refl _)
  by_cases hk0 : R + C - 2 - dROf R (tROf R C tL) < i + j
  · dsimp only [glueEntry]; rw [if_neg, if_pos hk0]
    rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at hk0 <;>
      rcases fin3_cases tL with rfl | rfl | rfl <;> simp [dROf, LStart] at hk0 ⊢ <;> omega
  · have hsum_le : i + j ≤ R + C - 2 - dROf R (tROf R C tL) := by omega
    have hrot_ge : dROf R (tROf R C tL) ≤ (R - 1 - i) + (C - 1 - j) := by omega
    have hrot_le : (R - 1 - i) + (C - 1 - j) ≤ dROf R (tROf R C tL) + 2 := by omega
    rw [extT_mid _ (R - 1 - i) (C - 1 - j) hrot_ge hrot_le]
    have hnotTL : ¬ (i + j < LStart R tL) := by
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at hk <;>
        rcases fin3_cases tL with rfl | rfl | rfl <;> simp [dROf, LStart] at hk ⊢ <;> omega
    have hlast_div : (i + j - LStart R tL) / 3 = nBlks R C tL - 1 := by omega
    by_cases hk2 : R + C - 2 - dROf R (tROf R C tL) = i + j + 2
    · obtain ⟨hi1, hj1⟩ := h11 hk2
      have hij : InDm R C i j := by
        refine ⟨?_, hi1, ?_, hj1, ?_, ?_⟩ <;>
          rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at hk2 <;>
          simp [dROf] at hk2 <;> omega
      rw [glueEntry_inDm hR hRC tL d hij (by omega) hsum_le, hlast_div]
    · have hk1 : R + C - 2 - dROf R (tROf R C tL) ≤ i + j + 1 := by omega
      dsimp only [glueEntry]
      rw [if_neg hnotTL, if_neg hk0]
      by_cases hBL : j = 0 ∨ (1 ≤ i ∧ i + 5 > R + j) ∨ (i = R - 1 ∧ j + (R - 1) < LStart R tL + 3 * LLen tL)
      · rw [if_pos hBL]
        obtain ⟨hiR, hjc⟩ := br_bl_cases hR hRC tL hk1 hsum_le hi hBL
        have hsub0 : R - 1 - i = 0 := by omega
        rcases hjc with ⟨rfl, hj34⟩ | ⟨rfl, hj56⟩ | ⟨rfl, hj45⟩ <;>
          dsimp only [blRegionVal] <;> rw [hsub0]
        · have hjle : j ≤ 4 := by rcases hj34 with rfl | rfl <;> omega
          have hn3 : nBlks R C 0 - 1 = 2 := by
            rw [hiR] at hk1 hsum_le
            exact br_nBlks hR hRC 0 hk1 hsum_le he1 h10 (Or.inl ⟨rfl, hjle⟩)
          rcases hj34 with rfl | rfl
          · have h03 : blVal0 (bAt d.1.1 0) (bAt d.1.1 1) (bAt d.1.1 2) d.2.2.2.1.1 0 3 = (bAt d.1.1 2).val := rfl
            rw [h03]; exact congrArg (fun k => (bAt d.1.1 k).val) hn3.symm
          · have h04 : blVal0 (bAt d.1.1 0) (bAt d.1.1 1) (bAt d.1.1 2) d.2.2.2.1.1 0 4 = (bAt d.1.1 2).val := rfl
            rw [h04]; exact congrArg (fun k => (bAt d.1.1 k).val) hn3.symm
        · have hjge : 5 ≤ j ∧ j ≤ 6 := by rcases hj56 with rfl | rfl <;> omega
          have hn4 : nBlks R C 1 - 1 = 3 := by
            rw [hiR] at hk1 hsum_le
            exact br_nBlks hR hRC 1 hk1 hsum_le he1 h10 (Or.inr (Or.inl ⟨rfl, hjge⟩))
          rcases hj56 with rfl | rfl
          · have h05 : blVal1 (bAt d.1.1 0) (bAt d.1.1 1) (bAt d.1.1 2) (bAt d.1.1 3) d.2.2.2.1.1 0 5 = (bAt d.1.1 3).val := rfl
            rw [h05]; exact congrArg (fun k => (bAt d.1.1 k).val) hn4.symm
          · have h06 : blVal1 (bAt d.1.1 0) (bAt d.1.1 1) (bAt d.1.1 2) (bAt d.1.1 3) d.2.2.2.1.1 0 6 = (bAt d.1.1 3).val := rfl
            rw [h06]; exact congrArg (fun k => (bAt d.1.1 k).val) hn4.symm
        · have hjge : 4 ≤ j ∧ j ≤ 5 := by rcases hj45 with rfl | rfl <;> omega
          have hn4 : nBlks R C 2 - 1 = 3 := by
            rw [hiR] at hk1 hsum_le
            exact br_nBlks hR hRC 2 hk1 hsum_le he1 h10 (Or.inr (Or.inr ⟨rfl, hjge⟩))
          rcases hj45 with rfl | rfl
          · have h04 : blVal2 (bAt d.1.1 0) (bAt d.1.1 1) (bAt d.1.1 2) (bAt d.1.1 3) d.2.2.2.1.1 0 4 = (bAt d.1.1 3).val := rfl
            rw [h04]; exact congrArg (fun k => (bAt d.1.1 k).val) hn4.symm
          · have h05 : blVal2 (bAt d.1.1 0) (bAt d.1.1 1) (bAt d.1.1 2) (bAt d.1.1 3) d.2.2.2.1.1 0 5 = (bAt d.1.1 3).val := rfl
            rw [h05]; exact congrArg (fun k => (bAt d.1.1 k).val) hn4.symm
      rw [if_neg hBL]
      by_cases hTR : j = C - 1 ∨ (i ≤ R - 2 ∧ j + 5 > C + i) ∨ (i = 0 ∧ RStart C (tROf R C tL) ≤ j)
      · rw [if_pos hTR]
        have hrO := hba.2.2.2.2.2.2.1
        have hd0 : dROf R 0 = R - 5 := rfl
        have hd1 : dROf R 1 = R - 7 := rfl
        have hd2 : dROf R 2 = R - 6 := rfl
        have hs0 : RStart C 0 = C - 5 := rfl
        have hs1 : RStart C 1 = C - 6 := rfl
        have hs2 : RStart C 2 = C - 7 := rfl
        have h_edge : (tROf R C tL = 0 ∧ i + (C - 1 - j) ≤ 4 ∧ 4 - i + (C - 1 - j) ≤ 1) ∨
                      (tROf R C tL = 1 ∧ i + (C - 1 - j) ≤ 6 ∧ 6 - i + (C - 1 - j) ≤ 1) ∨
                      (tROf R C tL = 2 ∧ i + (C - 1 - j) ≤ 5 ∧ 5 - i + (C - 1 - j) ≤ 1) := by
          rcases fin3_cases (tROf R C tL) with ht | ht | ht
          · rw [ht] at hk1 hsum_le hTR; rw [hd0] at hk1 hsum_le; rw [hs0] at hTR
            rcases hTR with hjC | ⟨_, hji⟩ | ⟨hi0, _⟩
            · exact Or.inl ⟨ht, by omega, by omega⟩
            · exact Or.inl ⟨ht, by omega, by omega⟩
            · exfalso; omega
          · rw [ht] at hk1 hsum_le hTR; rw [hd1] at hk1 hsum_le; rw [hs1] at hTR
            rcases hTR with hjC | ⟨_, hji⟩ | ⟨hi0, _⟩
            · exact Or.inr (Or.inl ⟨ht, by omega, by omega⟩)
            · exact Or.inr (Or.inl ⟨ht, by omega, by omega⟩)
            · exfalso; omega
          · rw [ht] at hk1 hsum_le hTR; rw [hd2] at hk1 hsum_le; rw [hs2] at hTR
            rcases hTR with hjC | ⟨_, hji⟩ | ⟨hi0, _⟩
            · exact Or.inr (Or.inr ⟨ht, by omega, by omega⟩)
            · exact Or.inr (Or.inr ⟨ht, by omega, by omega⟩)
            · exfalso; omega
        exact trRegionVal_eq_last (by omega) (tROf R C tL) hrO d.1.1 d.2.2.2.2.1 hj (by omega) h_edge
      rw [if_neg hTR]
      have hni0 : i ≠ 0 := by
        intro hi0; subst hi0
        rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at hk1 <;>
          dsimp only [dROf] at hk1 <;> omega
      rw [if_neg hni0]
      by_cases hiR : i = R - 1
      · rw [if_pos hiR]
        have hmod : (R - 1 + j - LStart R tL) % 3 ≠ 0 := by rw [hiR] at hk1 hsum_le; omega
        rw [hiR] at hlast_div
        rw [if_neg hmod, hlast_div]
      · rw [if_neg hiR, hlast_div]

lemma blBox_le_BR {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) {i j : ℕ}
    (hbox : match tL with | 0 => R - 5 ≤ i ∧ i < R ∧ j ≤ 4 | 1 => R - 6 ≤ i ∧ i < R ∧ j ≤ 6 | 2 => R - 7 ≤ i ∧ i < R ∧ j ≤ 5) :
    i + j ≤ R + C - 2 - dROf R (tROf R C tL) := by
  have hc : (C - R) % 3 = 0 ∨ (C - R) % 3 = 1 ∨ (C - R) % 3 = 2 := by omega
  have hcalc : ∀ (x y : Fin 3) (c : ℕ), c < 3 → (C - R) % 3 = c → (x.val + c) % 3 = y.val → tROf R C x = y := by
    intro x y c _ hcr hxy; apply Fin.ext; rw [tROf_val_eq, hcr, hxy]
  rcases fin3_cases tL with rfl | rfl | rfl <;> rcases hc with hc | hc | hc
  · rw [hcalc 0 0 0 (by omega) hc rfl]; simp [dROf]; omega
  · rw [hcalc 0 1 1 (by omega) hc rfl]; simp [dROf]; omega
  · rw [hcalc 0 2 2 (by omega) hc rfl]; simp [dROf]; omega
  · rw [hcalc 1 1 0 (by omega) hc rfl]; simp [dROf]; omega
  · rw [hcalc 1 2 1 (by omega) hc rfl]; simp [dROf]; omega
  · rw [hcalc 1 0 2 (by omega) hc rfl]; simp [dROf]; omega
  · rw [hcalc 2 2 0 (by omega) hc rfl]; simp [dROf]; omega
  · rw [hcalc 2 0 1 (by omega) hc rfl]; simp [dROf]; omega
  · rw [hcalc 2 1 2 (by omega) hc rfl]; simp [dROf]; omega

lemma trBox_ge_TL {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) {i j : ℕ}
    (hbox : match tROf R C tL with | 0 => i ≤ 4 ∧ C - 5 ≤ j | 1 => i ≤ 6 ∧ C - 6 ≤ j | 2 => i ≤ 5 ∧ C - 7 ≤ j) :
    LStart R tL ≤ i + j := by
  have hc : (C - R) % 3 = 0 ∨ (C - R) % 3 = 1 ∨ (C - R) % 3 = 2 := by omega
  have hcalc : ∀ (x y : Fin 3) (c : ℕ), c < 3 → (C - R) % 3 = c → (x.val + c) % 3 = y.val → tROf R C x = y := by
    intro x y c _ hcr hxy; apply Fin.ext; rw [tROf_val_eq, hcr, hxy]
  rcases fin3_cases tL with rfl | rfl | rfl <;> rcases hc with hc | hc | hc <;>
    simp [LStart, fin3_val_0, fin3_val_1, fin3_val_2]
  · rw [hcalc 0 0 0 (by omega) hc rfl] at hbox; omega
  · rw [hcalc 0 1 1 (by omega) hc rfl] at hbox; omega
  · rw [hcalc 0 2 2 (by omega) hc rfl] at hbox; omega
  · rw [hcalc 1 1 0 (by omega) hc rfl] at hbox; omega
  · rw [hcalc 1 2 1 (by omega) hc rfl] at hbox; omega
  · rw [hcalc 1 0 2 (by omega) hc rfl] at hbox; omega
  · rw [hcalc 2 2 0 (by omega) hc rfl] at hbox; omega
  · rw [hcalc 2 0 1 (by omega) hc rfl] at hbox; omega
  · rw [hcalc 2 1 2 (by omega) hc rfl] at hbox; omega

lemma trRegionVal_eq_band_aux (C : ℕ) (tR : Fin 3) {nB rO : ℕ} (b : Fin nB → Fin 4)
    (xTR : RightBeltSet tR rO b) {i j : ℕ}
    (hj : 1 ≤ C - 1 - j) (hi : 1 ≤ i) (hij : 4 ≤ i + (C - 1 - j)) :
    trRegionVal C tR rO b xTR i j =
      if tR = 0 then bandVal0 (bAt b (rO + 2)).val (bAt b (rO + 1)).val (bAt b rO).val (4 - i + (C - 1 - j))
      else if tR = 1 then bandVal1 (bAt b (rO + 3)).val (bAt b (rO + 2)).val (bAt b (rO + 1)).val (bAt b rO).val (6 - i + (C - 1 - j))
      else bandVal1 (bAt b (rO + 3)).val (bAt b (rO + 2)).val (bAt b (rO + 1)).val (bAt b rO).val (5 - i + (C - 1 - j)) := by
  rcases fin3_cases tR with rfl | rfl | rfl <;> dsimp only [trRegionVal]
  · exact blVal0_eq_band _ _ _ _ hj hi hij
  · exact blVal2_eq_band _ _ _ _ _ hj hi hij
  · exact blVal1_eq_band _ _ _ _ _ hj hi hij

lemma trRegionVal_77_56 (tR : Fin 3) {nB rO : ℕ} (b : Fin nB → Fin 4)
    (xTR : RightBeltSet tR rO b) (ht : tR = 1) (hr0 : rO = 0) :
    trRegionVal 7 tR rO b xTR 5 6 = (bAt b 3).val := by
  subst ht; subst hr0; simp [trRegionVal, blVal2, bandVal1]

lemma trRegionVal_7C_C2 (C : ℕ) (tR : Fin 3) {nB rO : ℕ} (b : Fin nB → Fin 4)
    (xTR : RightBeltSet tR rO b) (ht : tR = 1) :
    trRegionVal C tR rO b xTR 6 (C - 2) = (bAt b (rO + 3)).val := by
  subst ht
  have : C - 1 - (C - 2) = 1 ∨ C - 1 - (C - 2) = 0 := by omega
  rcases this with e | e <;> simp [trRegionVal, blVal2, bandVal1, e]

lemma trRegionVal_77_0j (tR : Fin 3) {nB rO : ℕ} (b : Fin nB → Fin 4)
    (xTR : RightBeltSet tR rO b) (ht : tR = 2) (hr0 : rO = 0) {j : ℕ} (hj : j ≤ 1) :
    trRegionVal 7 tR rO b xTR 0 j = (bAt b 0).val := by
  subst ht; subst hr0
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [trRegionVal, blVal1, bandVal1]

set_option maxHeartbeats 400000 in
lemma glueEntry_blRegion {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL)
    {i j : ℕ} (hi : i < R) (hj : j < C) (hk1 : LStart R tL ≤ i + j) (hwi : j ≤ i + 1)
    (hbox : if tL = 0 then R - 5 ≤ i ∧ j ≤ 4 else if tL = 1 then R - 6 ≤ i ∧ j ≤ 6 else R - 7 ≤ i ∧ j ≤ 5)
    (h7 : R = 7 → tL = 2 → i = 0 → j ≤ 1) :
    glueEntry R C tL d i j = blRegionVal R tL d.1.1 d.2.2.2.1 i j := by
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hbox0 : tL = 0 → R - 5 ≤ i ∧ j ≤ 4 := fun h => by
    rw [h, if_pos rfl] at hbox; exact hbox
  have hbox1 : tL = 1 → R - 6 ≤ i ∧ j ≤ 6 := fun h => by
    rw [h, if_neg (by decide), if_pos rfl] at hbox; exact hbox
  have hbox2 : tL = 2 → R - 7 ≤ i ∧ j ≤ 5 := fun h => by
    rw [h, if_neg (by decide), if_neg (by decide)] at hbox; exact hbox
  have hk2 : i + j ≤ R + C - 2 - dROf R (tROf R C tL) := by
    apply blBox_le_BR hR hRC tL
    rcases fin3_cases tL with rfl | rfl | rfl
    · obtain ⟨h1, h2⟩ := hbox0 rfl; exact ⟨h1, hi, h2⟩
    · obtain ⟨h1, h2⟩ := hbox1 rfl; exact ⟨h1, hi, h2⟩
    · obtain ⟨h1, h2⟩ := hbox2 rfl; exact ⟨h1, hi, h2⟩
  dsimp only [glueEntry]
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases hBL : j = 0 ∨ (1 ≤ i ∧ i + 5 > R + j) ∨ (i = R - 1 ∧ j + (R - 1) < LStart R tL + 3 * LLen tL)
  · rw [if_pos hBL]
  rw [if_neg hBL]
  by_cases hTR : j = C - 1 ∨ (i ≤ R - 2 ∧ j + 5 > C + i) ∨ (i = 0 ∧ RStart C (tROf R C tL) ≤ j)
  · rw [if_pos hTR]
    have hC7_or : (C = 7 ∧ R = 7 ∧ tL = 1 ∧ i = 5 ∧ j = 6) ∨
                 (R = 7 ∧ tL = 2 ∧ i = 0 ∧ j ≤ 1 ∧ C = 7) := by
      have hc : (C - R) % 3 = 0 ∨ (C - R) % 3 = 1 ∨ (C - R) % 3 = 2 := by omega
      have hcalc : ∀ (x y : Fin 3) (c : ℕ), c < 3 → (C - R) % 3 = c → (x.val + c) % 3 = y.val → tROf R C x = y := by
        intro x y c _ hcr hxy; apply Fin.ext; rw [tROf_val_eq, hcr, hxy]
      have hs0 : RStart C 0 = C - 5 := rfl
      have hs1 : RStart C 1 = C - 6 := rfl
      have hs2 : RStart C 2 = C - 7 := rfl
      rcases fin3_cases tL with rfl | rfl | rfl <;> rcases hc with hc | hc | hc
      · obtain ⟨_, _⟩ := hbox0 rfl; rw [hcalc 0 0 0 (by omega) hc rfl, hs0] at hTR
        rcases hTR with hjC | ⟨_, hji⟩ | ⟨rfl, _⟩ <;> exfalso <;> omega
      · obtain ⟨_, _⟩ := hbox0 rfl; rw [hcalc 0 1 1 (by omega) hc rfl, hs1] at hTR
        rcases hTR with hjC | ⟨_, hji⟩ | ⟨rfl, _⟩ <;> exfalso <;> omega
      · obtain ⟨_, _⟩ := hbox0 rfl; rw [hcalc 0 2 2 (by omega) hc rfl, hs2] at hTR
        rcases hTR with hjC | ⟨_, hji⟩ | ⟨rfl, _⟩ <;> exfalso <;> omega
      · obtain ⟨_, _⟩ := hbox1 rfl; rw [hcalc 1 1 0 (by omega) hc rfl, hs1] at hTR
        rcases hTR with hjC | ⟨_, hji⟩ | ⟨rfl, _⟩
        · have hi56 : i = 5 ∨ i = 6 := by omega
          rcases hi56 with rfl | rfl
          · exact Or.inl ⟨by omega, by omega, rfl, rfl, by omega⟩
          · exfalso
            have : j + (R - 1) < LStart R 1 + 3 * LLen 1 := by
              simp only [LStart, LLen_1, fin3_val_1]; omega
            exact hBL (Or.inr (Or.inr ⟨by omega, this⟩))
        · exfalso; omega
        · exfalso; omega
      · obtain ⟨_, _⟩ := hbox1 rfl; rw [hcalc 1 2 1 (by omega) hc rfl, hs2] at hTR
        rcases hTR with hjC | ⟨_, hji⟩ | ⟨rfl, _⟩ <;> exfalso <;> omega
      · obtain ⟨_, _⟩ := hbox1 rfl; rw [hcalc 1 0 2 (by omega) hc rfl, hs0] at hTR
        rcases hTR with hjC | ⟨_, hji⟩ | ⟨rfl, _⟩ <;> exfalso <;> omega
      · obtain ⟨_, _⟩ := hbox2 rfl; rw [hcalc 2 2 0 (by omega) hc rfl, hs2] at hTR
        rcases hTR with hjC | ⟨_, hji⟩ | ⟨rfl, _⟩
        · exfalso; omega
        · exfalso; omega
        · have hR7' : R = 7 := by omega
          have hj1 := h7 hR7' rfl rfl
          exact Or.inr ⟨hR7', rfl, rfl, hj1, by omega⟩
      · obtain ⟨_, _⟩ := hbox2 rfl; rw [hcalc 2 0 1 (by omega) hc rfl, hs0] at hTR
        rcases hTR with hjC | ⟨_, hji⟩ | ⟨rfl, _⟩
        · exfalso; omega
        · exfalso; omega
        · exfalso; have := h7 (by omega) rfl rfl; omega
      · obtain ⟨_, _⟩ := hbox2 rfl; rw [hcalc 2 1 2 (by omega) hc rfl, hs1] at hTR
        rcases hTR with hjC | ⟨_, hji⟩ | ⟨rfl, _⟩
        · exfalso; omega
        · exfalso; omega
        · exfalso; have := h7 (by omega) rfl rfl; omega
    rcases hC7_or with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hj1, rfl⟩
    · have ht1 : tROf 7 7 1 = 1 := by decide
      have hr0 : rOff 7 7 1 = 0 := by
        have hRS := hba.2.2.2.2.2.2.2.1; rw [ht1] at hRS; simp [LStart, RStart, fin3_val_1] at hRS; omega
      rw [trRegionVal_77_56 (tROf 7 7 1) d.1.1 d.2.2.2.2.1 ht1 hr0]
      simp [blRegionVal, blVal1, bandVal1]
    · have ht2 : tROf 7 7 2 = 2 := by decide
      have hr0 : rOff 7 7 2 = 0 := by
        have hRS := hba.2.2.2.2.2.2.2.1; rw [ht2] at hRS; simp [LStart, RStart, fin3_val_2] at hRS; omega
      rw [trRegionVal_77_0j (tROf 7 7 2) d.1.1 d.2.2.2.2.1 ht2 hr0 hj1]
      dsimp only [blRegionVal]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [blVal2, bandVal1]
  rw [if_neg hTR]
  by_cases hi0 : i = 0
  · rw [if_pos hi0]
    have hR7 : R = 7 ∧ tL = 2 ∧ j ≤ 1 := by
      rcases fin3_cases tL with rfl | rfl | rfl
      · obtain ⟨_, _⟩ := hbox0 rfl; simp [LStart, fin3_val_0] at hk1; omega
      · obtain ⟨_, _⟩ := hbox1 rfl; simp [LStart, fin3_val_1] at hk1; omega
      · obtain ⟨_, _⟩ := hbox2 rfl; simp [LStart, fin3_val_2] at hk1; exact ⟨by omega, rfl, h7 (by omega) rfl hi0⟩
    rcases hR7 with ⟨rfl, rfl, hj1⟩
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact absurd (Or.inl rfl) hBL
    · simp [hi0, LStart, fin3_val_2, blRegionVal, blVal2, bandVal1]
  rw [if_neg hi0]
  by_cases hiR : i = R - 1
  · exfalso
    have hjlt : j + (R - 1) < LStart R tL + 3 * LLen tL := by
      rcases fin3_cases tL with rfl | rfl | rfl
      · obtain ⟨_, _⟩ := hbox0 rfl; simp [LStart, LLen_0, fin3_val_0]; omega
      · obtain ⟨_, _⟩ := hbox1 rfl; simp [LStart, LLen_1, fin3_val_1]; omega
      · obtain ⟨_, _⟩ := hbox2 rfl; simp [LStart, LLen_2, fin3_val_2]; omega
    exact hBL (Or.inr (Or.inr ⟨hiR, hjlt⟩))
  rw [if_neg hiR]
  rcases fin3_cases tL with rfl | rfl | rfl <;> dsimp only [blRegionVal]
  · obtain ⟨_, _⟩ := hbox0 rfl
    simp [LStart, fin3_val_0] at hk1 hBL hi0 hiR
    rw [blVal0_eq_band _ _ _ _ (by omega) (by omega) (by omega), bandVal0_at_div _ _ _ (by omega)]
    have e : (i + j - LStart R 0) / 3 = (4 - (R - 1 - i) + j) / 3 := by simp [LStart, fin3_val_0]; omega
    rw [e]; split_ifs with h0 h1
    · rw [h0]
    · rw [h1]
    · rw [show (4 - (R - 1 - i) + j) / 3 = 2 by omega]
  · obtain ⟨_, _⟩ := hbox1 rfl
    simp [LStart, fin3_val_1] at hk1 hBL hi0 hiR
    rw [blVal1_eq_band _ _ _ _ _ (by omega) (by omega) (by omega), bandVal1_at_div _ _ _ _ (by omega)]
    have e : (i + j - LStart R 1) / 3 = (5 - (R - 1 - i) + j) / 3 := by simp [LStart, fin3_val_1]; omega
    rw [e]; split_ifs with h0 h1 h2
    · rw [h0]
    · rw [h1]
    · rw [h2]
    · rw [show (5 - (R - 1 - i) + j) / 3 = 3 by omega]
  · obtain ⟨_, _⟩ := hbox2 rfl
    simp [LStart, fin3_val_2] at hk1 hBL hi0 hiR
    rw [blVal2_eq_band _ _ _ _ _ (by omega) (by omega) (by omega), bandVal1_at_div _ _ _ _ (by omega)]
    have e : (i + j - LStart R 2) / 3 = (6 - (R - 1 - i) + j) / 3 := by simp [LStart, fin3_val_2]; omega
    rw [e]; split_ifs with h0 h1 h2
    · rw [h0]
    · rw [h1]
    · rw [h2]
    · rw [show (6 - (R - 1 - i) + j) / 3 = 3 by omega]

private lemma tr_bl_overlap {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) {i j : ℕ}
    (hwi : C - R + i ≤ j + 1)
    (hbox : if tROf R C tL = 0 then i ≤ 4 ∧ C - 5 ≤ j else if tROf R C tL = 1 then i ≤ 6 ∧ C - 6 ≤ j else i ≤ 5 ∧ C - 7 ≤ j)
    (h7R : R = 7 → tROf R C tL = 1 → i = 6 → C - 2 ≤ j)
    (hBL : j = 0 ∨ (1 ≤ i ∧ i + 5 > R + j) ∨ (i = R - 1 ∧ j + (R - 1) < LStart R tL + 3 * LLen tL)) :
    (C = 7 ∧ R = 7 ∧ tL = 1 ∧ i = 6 ∧ (j = 5 ∨ j = 6)) ∨
      (C = 7 ∧ R = 7 ∧ tL = 2 ∧ j = 0 ∧ (i = 0 ∨ i = 1)) := by
  have hc : (C - R) % 3 = 0 ∨ (C - R) % 3 = 1 ∨ (C - R) % 3 = 2 := by omega
  have hcalc : ∀ (x y : Fin 3) (c : ℕ), c < 3 → (C - R) % 3 = c → (x.val + c) % 3 = y.val → tROf R C x = y := by
    intro x y c _ hcr hxy; apply Fin.ext; rw [tROf_val_eq, hcr, hxy]
  have hbox0 : tROf R C tL = 0 → i ≤ 4 ∧ C - 5 ≤ j := fun ht => by
    rw [ht] at hbox; rw [if_pos rfl] at hbox; exact hbox
  have hbox1 : tROf R C tL = 1 → i ≤ 6 ∧ C - 6 ≤ j := fun ht => by
    rw [ht] at hbox; rw [if_neg (by decide), if_pos rfl] at hbox; exact hbox
  have hbox2 : tROf R C tL = 2 → i ≤ 5 ∧ C - 7 ≤ j := fun ht => by
    rw [ht] at hbox; rw [if_neg (by decide), if_neg (by decide)] at hbox; exact hbox
  rcases fin3_cases tL with rfl | rfl | rfl <;> rcases hc with hc | hc | hc
  · have ht := hcalc 0 0 0 (by omega) hc rfl; obtain ⟨_, _⟩ := hbox0 ht
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR', hjL⟩ <;> (try simp only [LStart, LLen_0, fin3_val_0] at hjL) <;> omega
  · have ht := hcalc 0 1 1 (by omega) hc rfl; obtain ⟨_, _⟩ := hbox1 ht
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR', hjL⟩ <;> (try simp only [LStart, LLen_0, fin3_val_0] at hjL) <;> omega
  · have ht := hcalc 0 2 2 (by omega) hc rfl; obtain ⟨_, _⟩ := hbox2 ht
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR', hjL⟩ <;> (try simp only [LStart, LLen_0, fin3_val_0] at hjL) <;> omega
  · have ht := hcalc 1 1 0 (by omega) hc rfl; obtain ⟨_, _⟩ := hbox1 ht
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR', hjL⟩
    · exfalso; omega
    · exfalso; omega
    · simp only [LStart, LLen_1, fin3_val_1] at hjL
      have hR7 : R = 7 := by omega
      have hjC2 : C - 2 ≤ j := h7R hR7 ht (by omega)
      exact Or.inl ⟨by omega, hR7, rfl, by omega, by omega⟩
  · have ht := hcalc 1 2 1 (by omega) hc rfl; obtain ⟨_, _⟩ := hbox2 ht
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR', hjL⟩ <;> (try simp only [LStart, LLen_1, fin3_val_1] at hjL) <;> omega
  · have ht := hcalc 1 0 2 (by omega) hc rfl; obtain ⟨_, _⟩ := hbox0 ht
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR', hjL⟩ <;> (try simp only [LStart, LLen_1, fin3_val_1] at hjL) <;> omega
  · have ht := hcalc 2 2 0 (by omega) hc rfl; obtain ⟨_, _⟩ := hbox2 ht
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR', hjL⟩
    · exact Or.inr ⟨by omega, by omega, rfl, hj0, by omega⟩
    · exfalso; omega
    · exfalso; simp only [LStart, LLen_2, fin3_val_2] at hjL; omega
  · have ht := hcalc 2 0 1 (by omega) hc rfl; obtain ⟨_, _⟩ := hbox0 ht
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR', hjL⟩ <;> (try simp only [LStart, LLen_2, fin3_val_2] at hjL) <;> omega
  · have ht := hcalc 2 1 2 (by omega) hc rfl; obtain ⟨_, _⟩ := hbox1 ht
    rcases hBL with hj0 | ⟨_, hji⟩ | ⟨hiR', hjL⟩ <;> (try simp only [LStart, LLen_2, fin3_val_2] at hjL) <;> omega

private lemma tr_div_arith0 {a b : ℕ} (h : a + b = 8) : a / 3 = 2 - b / 3 := by omega
private lemma tr_div_arith1 {a b : ℕ} (h : a + b = 11) : a / 3 = 3 - b / 3 := by omega
private lemma tr_div3_cases0 {b : ℕ} (hb : b ≤ 8) : b / 3 = 0 ∨ b / 3 = 1 ∨ b / 3 = 2 := by omega
private lemma tr_div3_cases1 {b : ℕ} (hb : b ≤ 11) : b / 3 = 0 ∨ b / 3 = 1 ∨ b / 3 = 2 ∨ b / 3 = 3 := by omega

private lemma tr_band_agree {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tR : Fin 3) (b : ℕ → ℕ)
    {i j rO : ℕ} (hi : i < R) (hj : j < C) (h1j : 1 ≤ C - 1 - j) (hi0 : i ≠ 0)
    (h4ij : 4 ≤ i + (C - 1 - j))
    (hbox : if tR = 0 then i ≤ 4 ∧ C - 5 ≤ j else if tR = 1 then i ≤ 6 ∧ C - 6 ≤ j else i ≤ 5 ∧ C - 7 ≤ j)
    (hk2 : i + j ≤ R + C - 2 - dROf R tR) :
    b (rO + (i + j - RStart C tR) / 3) =
      if tR = 0 then bandVal0 (b (rO + 2)) (b (rO + 1)) (b rO) (4 - i + (C - 1 - j))
      else if tR = 1 then bandVal1 (b (rO + 3)) (b (rO + 2)) (b (rO + 1)) (b rO) (6 - i + (C - 1 - j))
      else bandVal1 (b (rO + 3)) (b (rO + 2)) (b (rO + 1)) (b rO) (5 - i + (C - 1 - j)) := by
  rcases fin3_cases tR with rfl | rfl | rfl
  · have h1 : i ≤ 4 ∧ C - 5 ≤ j := by simpa using hbox
    have hs : RStart C 0 = C - 5 := rfl
    have hd : dROf R 0 = R - 5 := rfl
    rw [hs]; rw [hd] at hk2
    have hn8 : 4 - i + (C - 1 - j) ≤ 8 := by omega
    rw [if_pos rfl, bandVal0_at_div _ _ _ hn8]
    have hsum8 : (4 - i + (C - 1 - j)) + (i + j - (C - 5)) = 8 := by omega
    rw [tr_div_arith0 hsum8]
    have hb8 : i + j - (C - 5) ≤ 8 := by omega
    rcases tr_div3_cases0 hb8 with ed | ed | ed <;> simp [ed]
  · have h1 : i ≤ 6 ∧ C - 6 ≤ j := by simpa using hbox
    have hs : RStart C 1 = C - 6 := rfl
    have hd : dROf R 1 = R - 7 := rfl
    rw [hs]; rw [hd] at hk2
    have hn11 : 6 - i + (C - 1 - j) ≤ 11 := by omega
    rw [if_neg (by decide), if_pos rfl, bandVal1_at_div _ _ _ _ hn11]
    have hsum11 : (6 - i + (C - 1 - j)) + (i + j - (C - 6)) = 11 := by omega
    rw [tr_div_arith1 hsum11]
    have hb11 : i + j - (C - 6) ≤ 11 := by omega
    rcases tr_div3_cases1 hb11 with ed | ed | ed | ed <;> simp [ed]
  · have h1 : i ≤ 5 ∧ C - 7 ≤ j := by simpa using hbox
    have hs : RStart C 2 = C - 7 := rfl
    have hd : dROf R 2 = R - 6 := rfl
    rw [hs]; rw [hd] at hk2
    have hn11 : 5 - i + (C - 1 - j) ≤ 11 := by omega
    rw [if_neg (by decide), if_neg (by decide), bandVal1_at_div _ _ _ _ hn11]
    have hsum11 : (5 - i + (C - 1 - j)) + (i + j - (C - 7)) = 11 := by omega
    rw [tr_div_arith1 hsum11]
    have hb11 : i + j - (C - 7) ≤ 11 := by omega
    rcases tr_div3_cases1 hb11 with ed | ed | ed | ed <;> simp [ed]

lemma glueEntry_trRegion {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL)
    {i j : ℕ} (hi : i < R) (hj : j < C) (hk2 : i + j ≤ R + C - 2 - dROf R (tROf R C tL))
    (hwi : C - R + i ≤ j + 1)
    (hbox : if tROf R C tL = 0 then i ≤ 4 ∧ C - 5 ≤ j else if tROf R C tL = 1 then i ≤ 6 ∧ C - 6 ≤ j else i ≤ 5 ∧ C - 7 ≤ j)
    (h7R : R = 7 → tROf R C tL = 1 → i = 6 → C - 2 ≤ j) :
    glueEntry R C tL d i j = trRegionVal C (tROf R C tL) (rOff R C tL) d.1.1 d.2.2.2.2.1 i j := by
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hk1 : LStart R tL ≤ i + j := by
    apply trBox_ge_TL hR hRC tL
    rcases fin3_cases (tROf R C tL) with ht | ht | ht
    · rw [ht]; rw [ht, if_pos rfl] at hbox; exact hbox
    · rw [ht]; rw [ht, if_neg (by decide), if_pos rfl] at hbox; exact hbox
    · rw [ht]; rw [ht, if_neg (by decide), if_neg (by decide)] at hbox; exact hbox
  have hrO := hba.2.2.2.2.2.2.1
  have hRS := hba.2.2.2.2.2.2.2.1
  have he1 := hba.2.2.2.2.2.2.2.2.1
  have h10 := hba.2.2.2.2.2.2.2.2.2 _ (le_refl _)
  dsimp only [glueEntry]
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases hBL : j = 0 ∨ (1 ≤ i ∧ i + 5 > R + j) ∨ (i = R - 1 ∧ j + (R - 1) < LStart R tL + 3 * LLen tL)
  · rw [if_pos hBL]
    rcases tr_bl_overlap hR hRC tL hwi hbox h7R hBL with ⟨rfl, rfl, rfl, rfl, hj56⟩ | ⟨rfl, rfl, rfl, rfl, hi01⟩
    · have ht1 : tROf 7 7 1 = 1 := by decide
      have hr0 : rOff 7 7 1 = 0 := by
        rw [ht1] at hRS; simp only [LStart, RStart, fin3_val_1] at hRS; omega
      have h_l : blRegionVal 7 1 d.1.1 d.2.2.2.1 6 j = (bAt d.1.1 3).val := by
        dsimp only [blRegionVal]; rcases hj56 with rfl | rfl <;> rfl
      have h_r : trRegionVal 7 (tROf 7 7 1) (rOff 7 7 1) d.1.1 d.2.2.2.2.1 6 j = (bAt d.1.1 3).val := by
        rcases hj56 with rfl | rfl
        · have heq := trRegionVal_7C_C2 7 (tROf 7 7 1) d.1.1 d.2.2.2.2.1 ht1
          change trRegionVal 7 (tROf 7 7 1) (rOff 7 7 1) d.1.1 d.2.2.2.2.1 6 (7 - 2) = (bAt d.1.1 3).val
          exact heq.trans (congrArg (fun k => (bAt d.1.1 (k + 3)).val) hr0)
        · have hd3 := trRegionVal_eq_last (i := 6) (by omega) (tROf 7 7 1) hrO d.1.1 d.2.2.2.2.1 hj (by rw [ht1, RLen_1]; omega)
            (Or.inr (Or.inl ⟨ht1, by omega, by omega⟩))
          have hn4 : nBlks 7 7 1 = 4 := by decide
          rw [hd3]
          exact congrArg (fun k => (bAt d.1.1 k).val) (by rw [hn4])
      exact h_l.trans h_r.symm
    · have ht2 : tROf 7 7 2 = 2 := by decide
      have hr0 : rOff 7 7 2 = 0 := by
        rw [ht2] at hRS; simp only [LStart, RStart, fin3_val_2] at hRS; omega
      have h_l : blRegionVal 7 2 d.1.1 d.2.2.2.1 i 0 = (bAt d.1.1 0).val := by
        dsimp only [blRegionVal]; rcases hi01 with rfl | rfl <;> rfl
      have h_r : trRegionVal 7 (tROf 7 7 2) (rOff 7 7 2) d.1.1 d.2.2.2.2.1 i 0 = (bAt d.1.1 0).val := by
        rcases hi01 with rfl | rfl
        · exact trRegionVal_77_0j (tROf 7 7 2) d.1.1 d.2.2.2.2.1 ht2 hr0 (by omega)
        · have h1j : 1 ≤ 7 - 1 - 0 := by omega
          have h4ij : 4 ≤ 1 + (7 - 1 - 0) := by omega
          rw [trRegionVal_eq_band_aux 7 (tROf 7 7 2) d.1.1 d.2.2.2.2.1 h1j (by omega) h4ij]
          rw [if_neg (by rw [ht2]; decide), if_neg (by rw [ht2]; decide)]
          rw [bandVal1_at_div _ _ _ _ (by omega)]
          have hdiv3 : (5 - 1 + (7 - 1 - 0)) / 3 = 3 := by decide
          rw [hdiv3, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
          exact congrArg (fun k => (bAt d.1.1 k).val) hr0
      exact h_l.trans h_r.symm
  rw [if_neg hBL]
  by_cases hTR : j = C - 1 ∨ (i ≤ R - 2 ∧ j + 5 > C + i) ∨ (i = 0 ∧ RStart C (tROf R C tL) ≤ j)
  · rw [if_pos hTR]
  rw [if_neg hTR]
  by_cases hi0 : i = 0
  · exfalso
    have hRSj : RStart C (tROf R C tL) ≤ j := by
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at hbox ⊢
      · rw [if_pos rfl] at hbox; simp only [RStart, fin3_val_0]; omega
      · rw [if_neg (by decide), if_pos rfl] at hbox; simp only [RStart, fin3_val_1]; omega
      · rw [if_neg (by decide), if_neg (by decide)] at hbox; simp only [RStart, fin3_val_2]; omega
    exact hTR (Or.inr (Or.inr ⟨hi0, hRSj⟩))
  rw [if_neg hi0]
  by_cases hiR : i = R - 1
  · rw [if_pos hiR]
    have hC7 : R = 7 ∧ tROf R C tL = 1 ∧ C - 2 ≤ j := by
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at hbox hk2
      · rw [if_pos rfl] at hbox; have : dROf R 0 = R - 5 := rfl; rw [this] at hk2; omega
      · rw [if_neg (by decide), if_pos rfl] at hbox; exact ⟨by omega, ht, h7R (by omega) ht (by omega)⟩
      · rw [if_neg (by decide), if_neg (by decide)] at hbox; have : dROf R 2 = R - 6 := rfl; rw [this] at hk2; omega
    rcases hC7 with ⟨hR7, ht1, hjC2⟩
    have hj6 : j = C - 1 ∨ j = C - 2 := by omega
    rcases hj6 with rfl | rfl
    · exact absurd (Or.inl rfl) hTR
    · have ht1' := ht1
      rw [ht1] at hRS
      rw [ht1, RLen_1] at hrO he1 h10
      simp only [RStart, LStart, dROf, fin3_val_1, hR7] at he1 h10 hRS
      have hmod : (R - 1 + (C - 2) - LStart R tL) % 3 ≠ 0 := by
        rcases fin3_cases tL with rfl | rfl | rfl <;>
          simp only [LStart, fin3_val_0, fin3_val_1, fin3_val_2, hR7] at hRS ⊢ <;> omega
      have hdiv : (R - 1 + (C - 2) - LStart R tL) / 3 = rOff R C tL + 3 := by
        rcases fin3_cases tL with rfl | rfl | rfl <;>
          simp only [LStart, fin3_val_0, fin3_val_1, fin3_val_2, hR7] at hRS ⊢ <;> omega
      rw [if_neg hmod, hdiv, show i = 6 by omega, trRegionVal_7C_C2 C (tROf R C tL) d.1.1 d.2.2.2.2.1 ht1']
  rw [if_neg hiR]
  have h1j : 1 ≤ C - 1 - j := by
    have : j ≠ C - 1 := fun e => hTR (Or.inl e); omega
  have h4ij : 4 ≤ i + (C - 1 - j) := by
    have : ¬ (j + 5 > C + i) := fun e => hTR (Or.inr (Or.inl ⟨by omega, e⟩)); omega
  rw [trRegionVal_eq_band_aux C (tROf R C tL) d.1.1 d.2.2.2.2.1 h1j (by omega) h4ij]
  have hRS_le : RStart C (tROf R C tL) ≤ i + j := by
    rcases fin3_cases (tROf R C tL) with ht | ht | ht
    · have h1 : i ≤ 4 ∧ C - 5 ≤ j := by rw [ht, if_pos rfl] at hbox; exact hbox
      have hs : RStart C (tROf R C tL) = C - 5 := by rw [ht]; rfl
      rw [hs]; omega
    · have h1 : i ≤ 6 ∧ C - 6 ≤ j := by rw [ht, if_neg (by decide), if_pos rfl] at hbox; exact hbox
      have hs : RStart C (tROf R C tL) = C - 6 := by rw [ht]; rfl
      rw [hs]; omega
    · have h1 : i ≤ 5 ∧ C - 7 ≤ j := by rw [ht, if_neg (by decide), if_neg (by decide)] at hbox; exact hbox
      have hs : RStart C (tROf R C tL) = C - 7 := by rw [ht]; rfl
      rw [hs]; omega
  have hm : (i + j - LStart R tL) / 3 = rOff R C tL + (i + j - RStart C (tROf R C tL)) / 3 := by omega
  rw [hm]
  exact tr_band_agree hR hRC (tROf R C tL) (fun k => (bAt d.1.1 k).val) hi hj h1j hi0 h4ij hbox hk2

/-! ### Part 4A.2: `glueRect` Correctness, Bijection `Rect_AD_equiv`, and Counting -/

private lemma dif_fin_congr {N : ℕ} (f : Fin N → ℕ) {m1 m2 : ℕ} (hm : m1 = m2) :
    (if h : m1 < N then f ⟨m1, h⟩ else 0) = (if h : m2 < N then f ⟨m2, h⟩ else 0) := by
  subst hm; rfl

lemma trRegionVal_eq_b0_any {C : ℕ} (hC : 7 ≤ C) (tR : Fin 3) {nB rO : ℕ} (b : Fin nB → Fin 4)
    (xTR : RightBeltSet tR rO b) {j : ℕ} (hj1 : RStart C tR ≤ j) (hj2 : j ≤ RStart C tR + 1) :
    trRegionVal C tR rO b xTR 0 j = (bAt b rO).val := by
  rcases fin3_cases tR with rfl | rfl | rfl <;> dsimp only [trRegionVal]
  · have ej : C - 1 - j = 4 ∨ C - 1 - j = 3 := by simp [RStart, fin3_val_0] at hj1 hj2; omega
    rcases ej with ej | ej <;> simp [ej, blVal0, bandVal0]
  · have ej : C - 1 - j = 5 ∨ C - 1 - j = 4 := by simp [RStart, fin3_val_1] at hj1 hj2; omega
    rcases ej with ej | ej <;> simp [ej, blVal2, bandVal1]
  · have ej : C - 1 - j = 6 ∨ C - 1 - j = 5 := by simp [RStart, fin3_val_2] at hj1 hj2; omega
    rcases ej with ej | ej <;> simp [ej, blVal1, bandVal1]

def topRowEntry {R C : ℕ} (tL : Fin 3) (d : ADData R C tL) (i j : ℕ) : ℕ :=
  let m := (i + j - LStart R tL) / 3
  if i = 0 ∧ (j - LStart R tL) % 3 = 2 then
    if hm : m < rOff R C tL then (d.2.2.2.2.2.1 ⟨m, hm⟩).1.val else 0
  else (bAt d.1.1 m).val

lemma glueEntry_row0 {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL)
    {i j : ℕ} (hi : i ≤ 2) (hj : j < C)
    (hk1 : LStart R tL ≤ i + j) (hRS : j ≤ RStart C (tROf R C tL) + 1)
    (hk2 : i + j ≤ R + C - 2 - dROf R (tROf R C tL))
    (hnot72 : ¬ (R = 7 ∧ tL = 2 ∧ i = 2 ∧ j = 0)) :
    glueEntry R C tL d i j = topRowEntry tL d i j := by
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hRS_eq := hba.2.2.2.2.2.2.2.1
  have hnotTL : ¬ (i + j < LStart R tL) := by omega
  have hnotBR : ¬ (R + C - 2 - dROf R (tROf R C tL) < i + j) := by omega
  have hniR : i ≠ R - 1 := by omega
  dsimp only [glueEntry, topRowEntry]
  rw [if_neg hnotTL, if_neg hnotBR]
  by_cases hBL : j = 0 ∨ (1 ≤ i ∧ i + 5 > R + j) ∨ (i = R - 1 ∧ j + (R - 1) < LStart R tL + 3 * LLen tL)
  · rw [if_pos hBL]
    have hj0 : j = 0 := by rcases hBL with rfl | ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    subst hj0
    have hl0 : LStart R tL ≤ i := by omega
    have hm0 : (i + 0 - LStart R tL) / 3 = 0 := by
      rcases fin3_cases tL with rfl | rfl | rfl <;> simp only [LStart, fin3_val_0, fin3_val_1, fin3_val_2] at hl0 ⊢ <;> omega
    have hf0 : ¬ (i = 0 ∧ (0 - LStart R tL) % 3 = 2) := by
      rcases fin3_cases tL with rfl | rfl | rfl <;> simp only [LStart, fin3_val_0, fin3_val_1, fin3_val_2] at hl0 ⊢ <;> omega
    rw [if_neg hf0, hm0]
    rcases fin3_cases tL with rfl | rfl | rfl <;> dsimp only [blRegionVal]
    · have hsub4 : R - 1 - i = 4 := by simp only [LStart, fin3_val_0] at hl0; omega
      rw [hsub4]; rfl
    · have hsub : R - 1 - i = 5 ∨ R - 1 - i = 4 := by simp only [LStart, fin3_val_1] at hl0; omega
      rcases hsub with h5 | h4
      · rw [h5]; rfl
      · rw [h4]; rfl
    · have hsub : R - 1 - i = 6 ∨ R - 1 - i = 5 := by
        simp only [LStart, fin3_val_2] at hl0
        have : ¬ (R = 7 ∧ i = 2) := fun ⟨h1, h2⟩ => hnot72 ⟨h1, rfl, h2, rfl⟩
        omega
      rcases hsub with h6 | h5
      · rw [h6]; rfl
      · rw [h5]; rfl
  rw [if_neg hBL]
  by_cases hTR : j = C - 1 ∨ (i ≤ R - 2 ∧ j + 5 > C + i) ∨ (i = 0 ∧ RStart C (tROf R C tL) ≤ j)
  · rw [if_pos hTR]
    have hi0_j : i = 0 ∧ RStart C (tROf R C tL) ≤ j := by
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at hRS hTR ⊢ <;>
        simp only [RStart, fin3_val_0, fin3_val_1, fin3_val_2] at hRS hTR ⊢ <;>
        rcases hTR with hjC | ⟨_, hji⟩ | h0 <;> omega
    have hf0 : ¬ (i = 0 ∧ (j - LStart R tL) % 3 = 2) := by omega
    have hm_eq : (i + j - LStart R tL) / 3 = rOff R C tL := by omega
    rw [if_neg hf0, hm_eq, hi0_j.1]
    exact trRegionVal_eq_b0_any (by omega) (tROf R C tL) d.1.1 d.2.2.2.2.1 hi0_j.2 hRS
  rw [if_neg hTR]
  by_cases hi0 : i = 0
  · rw [if_pos hi0]
    by_cases hm2 : (j - LStart R tL) % 3 = 2
    · rw [if_pos hm2, if_pos ⟨hi0, hm2⟩]
      exact dif_fin_congr (fun k => (d.2.2.2.2.2.1 k).1.val) (by omega)
    · rw [if_neg hm2, if_neg (fun h => hm2 h.2), hi0, Nat.zero_add]
  · rw [if_neg hi0, if_neg hniR, if_neg (fun h => hi0 h.1)]

private lemma topRowEntry_arc {R C : ℕ} (tL : Fin 3) (d : ADData R C tL) (j m : ℕ)
    (hm_eq : (0 + j - LStart R tL) / 3 = m) (hmod : (j - LStart R tL) % 3 = 2) (hm_lt : m < rOff R C tL) :
    topRowEntry tL d 0 j = (d.2.2.2.2.2.1 ⟨m, hm_lt⟩).1.val := by
  dsimp only [topRowEntry]
  rw [if_pos (And.intro rfl hmod), dif_fin_congr (fun k => (d.2.2.2.2.2.1 k).1.val) hm_eq, dif_pos hm_lt]

private lemma topRowEntry_blk {R C : ℕ} (tL : Fin 3) (d : ADData R C tL) (i j m : ℕ)
    (hnot : ¬ (i = 0 ∧ (j - LStart R tL) % 3 = 2)) (hm_eq : (i + j - LStart R tL) / 3 = m) :
    topRowEntry tL d i j = (bAt d.1.1 m).val := by
  dsimp only [topRowEntry]; rw [if_neg hnot, hm_eq]

def BL_cut (tL : Fin 3) : ℕ := if tL = 0 then 3 else if tL = 1 then 5 else 4

private lemma BL_cut_0 : BL_cut 0 = 3 := rfl
private lemma BL_cut_1 : BL_cut 1 = 5 := rfl
private lemma BL_cut_2 : BL_cut 2 = 4 := rfl

def botRowEntry {R C : ℕ} (tL : Fin 3) (d : ADData R C tL) (i j : ℕ) : ℕ :=
  let m := (i + j - LStart R tL) / 3
  if i = R - 1 ∧ (R - 1 + j - LStart R tL) % 3 = 0 then
    if hm : m - LLen tL < nBlks R C tL - LLen tL then (d.2.2.2.2.2.2 ⟨m - LLen tL, hm⟩).1.val else 0
  else (bAt d.1.1 m).val

private lemma botRowEntry_arc {R C : ℕ} (tL : Fin 3) (d : ADData R C tL) (j m : ℕ)
    (hm_eq : (R - 1 + j - LStart R tL) / 3 = m) (hmod : (R - 1 + j - LStart R tL) % 3 = 0)
    (hm_lt : m - LLen tL < nBlks R C tL - LLen tL) :
    botRowEntry tL d (R - 1) j = (d.2.2.2.2.2.2 ⟨m - LLen tL, hm_lt⟩).1.val := by
  dsimp only [botRowEntry]
  rw [if_pos (And.intro rfl hmod),
      dif_fin_congr (fun k => (d.2.2.2.2.2.2 k).1.val) (congrArg (· - LLen tL) hm_eq),
      dif_pos hm_lt]

private lemma botRowEntry_blk {R C : ℕ} (tL : Fin 3) (d : ADData R C tL) (i j m : ℕ)
    (hnot : ¬ (i = R - 1 ∧ (R - 1 + j - LStart R tL) % 3 = 0)) (hm_eq : (i + j - LStart R tL) / 3 = m) :
    botRowEntry tL d i j = (bAt d.1.1 m).val := by
  dsimp only [botRowEntry]; rw [if_neg hnot, hm_eq]

set_option maxHeartbeats 400000 in
lemma glueEntry_rowR1 {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL)
    {i j : ℕ} (hi1 : R - 3 ≤ i) (hi2 : i < R) (hj : j < C) (hsafe : R - 2 ≤ i ∨ j < C - 1)
    (hcut : BL_cut tL ≤ j) (hk2_bot : R - 1 + j ≤ R + C - 2 - dROf R (tROf R C tL)) :
    glueEntry R C tL d i j = botRowEntry tL d i j := by
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have he1 := hba.2.2.2.2.2.2.2.2.1
  have h10 := hba.2.2.2.2.2.2.2.2.2 _ (le_refl _)
  have hk1 : LStart R tL ≤ i + j := by
    rcases fin3_cases tL with rfl | rfl | rfl
    · simp only [BL_cut_0] at hcut; simp only [LStart, fin3_val_0]; omega
    · simp only [BL_cut_1] at hcut; simp only [LStart, fin3_val_1]; omega
    · simp only [BL_cut_2] at hcut; simp only [LStart, fin3_val_2]; omega
  have hnotTL : ¬ (i + j < LStart R tL) := by omega
  have hnotBR : ¬ (R + C - 2 - dROf R (tROf R C tL) < i + j) := by omega
  have hni0 : i ≠ 0 := by omega
  dsimp only [glueEntry, botRowEntry]
  rw [if_neg hnotTL, if_neg hnotBR]
  by_cases hBL : j = 0 ∨ (1 ≤ i ∧ i + 5 > R + j) ∨ (i = R - 1 ∧ j + (R - 1) < LStart R tL + 3 * LLen tL)
  · rw [if_pos hBL]
    have hBL' : i = R - 1 ∧ j + (R - 1) < LStart R tL + 3 * LLen tL := by
      rcases fin3_cases tL with rfl | rfl | rfl
      · simp only [BL_cut_0, LStart, LLen_0, fin3_val_0] at hcut hBL ⊢
        rcases hBL with hj0 | ⟨_, hji⟩ | hri
        · omega
        · exact ⟨by omega, by omega⟩
        · exact hri
      · simp only [BL_cut_1, LStart, LLen_1, fin3_val_1] at hcut hBL ⊢
        rcases hBL with hj0 | ⟨_, hji⟩ | hri
        · omega
        · omega
        · exact hri
      · simp only [BL_cut_2, LStart, LLen_2, fin3_val_2] at hcut hBL ⊢
        rcases hBL with hj0 | ⟨_, hji⟩ | hri
        · omega
        · omega
        · exact hri
    have hm0 : ¬ (i = R - 1 ∧ (R - 1 + j - LStart R tL) % 3 = 0) := by
      rcases fin3_cases tL with rfl | rfl | rfl
      · simp only [BL_cut_0, LStart, LLen_0, fin3_val_0] at hcut hBL' ⊢; omega
      · simp only [BL_cut_1, LStart, LLen_1, fin3_val_1] at hcut hBL' ⊢; omega
      · simp only [BL_cut_2, LStart, LLen_2, fin3_val_2] at hcut hBL' ⊢; omega
    rw [if_neg hm0, hBL'.1]
    have hsub0 : R - 1 - (R - 1) = 0 := by omega
    rcases fin3_cases tL with rfl | rfl | rfl
    · simp only [BL_cut_0, LStart, LLen_0, fin3_val_0] at hcut hBL'
      dsimp only [blRegionVal]; rw [hsub0]
      have hj34 : j = 3 ∨ j = 4 := by omega
      rcases hj34 with rfl | rfl
      · have h03 : blVal0 (bAt d.1.1 0) (bAt d.1.1 1) (bAt d.1.1 2) d.2.2.2.1.1 0 3 = (bAt d.1.1 2).val := rfl
        have hd3 : (R - 1 + 3 - LStart R 0) / 3 = 2 := by simp [LStart]; omega
        rw [h03, hd3]
      · have h04 : blVal0 (bAt d.1.1 0) (bAt d.1.1 1) (bAt d.1.1 2) d.2.2.2.1.1 0 4 = (bAt d.1.1 2).val := rfl
        have hd4 : (R - 1 + 4 - LStart R 0) / 3 = 2 := by simp [LStart]; omega
        rw [h04, hd4]
    · simp only [BL_cut_1, LStart, LLen_1, fin3_val_1] at hcut hBL'
      dsimp only [blRegionVal]; rw [hsub0]
      have hj56 : j = 5 ∨ j = 6 := by omega
      rcases hj56 with rfl | rfl
      · have h05 : blVal1 (bAt d.1.1 0) (bAt d.1.1 1) (bAt d.1.1 2) (bAt d.1.1 3) d.2.2.2.1.1 0 5 = (bAt d.1.1 3).val := rfl
        have hd5 : (R - 1 + 5 - LStart R 1) / 3 = 3 := by simp [LStart]; omega
        rw [h05, hd5]
      · have h06 : blVal1 (bAt d.1.1 0) (bAt d.1.1 1) (bAt d.1.1 2) (bAt d.1.1 3) d.2.2.2.1.1 0 6 = (bAt d.1.1 3).val := rfl
        have hd6 : (R - 1 + 6 - LStart R 1) / 3 = 3 := by simp [LStart]; omega
        rw [h06, hd6]
    · simp only [BL_cut_2, LStart, LLen_2, fin3_val_2] at hcut hBL'
      dsimp only [blRegionVal]; rw [hsub0]
      have hj45 : j = 4 ∨ j = 5 := by omega
      rcases hj45 with rfl | rfl
      · have h04 : blVal2 (bAt d.1.1 0) (bAt d.1.1 1) (bAt d.1.1 2) (bAt d.1.1 3) d.2.2.2.1.1 0 4 = (bAt d.1.1 3).val := rfl
        have hd4 : (R - 1 + 4 - LStart R 2) / 3 = 3 := by simp [LStart]; omega
        rw [h04, hd4]
      · have h05 : blVal2 (bAt d.1.1 0) (bAt d.1.1 1) (bAt d.1.1 2) (bAt d.1.1 3) d.2.2.2.1.1 0 5 = (bAt d.1.1 3).val := rfl
        have hd5 : (R - 1 + 5 - LStart R 2) / 3 = 3 := by simp [LStart]; omega
        rw [h05, hd5]
  rw [if_neg hBL]
  by_cases hTR : j = C - 1 ∨ (i ≤ R - 2 ∧ j + 5 > C + i) ∨ (i = 0 ∧ RStart C (tROf R C tL) ≤ j)
  · rw [if_pos hTR]
    have h7_edge : R = 7 ∧ tROf R C tL = 1 ∧ ((i = 6 ∧ j = C - 1) ∨ (i = 5 ∧ j = C - 1) ∨ (i = 6 ∧ j = C - 2)) := by
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at hk2_bot
      · have : dROf R 0 = R - 5 := rfl; rw [this] at hk2_bot
        rcases hTR with hjC' | ⟨_, hji⟩ | ⟨hi0, _⟩ <;> omega
      · have : dROf R 1 = R - 7 := rfl; rw [this] at hk2_bot
        rcases hTR with hjC' | ⟨_, hji⟩ | ⟨hi0, _⟩
        · have hR7 : R = 7 := by omega
          have hi56 : i = 6 ∨ i = 5 := by rcases hsafe with h | h <;> omega
          rcases hi56 with rfl | rfl <;> exact ⟨hR7, ht, by omega⟩
        · omega
        · omega
      · have : dROf R 2 = R - 6 := rfl; rw [this] at hk2_bot
        rcases hTR with hjC' | ⟨_, hji⟩ | ⟨hi0, _⟩ <;> omega
    rcases h7_edge with ⟨hR7, ht1, hc⟩
    have hrO := hba.2.2.2.2.2.2.1
    have hs1 : RStart C 1 = C - 6 := rfl
    have hd1 : dROf R 1 = R - 7 := rfl
    rw [ht1, RLen_1] at hrO
    rw [ht1, RLen_1, hs1] at he1 h10
    rw [hd1] at h10
    rw [ht1, hd1] at hk2_bot
    clear hba
    have hsum_lo : LStart R tL + 3 * (nBlks R C tL - 1) + 1 ≤ i + j := by
      rcases hc with ⟨hi6, hjC⟩ | ⟨hi5, hjC⟩ | ⟨hi6, hjC2⟩ <;> omega
    have hsum_hi : i + j ≤ LStart R tL + 3 * (nBlks R C tL - 1) + 2 := by
      rcases hc with ⟨hi6, hjC⟩ | ⟨hi5, hjC⟩ | ⟨hi6, hjC2⟩ <;> omega
    have hm_last : (i + j - LStart R tL) / 3 = nBlks R C tL - 1 := by omega
    have hmod_ne : ¬ (i = R - 1 ∧ (R - 1 + j - LStart R tL) % 3 = 0) := by
      intro ⟨hiR', hmod⟩
      have h1 : LStart R tL + 3 * (nBlks R C tL - 1) + 1 ≤ R - 1 + j := by omega
      have h2 : R - 1 + j ≤ LStart R tL + 3 * (nBlks R C tL - 1) + 2 := by omega
      omega
    rw [if_neg hmod_ne, hm_last]
    rcases hc with ⟨hi6, hjC⟩ | ⟨hi5, hjC⟩ | ⟨hi6, hjC2⟩
    · exact trRegionVal_eq_last (by omega) (tROf R C tL) (by rw [ht1, RLen_1]; exact hrO) d.1.1 d.2.2.2.2.1 hj
        (by rw [ht1, RLen_1]; omega) (Or.inr (Or.inl ⟨ht1, by omega, by omega⟩))
    · exact trRegionVal_eq_last (by omega) (tROf R C tL) (by rw [ht1, RLen_1]; exact hrO) d.1.1 d.2.2.2.2.1 hj
        (by rw [ht1, RLen_1]; omega) (Or.inr (Or.inl ⟨ht1, by omega, by omega⟩))
    · rw [hi6, hjC2, show (6 : ℕ) = 6 from rfl]
      rw [show (trRegionVal C (tROf R C tL) (rOff R C tL) d.1.1 d.2.2.2.2.1 6 (C - 2)) =
            (bAt d.1.1 (rOff R C tL + 3)).val by
        simpa using trRegionVal_7C_C2 C (tROf R C tL) d.1.1 d.2.2.2.2.1 ht1]
      exact congrArg (fun k => (bAt d.1.1 k).val) (by omega)
  rw [if_neg hTR, if_neg hni0]
  by_cases hiR : i = R - 1
  · rw [if_pos hiR]
    by_cases hm0 : (R - 1 + j - LStart R tL) % 3 = 0
    · rw [if_pos hm0, if_pos ⟨hiR, hm0⟩]
      exact dif_fin_congr (fun k => (d.2.2.2.2.2.2 k).1.val) (by rw [hiR])
    · rw [if_neg hm0, if_neg (fun h => hm0 h.2), hiR]
  · rw [if_neg hiR, if_neg (fun h => hiR h.1)]

private lemma topRow_ups23 {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL)
    {j : ℕ} (hj : j + 2 < C) (hk1 : LStart R tL ≤ j) (hRS : j + 2 ≤ RStart C (tROf R C tL) + 1)
    (hk2 : j + 3 ≤ R + C - 2 - dROf R (tROf R C tL)) :
    ups6 (glueEntry R C tL d 0 j) (glueEntry R C tL d 0 (j + 1)) (glueEntry R C tL d 0 (j + 2))
         (glueEntry R C tL d 1 (j + 2)) (glueEntry R C tL d 1 (j + 1)) (glueEntry R C tL d 1 j) = true := by
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hRS_eq := hba.2.2.2.2.2.2.2.1
  have hrO := hba.2.2.2.2.2.2.1
  have hRL := hba.2.2.2.2.1
  rw [glueEntry_row0 hR hRC tL d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      glueEntry_row0 hR hRC tL d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      glueEntry_row0 hR hRC tL d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      glueEntry_row0 hR hRC tL d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      glueEntry_row0 hR hRC tL d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      glueEntry_row0 hR hRC tL d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  let m := (j - LStart R tL) / 3
  let r := (j - LStart R tL) % 3
  have hm_lt : m < rOff R C tL := by
    have hlt : j + 2 ≤ LStart R tL + 3 * rOff R C tL + 1 := by omega
    dsimp [m]; omega
  have hm1_lt : m + 1 < nBlks R C tL := by omega
  have hne : bAt d.1.1 m ≠ bAt d.1.1 (m + 1) := by
    simpa [bAt, show m < nBlks R C tL by omega, hm1_lt] using d.1.2 m hm1_lt
  have hx := (d.2.2.2.2.2.1 ⟨m, hm_lt⟩).2
  change inArc (d.2.2.2.2.2.1 ⟨m, hm_lt⟩).1.val (bAt d.1.1 (m + 1)).val (bAt d.1.1 m).val = true at hx
  have hiu := inArc_ups6_row0 hne hx
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by dsimp [r]; omega
  have h1n : ∀ b : ℕ, ¬ (1 = 0 ∧ (b - LStart R tL) % 3 = 2) := fun _ h => by omega
  rcases hr_cases with hr0 | hr1 | hr2
  · rw [topRowEntry_blk tL d 0 j m (by dsimp [r] at hr0; omega) (by dsimp [m]; omega),
        topRowEntry_blk tL d 0 (j + 1) m (by dsimp [r] at hr0; omega) (by dsimp [m, r] at *; omega),
        topRowEntry_arc tL d (j + 2) m (by dsimp [m, r] at *; omega) (by dsimp [r] at *; omega) hm_lt,
        topRowEntry_blk tL d 1 (j + 2) (m + 1) (h1n _) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 1 (j + 1) m (h1n _) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 1 j m (h1n _) (by dsimp [m, r] at *; omega)]
    exact hiu.1
  · rw [topRowEntry_blk tL d 0 j m (by dsimp [r] at hr1; omega) (by dsimp [m]; omega),
        topRowEntry_arc tL d (j + 1) m (by dsimp [m, r] at *; omega) (by dsimp [r] at *; omega) hm_lt,
        topRowEntry_blk tL d 0 (j + 2) (m + 1) (by dsimp [r] at hr1; omega) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 1 (j + 2) (m + 1) (h1n _) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 1 (j + 1) (m + 1) (h1n _) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 1 j m (h1n _) (by dsimp [m, r] at *; omega)]
    exact hiu.2.1
  · rw [topRowEntry_arc tL d j m (by dsimp [m]; omega) (by dsimp [r] at *; omega) hm_lt,
        topRowEntry_blk tL d 0 (j + 1) (m + 1) (by dsimp [r] at hr2; omega) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 0 (j + 2) (m + 1) (by dsimp [r] at hr2; omega) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 1 (j + 2) (m + 1) (h1n _) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 1 (j + 1) (m + 1) (h1n _) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 1 j (m + 1) (h1n _) (by dsimp [m, r] at *; omega)]
    exact hiu.2.2

private lemma topRow_ups32 {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL)
    {j : ℕ} (hj : j + 1 < C) (hj1 : 1 ≤ j) (hk1 : LStart R tL ≤ j) (hRS : j + 1 ≤ RStart C (tROf R C tL) + 1)
    (hk2 : j + 3 ≤ R + C - 2 - dROf R (tROf R C tL)) :
    ups6 (glueEntry R C tL d 0 j) (glueEntry R C tL d 0 (j + 1)) (glueEntry R C tL d 1 (j + 1))
         (glueEntry R C tL d 2 (j + 1)) (glueEntry R C tL d 2 j) (glueEntry R C tL d 1 j) = true := by
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hRS_eq := hba.2.2.2.2.2.2.2.1
  have hrO := hba.2.2.2.2.2.2.1
  have hRL := hba.2.2.2.2.1
  rw [glueEntry_row0 hR hRC tL d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      glueEntry_row0 hR hRC tL d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      glueEntry_row0 hR hRC tL d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      glueEntry_row0 hR hRC tL d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      glueEntry_row0 hR hRC tL d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      glueEntry_row0 hR hRC tL d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  let m := (j - LStart R tL) / 3
  let r := (j - LStart R tL) % 3
  have hm1_lt : m + 1 < nBlks R C tL := by
    have : j + 1 ≤ LStart R tL + 3 * rOff R C tL + 1 := by omega
    dsimp [m]; omega
  have hne : bAt d.1.1 m ≠ bAt d.1.1 (m + 1) := by
    simpa [bAt, show m < nBlks R C tL by omega, hm1_lt] using d.1.2 m hm1_lt
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by dsimp [r]; omega
  have h1n : ∀ b : ℕ, ¬ (1 = 0 ∧ (b - LStart R tL) % 3 = 2) := fun _ h => by omega
  have h2n : ∀ b : ℕ, ¬ (2 = 0 ∧ (b - LStart R tL) % 3 = 2) := fun _ h => by omega
  rcases hr_cases with hr0 | hr1 | hr2
  · rw [topRowEntry_blk tL d 0 j m (by dsimp [r] at hr0; omega) (by dsimp [m]; omega),
        topRowEntry_blk tL d 0 (j + 1) m (by dsimp [r] at hr0; omega) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 1 (j + 1) m (h1n _) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 2 (j + 1) (m + 1) (h2n _) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 2 j m (h2n _) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 1 j m (h1n _) (by dsimp [m, r] at *; omega),
        L4_ups6]
    simpa using Fin.val_ne_of_ne hne
  · have hm_lt : m < rOff R C tL := by
      have : j + 1 ≤ LStart R tL + 3 * rOff R C tL + 1 := by omega
      dsimp [m, r] at *; omega
    have hx := (d.2.2.2.2.2.1 ⟨m, hm_lt⟩).2
    change inArc (d.2.2.2.2.2.1 ⟨m, hm_lt⟩).1.val (bAt d.1.1 (m + 1)).val (bAt d.1.1 m).val = true at hx
    have hiu := inArc_ups6_row0 hne hx
    rw [topRowEntry_blk tL d 0 j m (by dsimp [r] at hr1; omega) (by dsimp [m]; omega),
        topRowEntry_arc tL d (j + 1) m (by dsimp [m, r] at *; omega) (by dsimp [r] at *; omega) hm_lt,
        topRowEntry_blk tL d 1 (j + 1) (m + 1) (h1n _) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 2 (j + 1) (m + 1) (h2n _) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 2 j (m + 1) (h2n _) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 1 j m (h1n _) (by dsimp [m, r] at *; omega)]
    exact hiu.2.1
  · have hm_lt : m < rOff R C tL := by
      have : j + 1 ≤ LStart R tL + 3 * rOff R C tL + 1 := by omega
      dsimp [m, r] at *; omega
    have hx := (d.2.2.2.2.2.1 ⟨m, hm_lt⟩).2
    change inArc (d.2.2.2.2.2.1 ⟨m, hm_lt⟩).1.val (bAt d.1.1 (m + 1)).val (bAt d.1.1 m).val = true at hx
    have hiu := inArc_ups6_row0 hne hx
    rw [topRowEntry_arc tL d j m (by dsimp [m]; omega) (by dsimp [r] at *; omega) hm_lt,
        topRowEntry_blk tL d 0 (j + 1) (m + 1) (by dsimp [r] at hr2; omega) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 1 (j + 1) (m + 1) (h1n _) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 2 (j + 1) (m + 1) (h2n _) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 2 j (m + 1) (h2n _) (by dsimp [m, r] at *; omega),
        topRowEntry_blk tL d 1 j (m + 1) (h1n _) (by dsimp [m, r] at *; omega)]
    exact hiu.2.2

private lemma botRow_ups23 {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL)
    {j : ℕ} (hj : j + 2 < C) (hcut : BL_cut tL ≤ j)
    (hk2 : R - 1 + (j + 2) ≤ R + C - 2 - dROf R (tROf R C tL)) :
    ups6 (glueEntry R C tL d (R - 2) j) (glueEntry R C tL d (R - 2) (j + 1)) (glueEntry R C tL d (R - 2) (j + 2))
         (glueEntry R C tL d (R - 1) (j + 2)) (glueEntry R C tL d (R - 1) (j + 1)) (glueEntry R C tL d (R - 1) j) = true := by
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have he1 := hba.2.2.2.2.2.2.2.2.1
  have h10 := hba.2.2.2.2.2.2.2.2.2 _ (le_refl _)
  rw [glueEntry_rowR1 hR hRC tL d (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega),
      glueEntry_rowR1 hR hRC tL d (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega),
      glueEntry_rowR1 hR hRC tL d (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega),
      glueEntry_rowR1 hR hRC tL d (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega),
      glueEntry_rowR1 hR hRC tL d (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega),
      glueEntry_rowR1 hR hRC tL d (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega)]
  let m0 := (R - 2 + j - LStart R tL) / 3
  let r := (R - 2 + j - LStart R tL) % 3
  have hm0_nB : m0 + 1 < nBlks R C tL := by
    have : R - 2 + j + 1 ≤ LStart R tL + 3 * (nBlks R C tL - 1) + 2 := by omega
    dsimp [m0]; omega
  have hne : bAt d.1.1 m0 ≠ bAt d.1.1 (m0 + 1) := by
    simpa [bAt, show m0 < nBlks R C tL by omega, hm0_nB] using d.1.2 m0 hm0_nB
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by dsimp [r]; omega
  have hgeL : LStart R tL + 3 * LLen tL - 3 ≤ R - 2 + j := by
    rcases fin3_cases tL with rfl | rfl | rfl
    · simp only [BL_cut_0] at hcut; simp only [LStart, LLen_0, fin3_val_0]; omega
    · simp only [BL_cut_1] at hcut; simp only [LStart, LLen_1, fin3_val_1]; omega
    · simp only [BL_cut_2] at hcut; simp only [LStart, LLen_2, fin3_val_2]; omega
  have h2n : ∀ b : ℕ, ¬ (R - 2 = R - 1 ∧ (R - 1 + b - LStart R tL) % 3 = 0) := fun _ h => by omega
  rcases hr_cases with hr0 | hr1 | hr2
  · have hm1_lt : m0 + 1 - LLen tL < nBlks R C tL - LLen tL := by dsimp [m0, r] at *; omega
    have hx : inArc (d.2.2.2.2.2.2 ⟨m0 + 1 - LLen tL, hm1_lt⟩).1.val
        (bAt d.1.1 m0).val (bAt d.1.1 (m0 + 1)).val = true := by
      have heq0 : LLen tL + (m0 + 1 - LLen tL) - 1 = m0 := by dsimp [m0, r] at *; omega
      have heq1 : LLen tL + (m0 + 1 - LLen tL) = m0 + 1 := by dsimp [m0, r] at *; omega
      simpa [heq0, heq1] using (d.2.2.2.2.2.2 ⟨m0 + 1 - LLen tL, hm1_lt⟩).2
    have hiu := inArc_ups6_bot hne hx
    rw [botRowEntry_blk tL d (R - 2) j m0 (h2n _) rfl,
        botRowEntry_blk tL d (R - 2) (j + 1) m0 (h2n _) (by dsimp [m0, r] at *; omega),
        botRowEntry_blk tL d (R - 2) (j + 2) m0 (h2n _) (by dsimp [m0, r] at *; omega),
        botRowEntry_arc tL d (j + 2) (m0 + 1) (by dsimp [m0, r] at *; omega) (by dsimp [r] at *; omega) hm1_lt,
        botRowEntry_blk tL d (R - 1) (j + 1) m0 (by dsimp [r] at *; omega) (by dsimp [m0, r] at *; omega),
        botRowEntry_blk tL d (R - 1) j m0 (by dsimp [r] at *; omega) (by dsimp [m0, r] at *; omega)]
    exact hiu.1
  · have hm1_lt : m0 + 1 - LLen tL < nBlks R C tL - LLen tL := by dsimp [m0, r] at *; omega
    have hx : inArc (d.2.2.2.2.2.2 ⟨m0 + 1 - LLen tL, hm1_lt⟩).1.val
        (bAt d.1.1 m0).val (bAt d.1.1 (m0 + 1)).val = true := by
      have heq0 : LLen tL + (m0 + 1 - LLen tL) - 1 = m0 := by dsimp [m0, r] at *; omega
      have heq1 : LLen tL + (m0 + 1 - LLen tL) = m0 + 1 := by dsimp [m0, r] at *; omega
      simpa [heq0, heq1] using (d.2.2.2.2.2.2 ⟨m0 + 1 - LLen tL, hm1_lt⟩).2
    have hiu := inArc_ups6_bot hne hx
    rw [botRowEntry_blk tL d (R - 2) j m0 (h2n _) rfl,
        botRowEntry_blk tL d (R - 2) (j + 1) m0 (h2n _) (by dsimp [m0, r] at *; omega),
        botRowEntry_blk tL d (R - 2) (j + 2) (m0 + 1) (h2n _) (by dsimp [m0, r] at *; omega),
        botRowEntry_blk tL d (R - 1) (j + 2) (m0 + 1) (by dsimp [r] at *; omega) (by dsimp [m0, r] at *; omega),
        botRowEntry_arc tL d (j + 1) (m0 + 1) (by dsimp [m0, r] at *; omega) (by dsimp [r] at *; omega) hm1_lt,
        botRowEntry_blk tL d (R - 1) j m0 (by dsimp [r] at *; omega) (by dsimp [m0, r] at *; omega)]
    exact hiu.2.1
  · have hm1_lt : m0 + 1 - LLen tL < nBlks R C tL - LLen tL := by dsimp [m0, r] at *; omega
    have hx : inArc (d.2.2.2.2.2.2 ⟨m0 + 1 - LLen tL, hm1_lt⟩).1.val
        (bAt d.1.1 m0).val (bAt d.1.1 (m0 + 1)).val = true := by
      have heq0 : LLen tL + (m0 + 1 - LLen tL) - 1 = m0 := by dsimp [m0, r] at *; omega
      have heq1 : LLen tL + (m0 + 1 - LLen tL) = m0 + 1 := by dsimp [m0, r] at *; omega
      simpa [heq0, heq1] using (d.2.2.2.2.2.2 ⟨m0 + 1 - LLen tL, hm1_lt⟩).2
    have hiu := inArc_ups6_bot hne hx
    rw [botRowEntry_blk tL d (R - 2) j m0 (h2n _) rfl,
        botRowEntry_blk tL d (R - 2) (j + 1) (m0 + 1) (h2n _) (by dsimp [m0, r] at *; omega),
        botRowEntry_blk tL d (R - 2) (j + 2) (m0 + 1) (h2n _) (by dsimp [m0, r] at *; omega),
        botRowEntry_blk tL d (R - 1) (j + 2) (m0 + 1) (by dsimp [r] at *; omega) (by dsimp [m0, r] at *; omega),
        botRowEntry_blk tL d (R - 1) (j + 1) (m0 + 1) (by dsimp [r] at *; omega) (by dsimp [m0, r] at *; omega),
        botRowEntry_arc tL d j (m0 + 1) (by dsimp [m0, r] at *; omega) (by dsimp [r] at *; omega) hm1_lt]
    exact hiu.2.2

private lemma botRow_ups32 {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL)
    {j : ℕ} (hjC : j + 1 < C - 1) (hcut : BL_cut tL ≤ j)
    (hk2 : R - 1 + (j + 1) ≤ R + C - 2 - dROf R (tROf R C tL)) :
    ups6 (glueEntry R C tL d (R - 3) j) (glueEntry R C tL d (R - 3) (j + 1)) (glueEntry R C tL d (R - 2) (j + 1))
         (glueEntry R C tL d (R - 1) (j + 1)) (glueEntry R C tL d (R - 1) j) (glueEntry R C tL d (R - 2) j) = true := by
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have he1 := hba.2.2.2.2.2.2.2.2.1
  have h10 := hba.2.2.2.2.2.2.2.2.2 _ (le_refl _)
  rw [glueEntry_rowR1 hR hRC tL d (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega),
      glueEntry_rowR1 hR hRC tL d (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega),
      glueEntry_rowR1 hR hRC tL d (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega),
      glueEntry_rowR1 hR hRC tL d (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega),
      glueEntry_rowR1 hR hRC tL d (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega),
      glueEntry_rowR1 hR hRC tL d (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)]
  let m0 := (R - 3 + j - LStart R tL) / 3
  let r := (R - 3 + j - LStart R tL) % 3
  have hm0_nB : m0 + 1 < nBlks R C tL := by
    have : R - 3 + j + 2 ≤ LStart R tL + 3 * (nBlks R C tL - 1) + 2 := by omega
    dsimp [m0]; omega
  have hne : bAt d.1.1 m0 ≠ bAt d.1.1 (m0 + 1) := by
    simpa [bAt, show m0 < nBlks R C tL by omega, hm0_nB] using d.1.2 m0 hm0_nB
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by dsimp [r]; omega
  have hgeL : LStart R tL + 3 * LLen tL - 4 ≤ R - 3 + j := by
    rcases fin3_cases tL with rfl | rfl | rfl
    · simp only [BL_cut_0] at hcut; simp only [LStart, LLen_0, fin3_val_0]; omega
    · simp only [BL_cut_1] at hcut; simp only [LStart, LLen_1, fin3_val_1]; omega
    · simp only [BL_cut_2] at hcut; simp only [LStart, LLen_2, fin3_val_2]; omega
  have h3n : ∀ b : ℕ, ¬ (R - 3 = R - 1 ∧ (R - 1 + b - LStart R tL) % 3 = 0) := fun _ h => by omega
  have h2n : ∀ b : ℕ, ¬ (R - 2 = R - 1 ∧ (R - 1 + b - LStart R tL) % 3 = 0) := fun _ h => by omega
  rcases hr_cases with hr0 | hr1 | hr2
  · have hm1_lt : m0 + 1 - LLen tL < nBlks R C tL - LLen tL := by dsimp [m0, r] at *; omega
    have hx : inArc (d.2.2.2.2.2.2 ⟨m0 + 1 - LLen tL, hm1_lt⟩).1.val
        (bAt d.1.1 m0).val (bAt d.1.1 (m0 + 1)).val = true := by
      have heq0 : LLen tL + (m0 + 1 - LLen tL) - 1 = m0 := by dsimp [m0, r] at *; omega
      have heq1 : LLen tL + (m0 + 1 - LLen tL) = m0 + 1 := by dsimp [m0, r] at *; omega
      simpa [heq0, heq1] using (d.2.2.2.2.2.2 ⟨m0 + 1 - LLen tL, hm1_lt⟩).2
    have hiu := inArc_ups6_bot hne hx
    rw [botRowEntry_blk tL d (R - 3) j m0 (h3n _) rfl,
        botRowEntry_blk tL d (R - 3) (j + 1) m0 (h3n _) (by dsimp [m0, r] at *; omega),
        botRowEntry_blk tL d (R - 2) (j + 1) m0 (h2n _) (by dsimp [m0, r] at *; omega),
        botRowEntry_arc tL d (j + 1) (m0 + 1) (by dsimp [m0, r] at *; omega) (by dsimp [r] at *; omega) hm1_lt,
        botRowEntry_blk tL d (R - 1) j m0 (by dsimp [r] at *; omega) (by dsimp [m0, r] at *; omega),
        botRowEntry_blk tL d (R - 2) j m0 (h2n _) (by dsimp [m0, r] at *; omega)]
    exact hiu.1
  · have hm1_lt : m0 + 1 - LLen tL < nBlks R C tL - LLen tL := by dsimp [m0, r] at *; omega
    have hx : inArc (d.2.2.2.2.2.2 ⟨m0 + 1 - LLen tL, hm1_lt⟩).1.val
        (bAt d.1.1 m0).val (bAt d.1.1 (m0 + 1)).val = true := by
      have heq0 : LLen tL + (m0 + 1 - LLen tL) - 1 = m0 := by dsimp [m0, r] at *; omega
      have heq1 : LLen tL + (m0 + 1 - LLen tL) = m0 + 1 := by dsimp [m0, r] at *; omega
      simpa [heq0, heq1] using (d.2.2.2.2.2.2 ⟨m0 + 1 - LLen tL, hm1_lt⟩).2
    have hiu := inArc_ups6_bot hne hx
    rw [botRowEntry_blk tL d (R - 3) j m0 (h3n _) rfl,
        botRowEntry_blk tL d (R - 3) (j + 1) m0 (h3n _) (by dsimp [m0, r] at *; omega),
        botRowEntry_blk tL d (R - 2) (j + 1) (m0 + 1) (h2n _) (by dsimp [m0, r] at *; omega),
        botRowEntry_blk tL d (R - 1) (j + 1) (m0 + 1) (by dsimp [r] at *; omega) (by dsimp [m0, r] at *; omega),
        botRowEntry_arc tL d j (m0 + 1) (by dsimp [m0, r] at *; omega) (by dsimp [r] at *; omega) hm1_lt,
        botRowEntry_blk tL d (R - 2) j m0 (h2n _) (by dsimp [m0, r] at *; omega)]
    exact hiu.2.1
  · rw [botRowEntry_blk tL d (R - 3) j m0 (h3n _) rfl,
        botRowEntry_blk tL d (R - 3) (j + 1) (m0 + 1) (h3n _) (by dsimp [m0, r] at *; omega),
        botRowEntry_blk tL d (R - 2) (j + 1) (m0 + 1) (h2n _) (by dsimp [m0, r] at *; omega),
        botRowEntry_blk tL d (R - 1) (j + 1) (m0 + 1) (by dsimp [r] at *; omega) (by dsimp [m0, r] at *; omega),
        botRowEntry_blk tL d (R - 1) j (m0 + 1) (by dsimp [r] at *; omega) (by dsimp [m0, r] at *; omega),
        botRowEntry_blk tL d (R - 2) j (m0 + 1) (h2n _) (by dsimp [m0, r] at *; omega),
        L4_ups6]
    simpa using Fin.val_ne_of_ne hne

private lemma trRegionVal_good {C : ℕ} (hC : 7 ≤ C) (tR : Fin 3) {nB rO : ℕ} (hrO : rO + RLen tR = nB)
    (b : Fin nB → Fin 4) (hb : ∀ m : ℕ, (hm : m + 1 < nB) → b ⟨m, by omega⟩ ≠ b ⟨m + 1, hm⟩)
    (xTR : RightBeltSet tR rO b) :
    GoodRect (if tR = 0 then 5 else if tR = 1 then 7 else 6)
             (if tR = 0 then 5 else if tR = 1 then 6 else 7)
             (fun i j => trRegionVal C tR rO b xTR i (C - (if tR = 0 then 5 else if tR = 1 then 6 else 7) + j)) := by
  have hne : ∀ {m : ℕ}, m + 1 < nB → bAt b m ≠ bAt b (m + 1) := fun {m} hm => by
    simpa [bAt, show m < nB by omega, hm] using hb m hm
  rcases fin3_cases tR with rfl | rfl | rfl <;>
    simp only [Fin.reduceEq, ↓reduceIte]
  · rw [RLen_0] at hrO
    have h21 : bAt b (rO + 2) ≠ bAt b (rO + 1) := (hne (by omega)).symm
    have h10 : bAt b (rO + 1) ≠ bAt b rO := (hne (by omega)).symm
    have hg := goodRect_rot180 (blVal0_good h21 h10 xTR)
    have hinv : ∀ j < 5, C - 1 - (C - 5 + j) = 4 - j := fun _ _ => by omega
    refine ⟨fun {i j} hi hj => ?_, fun {i j} hi hj => ?_⟩
    · have h := hg.ups23 hi hj
      dsimp only [trRegionVal]
      rw [hinv j (by omega), hinv (j + 1) (by omega), hinv (j + 2) (by omega)]
      simpa only [show 5 - 1 - i = 4 - i by omega, show 5 - 1 - (i + 1) = 4 - (i + 1) by omega,
                  show 4 - (5 - 1 - i) = i by omega, show 4 - (5 - 1 - (i + 1)) = i + 1 by omega] using h
    · have h := hg.ups32 hi hj
      dsimp only [trRegionVal]
      rw [hinv j (by omega), hinv (j + 1) (by omega)]
      simpa only [show 5 - 1 - i = 4 - i by omega, show 5 - 1 - (i + 1) = 4 - (i + 1) by omega,
                  show 5 - 1 - (i + 2) = 4 - (i + 2) by omega,
                  show 4 - (5 - 1 - i) = i by omega, show 4 - (5 - 1 - (i + 1)) = i + 1 by omega,
                  show 4 - (5 - 1 - (i + 2)) = i + 2 by omega] using h
  · rw [RLen_1] at hrO
    have h32 : bAt b (rO + 3) ≠ bAt b (rO + 2) := (hne (by omega)).symm
    have h21 : bAt b (rO + 2) ≠ bAt b (rO + 1) := (hne (by omega)).symm
    have h10 : bAt b (rO + 1) ≠ bAt b rO := (hne (by omega)).symm
    have hg := goodRect_rot180 (blVal2_good h32 h21 h10 xTR)
    have hinv : ∀ j < 6, C - 1 - (C - 6 + j) = 5 - j := fun _ _ => by omega
    refine ⟨fun {i j} hi hj => ?_, fun {i j} hi hj => ?_⟩
    · have h := hg.ups23 hi hj
      dsimp only [trRegionVal]
      rw [hinv j (by omega), hinv (j + 1) (by omega), hinv (j + 2) (by omega)]
      simpa only [show 7 - 1 - i = 6 - i by omega, show 7 - 1 - (i + 1) = 6 - (i + 1) by omega,
                  show 6 - (7 - 1 - i) = i by omega, show 6 - (7 - 1 - (i + 1)) = i + 1 by omega] using h
    · have h := hg.ups32 hi hj
      dsimp only [trRegionVal]
      rw [hinv j (by omega), hinv (j + 1) (by omega)]
      simpa only [show 7 - 1 - i = 6 - i by omega, show 7 - 1 - (i + 1) = 6 - (i + 1) by omega,
                  show 7 - 1 - (i + 2) = 6 - (i + 2) by omega,
                  show 6 - (7 - 1 - i) = i by omega, show 6 - (7 - 1 - (i + 1)) = i + 1 by omega,
                  show 6 - (7 - 1 - (i + 2)) = i + 2 by omega] using h
  · rw [RLen_2] at hrO
    have h32 : bAt b (rO + 3) ≠ bAt b (rO + 2) := (hne (by omega)).symm
    have h21 : bAt b (rO + 2) ≠ bAt b (rO + 1) := (hne (by omega)).symm
    have h10 : bAt b (rO + 1) ≠ bAt b rO := (hne (by omega)).symm
    have hg := goodRect_rot180 (blVal1_good h32 h21 h10 xTR)
    have hinv : ∀ j < 7, C - 1 - (C - 7 + j) = 6 - j := fun _ _ => by omega
    refine ⟨fun {i j} hi hj => ?_, fun {i j} hi hj => ?_⟩
    · have h := hg.ups23 hi hj
      dsimp only [trRegionVal]
      rw [hinv j (by omega), hinv (j + 1) (by omega), hinv (j + 2) (by omega)]
      simpa only [show 6 - 1 - i = 5 - i by omega, show 6 - 1 - (i + 1) = 5 - (i + 1) by omega,
                  show 5 - (6 - 1 - i) = i by omega, show 5 - (6 - 1 - (i + 1)) = i + 1 by omega] using h
    · have h := hg.ups32 hi hj
      dsimp only [trRegionVal]
      rw [hinv j (by omega), hinv (j + 1) (by omega)]
      simpa only [show 6 - 1 - i = 5 - i by omega, show 6 - 1 - (i + 1) = 5 - (i + 1) by omega,
                  show 6 - 1 - (i + 2) = 5 - (i + 2) by omega,
                  show 5 - (6 - 1 - i) = i by omega, show 5 - (6 - 1 - (i + 1)) = i + 1 by omega,
                  show 5 - (6 - 1 - (i + 2)) = i + 2 by omega] using h

private lemma blRegionVal_good {R : ℕ} (hR : 7 ≤ R) (tL : Fin 3) {nB : ℕ} (hLL : LLen tL ≤ nB)
    (b : Fin nB → Fin 4) (hb : ∀ m : ℕ, (hm : m + 1 < nB) → b ⟨m, by omega⟩ ≠ b ⟨m + 1, hm⟩)
    (xBL : LeftBeltSet tL b) :
    GoodRect (if tL = 0 then 5 else if tL = 1 then 6 else 7)
             (if tL = 0 then 5 else if tL = 1 then 7 else 6)
             (fun i j => blRegionVal R tL b xBL (R - (if tL = 0 then 5 else if tL = 1 then 6 else 7) + i) j) := by
  have hne : ∀ {m : ℕ}, m + 1 < nB → bAt b m ≠ bAt b (m + 1) := fun {m} hm => by
    simpa [bAt, show m < nB by omega, hm] using hb m hm
  rcases fin3_cases tL with rfl | rfl | rfl <;>
    simp only [Fin.reduceEq, ↓reduceIte]
  · rw [LLen_0] at hLL
    have h01 : bAt b 0 ≠ bAt b 1 := hne (by omega)
    have h12 : bAt b 1 ≠ bAt b 2 := hne (by omega)
    have hg := blVal0_good h01 h12 xBL
    have hinv : ∀ i < 5, R - 1 - (R - 5 + i) = 4 - i := fun _ _ => by omega
    refine ⟨fun {i j} hi hj => ?_, fun {i j} hi hj => ?_⟩
    · dsimp only [blRegionVal]; rw [hinv i (by omega), hinv (i + 1) (by omega)]; exact hg.ups23 hi hj
    · dsimp only [blRegionVal]; rw [hinv i (by omega), hinv (i + 1) (by omega), hinv (i + 2) (by omega)]; exact hg.ups32 hi hj
  · rw [LLen_1] at hLL
    have h01 : bAt b 0 ≠ bAt b 1 := hne (by omega)
    have h12 : bAt b 1 ≠ bAt b 2 := hne (by omega)
    have h23 : bAt b 2 ≠ bAt b 3 := hne (by omega)
    have hg := blVal1_good h01 h12 h23 xBL
    have hinv : ∀ i < 6, R - 1 - (R - 6 + i) = 5 - i := fun _ _ => by omega
    refine ⟨fun {i j} hi hj => ?_, fun {i j} hi hj => ?_⟩
    · dsimp only [blRegionVal]; rw [hinv i (by omega), hinv (i + 1) (by omega)]; exact hg.ups23 hi hj
    · dsimp only [blRegionVal]; rw [hinv i (by omega), hinv (i + 1) (by omega), hinv (i + 2) (by omega)]; exact hg.ups32 hi hj
  · rw [LLen_2] at hLL
    have h01 : bAt b 0 ≠ bAt b 1 := hne (by omega)
    have h12 : bAt b 1 ≠ bAt b 2 := hne (by omega)
    have h23 : bAt b 2 ≠ bAt b 3 := hne (by omega)
    have hg := blVal2_good h01 h12 h23 xBL
    have hinv : ∀ i < 7, R - 1 - (R - 7 + i) = 6 - i := fun _ _ => by omega
    refine ⟨fun {i j} hi hj => ?_, fun {i j} hi hj => ?_⟩
    · dsimp only [blRegionVal]; rw [hinv i (by omega), hinv (i + 1) (by omega)]; exact hg.ups23 hi hj
    · dsimp only [blRegionVal]; rw [hinv i (by omega), hinv (i + 1) (by omega), hinv (i + 2) (by omega)]; exact hg.ups32 hi hj

private lemma trRegionVal_771_56 (tR : Fin 3) (htR : tR = 1) {nB rO : ℕ} (hrO : rO = 0)
    (b : Fin nB → Fin 4) (xTR : RightBeltSet tR rO b) :
    trRegionVal 7 tR rO b xTR 5 6 = (bAt b 3).val := by
  subst htR; subst hrO; simp [trRegionVal, blVal2, bandVal1]

private lemma glueRect_ups23_771 {R C : ℕ} (hR : R = 7) (hC : C = 7) (htL : tL = (1 : Fin 3))
    (d : ADData R C tL) :
    ups6 (glueEntry R C tL d 5 4) (glueEntry R C tL d 5 5) (glueEntry R C tL d 5 6)
         (glueEntry R C tL d 6 6) (glueEntry R C tL d 6 5) (glueEntry R C tL d 6 4) = true := by
  subst hR; subst hC; subst htL
  have hba := blk_arith (by omega : 7 ≤ 7) (by omega : 7 ≤ 7) 1
  dsimp only at hba
  have hLL := hba.2.2.2.2.2.1
  have h00 : tROf 7 7 1 = 1 := by decide
  have hr0 : rOff 7 7 1 = 0 := by
    have hRS := hba.2.2.2.2.2.2.2.1; rw [h00] at hRS; simp [LStart, RStart] at hRS; omega
  have hgl : ∀ a b, 5 ≤ a → a ≤ 6 → 4 ≤ b → b ≤ 6 →
      glueEntry 7 7 1 d a b = blRegionVal 7 1 d.1.1 d.2.2.2.1 a b := by
    intro a b ha1 ha2 hb1 hb2
    by_cases he : a = 5 ∧ b = 6
    · rcases he with ⟨rfl, rfl⟩
      have ha6 : 5 ≠ (6 : ℕ) := by decide
      have hd1 : glueEntry 7 7 1 d 5 6 = trRegionVal 7 (tROf 7 7 1) (rOff 7 7 1) d.1.1 d.2.2.2.2.1 5 6 := by
        apply glueEntry_trRegion (by omega) (by omega) 1 d (by omega) (by omega) (by rw [h00]; decide) (by omega)
        · rw [h00, if_neg (by decide), if_pos rfl]; omega
        · intro _ _ e; exact absurd e ha6
      rw [hd1, trRegionVal_771_56 (tROf 7 7 1) h00 hr0 d.1.1 d.2.2.2.2.1]
      change (bAt d.1.1 3).val = blVal1 (bAt d.1.1 0) (bAt d.1.1 1) (bAt d.1.1 2) (bAt d.1.1 3) d.2.2.2.1.1 1 6
      simp [blVal1, bandVal1]
    · apply glueEntry_blRegion (by omega) (by omega) 1 d (by omega) (by omega) (by simp [LStart]; omega) (by omega)
      · rw [if_neg (by decide), if_pos rfl]; omega
      · intro _ e; exact absurd e (by decide)
  rw [hgl 5 4 (by omega) (by omega) (by omega) (by omega),
      hgl 5 5 (by omega) (by omega) (by omega) (by omega),
      hgl 5 6 (by omega) (by omega) (by omega) (by omega),
      hgl 6 6 (by omega) (by omega) (by omega) (by omega),
      hgl 6 5 (by omega) (by omega) (by omega) (by omega),
      hgl 6 4 (by omega) (by omega) (by omega) (by omega)]
  have hg := blRegionVal_good (by omega : 7 ≤ 7) 1 hLL d.1.1 d.1.2 d.2.2.2.1
  simp only [Fin.reduceEq, ↓reduceIte] at hg
  have h := hg.ups23 (i := 4) (j := 4) (by omega) (by omega)
  simpa using h

set_option maxHeartbeats 400000 in
private lemma glueRect_ups23 {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL)
    {i j : ℕ} (hi : i + 1 < R) (hj : j + 2 < C) :
    ups6 (ent (glueRect R C tL d) i j) (ent (glueRect R C tL d) i (j + 1)) (ent (glueRect R C tL d) i (j + 2))
         (ent (glueRect R C tL d) (i + 1) (j + 2)) (ent (glueRect R C tL d) (i + 1) (j + 1)) (ent (glueRect R C tL d) (i + 1) j) = true := by
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hLL := hba.2.2.2.2.2.1
  have hrO := hba.2.2.2.2.2.2.1
  have hnB := nBlks_ge3 hR hRC tL
  have hne : ∀ {m : ℕ}, m + 1 < nBlks R C tL → bAt d.1.1 m ≠ bAt d.1.1 (m + 1) := fun {m} hm => by
    simpa [bAt, show m < nBlks R C tL by omega, hm] using d.1.2 m hm
  have ent_eq : ∀ {a b}, a < R → b < C → ent (glueRect R C tL d) a b = glueEntry R C tL d a b :=
    fun ha hb => ent_glueRect R C tL d ha hb
  rw [ent_eq (by omega) (by omega), ent_eq (by omega) (by omega), ent_eq (by omega) (by omega),
      ent_eq (by omega) (by omega), ent_eq (by omega) (by omega), ent_eq (by omega) (by omega)]
  by_cases hTL : i + j + 1 ≤ LStart R tL
  · rw [glueEntry_TL hR hRC tL d (by omega) (by omega) (by omega) (fun _ => by omega),
        glueEntry_TL hR hRC tL d (by omega) (by omega) (by omega) (fun _ => by omega),
        glueEntry_TL hR hRC tL d (by omega) (by omega) (by omega) (fun _ => by omega),
        glueEntry_TL hR hRC tL d (by omega) (by omega) (by omega) (fun _ => by omega),
        glueEntry_TL hR hRC tL d (by omega) (by omega) (by omega) (fun _ => by omega),
        glueEntry_TL hR hRC tL d (by omega) (by omega) (by omega) (fun _ => by omega)]
    exact isT_ups23 d.2.1.2 i j (by omega)
  by_cases hBR : R + C - 4 - dROf R (tROf R C tL) ≤ i + j
  · rw [glueEntry_BR hR hRC tL d (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩),
        glueEntry_BR hR hRC tL d (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩),
        glueEntry_BR hR hRC tL d (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩),
        glueEntry_BR hR hRC tL d (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩),
        glueEntry_BR hR hRC tL d (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩),
        glueEntry_BR hR hRC tL d (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩)]
    have hsub : (R - 1 - (i + 1)) + (C - 1 - (j + 2)) < dROf R (tROf R C tL) := by omega
    have htu := isT_ups23 d.2.2.1.2 (R - 2 - i) (C - 3 - j) (by omega)
    rw [← ups6_rot180]
    have e1 : R - 2 - i + 1 = R - 1 - i := by omega
    have e2 : C - 3 - j + 1 = C - 2 - j := by omega
    have e3 : C - 3 - j + 2 = C - 1 - j := by omega
    have e4 : C - 1 - (j + 1) = C - 2 - j := by omega
    have e5 : C - 1 - (j + 2) = C - 3 - j := by omega
    have e6 : R - 1 - (i + 1) = R - 2 - i := by omega
    rw [e4, e5, e6]
    simpa only [e1, e2, e3] using htu
  have hmid1 : LStart R tL ≤ i + j := by omega
  have hmid2 : i + j + 3 ≤ R + C - 2 - dROf R (tROf R C tL) := by omega
  by_cases hBot : i + 1 = R - 1 ∧ BL_cut tL ≤ j
  · have hi_eq : i = R - 2 := by omega
    subst hi_eq
    rw [show R - 2 + 1 = R - 1 by omega]
    exact botRow_ups23 hR hRC tL d hj hBot.2 (by omega)
  by_cases hR0 : i = 0 ∧ j + 2 ≤ RStart C (tROf R C tL) + 1
  · rw [hR0.1]; exact topRow_ups23 hR hRC tL d hj (by omega) hR0.2 (by omega)
  by_cases hTR : j + 2 = C - 1 ∨ C - 4 ≤ (j + 2) - i ∨ (i = 0 ∧ RStart C (tROf R C tL) + 2 ≤ j + 2)
  · by_cases h771 : R = 7 ∧ C = 7 ∧ tL = 1 ∧ i = 5 ∧ j = 4
    · rcases h771 with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact glueRect_ups23_771 rfl rfl rfl d
    have hwi : ∀ a b, i ≤ a → a ≤ i + 1 → j ≤ b → b ≤ j + 2 → C - R + a ≤ b + 1 := by
      intro a b ha1 ha2 hb1 hb2
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at hmid2 hTR
      · have : dROf R 0 = R - 5 := rfl; have : RStart C 0 = C - 5 := rfl
        rw [‹dROf R 0 = _›] at hmid2; rw [‹RStart C 0 = _›] at hTR
        rcases hTR with h1 | h2 | h3 <;> omega
      · have : dROf R 1 = R - 7 := rfl; have : RStart C 1 = C - 6 := rfl
        rw [‹dROf R 1 = _›] at hmid2; rw [‹RStart C 1 = _›] at hTR
        rcases hTR with h1 | h2 | h3
        · have hiR2 : i ≤ R - 3 := by
            by_contra hge
            have hi_eq : i = R - 2 := by omega
            have hR7 : R = 7 := by omega
            have hC7 : 7 ≤ C := by omega
            have hj_eq : j = C - 3 := by omega
            have hC8 : 8 ≤ C := by
              by_contra hC7'; have hC_eq : C = 7 := by omega
              rcases fin3_cases tL with rfl | rfl | rfl
              · have : tROf 7 7 0 = 0 := by decide
                rw [hR7, hC_eq, this] at ht; exact absurd ht (by decide)
              · exact h771 ⟨hR7, hC_eq, rfl, by omega, by omega⟩
              · have : tROf 7 7 2 = 2 := by decide
                rw [hR7, hC_eq, this] at ht; exact absurd ht (by decide)
            have hcut : BL_cut tL ≤ j := by
              rcases fin3_cases tL with rfl | rfl | rfl
              · rw [BL_cut_0]; omega
              · have hmod := congrArg Fin.val ht; rw [tROf_val_eq, hR7] at hmod
                simp only [fin3_val_1] at hmod; rw [BL_cut_1]; omega
              · rw [BL_cut_2]; omega
            exact hBot ⟨by omega, hcut⟩
          omega
        · omega
        · omega
      · have : dROf R 2 = R - 6 := rfl; have : RStart C 2 = C - 7 := rfl
        rw [‹dROf R 2 = _›] at hmid2; rw [‹RStart C 2 = _›] at hTR
        rcases hTR with h1 | h2 | h3 <;> omega
    have hbox : ∀ a b, i ≤ a → a ≤ i + 1 → j ≤ b → b ≤ j + 2 →
        if tROf R C tL = 0 then a ≤ 4 ∧ C - 5 ≤ b else if tROf R C tL = 1 then a ≤ 6 ∧ C - 6 ≤ b else a ≤ 5 ∧ C - 7 ≤ b := by
      intro a b ha1 ha2 hb1 hb2
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at hmid2 hTR hR0 ⊢ <;>
        simp only [Fin.reduceEq, ↓reduceIte]
      · have : dROf R 0 = R - 5 := rfl; have : RStart C 0 = C - 5 := rfl
        rw [‹dROf R 0 = _›] at hmid2; rw [‹RStart C 0 = _›] at hTR hR0
        rcases hTR with h1 | h2 | h3 <;> omega
      · have : dROf R 1 = R - 7 := rfl; have : RStart C 1 = C - 6 := rfl
        rw [‹dROf R 1 = _›] at hmid2; rw [‹RStart C 1 = _›] at hTR hR0
        rcases hTR with h1 | h2 | h3 <;> omega
      · have : dROf R 2 = R - 6 := rfl; have : RStart C 2 = C - 7 := rfl
        rw [‹dROf R 2 = _›] at hmid2; rw [‹RStart C 2 = _›] at hTR hR0
        rcases hTR with h1 | h2 | h3 <;> omega
    have h7R : R = 7 → tROf R C tL = 1 → ∀ a b, i ≤ a → a ≤ i + 1 → j ≤ b → b ≤ j + 2 → a = 6 → C - 2 ≤ b := by
      intro hR7 ht1 a b ha1 ha2 hb1 hb2 ha6; subst hR7
      have : dROf 7 1 = 0 := rfl; rw [ht1, this] at hmid2
      have : RStart C 1 = C - 6 := rfl; rw [ht1, this] at hTR
      exfalso
      have hC8 : 8 ≤ C := by
        by_contra hC7'; have hC_eq : C = 7 := by omega
        rcases fin3_cases tL with rfl | rfl | rfl
        · have : tROf 7 7 0 = 0 := by decide
          rw [hC_eq, this] at ht1; exact absurd ht1 (by decide)
        · exact h771 ⟨rfl, hC_eq, rfl, by omega, by omega⟩
        · have : tROf 7 7 2 = 2 := by decide
          rw [hC_eq, this] at ht1; exact absurd ht1 (by decide)
      have hcut : BL_cut tL ≤ j := by
        rcases fin3_cases tL with rfl | rfl | rfl
        · rw [BL_cut_0]; omega
        · have hmod := congrArg Fin.val ht1; rw [tROf_val_eq] at hmod
          simp only [fin3_val_1] at hmod; rw [BL_cut_1]; omega
        · rw [BL_cut_2]; omega
      exact hBot ⟨by omega, hcut⟩
    have hgl : ∀ a b, i ≤ a → a ≤ i + 1 → j ≤ b → b ≤ j + 2 →
        glueEntry R C tL d a b = trRegionVal C (tROf R C tL) (rOff R C tL) d.1.1 d.2.2.2.2.1 a b :=
      fun a b ha1 ha2 hb1 hb2 =>
      glueEntry_trRegion hR hRC tL d (by omega) (by omega) (by omega) (hwi a b ha1 ha2 hb1 hb2)
        (hbox a b ha1 ha2 hb1 hb2)
        (fun h7' ht1' ha6 => h7R h7' ht1' a b ha1 ha2 hb1 hb2 ha6)
    rw [hgl i j (by omega) (by omega) (by omega) (by omega),
        hgl i (j + 1) (by omega) (by omega) (by omega) (by omega),
        hgl i (j + 2) (by omega) (by omega) (by omega) (by omega),
        hgl (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
        hgl (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hgl (i + 1) j (by omega) (by omega) (by omega) (by omega)]
    have hg := trRegionVal_good (by omega : 7 ≤ C) (tROf R C tL) hrO d.1.1 d.1.2 d.2.2.2.2.1
    have hbi1 := hbox i j (by omega) (by omega) (by omega) (by omega)
    have hbi2 := hbox (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega)
    rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at hbi1 hbi2
    · rw [if_pos rfl] at hbi1 hbi2
      have h1 : (if tROf R C tL = 0 then 5 else if tROf R C tL = 1 then 7 else 6) = 5 := by rw [ht]; rfl
      have h2 : (if tROf R C tL = 0 then 5 else if tROf R C tL = 1 then 6 else 7) = 5 := by rw [ht]; rfl
      rw [h1, h2] at hg
      have h := hg.ups23 (i := i) (j := j - (C - 5)) (by omega) (by omega)
      simpa only [show C - 5 + (j - (C - 5)) = j by omega,
                  show C - 5 + (j - (C - 5) + 1) = j + 1 by omega,
                  show C - 5 + (j - (C - 5) + 2) = j + 2 by omega] using h
    · rw [if_neg (by decide), if_pos rfl] at hbi1 hbi2
      have h1 : (if tROf R C tL = 0 then 5 else if tROf R C tL = 1 then 7 else 6) = 7 := by rw [ht]; rfl
      have h2 : (if tROf R C tL = 0 then 5 else if tROf R C tL = 1 then 6 else 7) = 6 := by rw [ht]; rfl
      rw [h1, h2] at hg
      have h := hg.ups23 (i := i) (j := j - (C - 6)) (by omega) (by omega)
      simpa only [show C - 6 + (j - (C - 6)) = j by omega,
                  show C - 6 + (j - (C - 6) + 1) = j + 1 by omega,
                  show C - 6 + (j - (C - 6) + 2) = j + 2 by omega] using h
    · rw [if_neg (by decide), if_neg (by decide)] at hbi1 hbi2
      have h1 : (if tROf R C tL = 0 then 5 else if tROf R C tL = 1 then 7 else 6) = 6 := by rw [ht]; rfl
      have h2 : (if tROf R C tL = 0 then 5 else if tROf R C tL = 1 then 6 else 7) = 7 := by rw [ht]; rfl
      rw [h1, h2] at hg
      have h := hg.ups23 (i := i) (j := j - (C - 7)) (by omega) (by omega)
      simpa only [show C - 7 + (j - (C - 7)) = j by omega,
                  show C - 7 + (j - (C - 7) + 1) = j + 1 by omega,
                  show C - 7 + (j - (C - 7) + 2) = j + 2 by omega] using h
  by_cases hBL : j = 0 ∨ (R - 4 ≤ (i + 1) - j ∧ j + 1 ≤ i) ∨ (i + 1 = R - 1 ∧ j < BL_cut tL)
  · have hwi : ∀ a b, i ≤ a → a ≤ i + 1 → j ≤ b → b ≤ j + 2 → b ≤ a + 1 := by
      intro a b ha1 ha2 hb1 hb2
      rcases hBL with hj0 | ⟨hdiff, _⟩ | ⟨hiR, hcut⟩
      · have : 1 ≤ i := by
          rcases fin3_cases tL with rfl | rfl | rfl <;>
            simp only [LStart, fin3_val_0, fin3_val_1, fin3_val_2] at hmid1
          · omega
          · omega
          · by_cases h7 : R = 7
            · subst h7
              by_cases hi0 : i = 0
              · exfalso
                rcases fin3_cases (tROf 7 C 2) with ht | ht | ht
                · have hmod := congrArg Fin.val ht; rw [tROf_val_eq] at hmod
                  simp only [fin3_val_2, fin3_val_0] at hmod
                  have hC8 : 8 ≤ C := by omega
                  have : RStart C 0 = C - 5 := rfl
                  exact hR0 ⟨hi0, by rw [ht, this]; omega⟩
                · have hmod := congrArg Fin.val ht; rw [tROf_val_eq] at hmod
                  simp only [fin3_val_2, fin3_val_1] at hmod
                  have hC9 : 9 ≤ C := by omega
                  have : RStart C 1 = C - 6 := rfl
                  exact hR0 ⟨hi0, by rw [ht, this]; omega⟩
                · have : RStart C 2 = C - 7 := rfl
                  by_cases hC7 : C = 7
                  · subst hC7; exact hTR (Or.inr (Or.inr ⟨hi0, by rw [ht, this]; omega⟩))
                  · have hmod := congrArg Fin.val ht; rw [tROf_val_eq] at hmod
                    simp only [fin3_val_2] at hmod
                    have hC10 : 10 ≤ C := by omega
                    exact hR0 ⟨hi0, by rw [ht, this]; omega⟩
              · omega
            · omega
        omega
      · omega
      · have : 5 ≤ R - 1 := by omega
        rcases fin3_cases tL with rfl | rfl | rfl
        · rw [BL_cut_0] at hcut; omega
        · rw [BL_cut_1] at hcut; omega
        · rw [BL_cut_2] at hcut; omega
    have hbox : ∀ a b, i ≤ a → a ≤ i + 1 → j ≤ b → b ≤ j + 2 →
        if tL = 0 then R - 5 ≤ a ∧ b ≤ 4 else if tL = 1 then R - 6 ≤ a ∧ b ≤ 6 else R - 7 ≤ a ∧ b ≤ 5 := by
      intro a b ha1 ha2 hb1 hb2
      rcases fin3_cases tL with rfl | rfl | rfl <;> simp only [Fin.reduceEq, ↓reduceIte]
      · simp only [BL_cut_0, LStart, fin3_val_0] at hBL hBot hmid1
        rcases hBL with hj0 | ⟨hdiff, hji⟩ | ⟨hiR, hcut⟩
        · omega
        · by_cases h7 : R - 5 ≤ i
          · exact ⟨by omega, by omega⟩
          · exfalso
            have : i = R - 2 ∧ j = 3 := by omega
            exact hBot ⟨by omega, by omega⟩
        · omega
      · simp only [BL_cut_1, LStart, fin3_val_1] at hBL hmid1
        rcases hBL with hj0 | ⟨hdiff, _⟩ | ⟨hiR, hcut⟩ <;> omega
      · simp only [BL_cut_2, LStart, fin3_val_2] at hBL hmid1
        rcases hBL with hj0 | ⟨hdiff, _⟩ | ⟨hiR, hcut⟩ <;> omega
    have h7 : R = 7 → tL = 2 → ∀ b, j ≤ b → b ≤ j + 2 → i = 0 → b ≤ 1 := by
      intro hR7 ht2 b hb1 hb2 hi0; subst hR7; subst ht2
      rcases fin3_cases (tROf 7 C 2) with ht | ht | ht <;> exfalso
      · have hmod := congrArg Fin.val ht; rw [tROf_val_eq] at hmod; simp only [fin3_val_2] at hmod
        have hC8 : 8 ≤ C := by omega
        have : RStart C 0 = C - 5 := rfl
        exact hR0 ⟨hi0, by rw [ht, this]; omega⟩
      · have hmod := congrArg Fin.val ht; rw [tROf_val_eq] at hmod; simp only [fin3_val_2] at hmod
        have hC9 : 9 ≤ C := by omega
        have : RStart C 1 = C - 6 := rfl
        exact hR0 ⟨hi0, by rw [ht, this]; omega⟩
      · have : RStart C 2 = C - 7 := rfl
        by_cases hC7 : C = 7
        · subst hC7; exact hTR (Or.inr (Or.inr ⟨hi0, by rw [ht, this]; omega⟩))
        · have hmod := congrArg Fin.val ht; rw [tROf_val_eq] at hmod; simp only [fin3_val_2] at hmod
          have hC10 : 10 ≤ C := by omega
          exact hR0 ⟨hi0, by rw [ht, this]; omega⟩
    have hgl : ∀ a b, i ≤ a → a ≤ i + 1 → j ≤ b → b ≤ j + 2 →
        glueEntry R C tL d a b = blRegionVal R tL d.1.1 d.2.2.2.1 a b := fun a b ha1 ha2 hb1 hb2 =>
      glueEntry_blRegion hR hRC tL d (by omega) (by omega) (by omega) (hwi a b ha1 ha2 hb1 hb2)
        (hbox a b ha1 ha2 hb1 hb2)
        (fun h7' ht2' ha0 => h7 h7' ht2' b hb1 hb2 (by omega))
    rw [hgl i j (by omega) (by omega) (by omega) (by omega),
        hgl i (j + 1) (by omega) (by omega) (by omega) (by omega),
        hgl i (j + 2) (by omega) (by omega) (by omega) (by omega),
        hgl (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
        hgl (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hgl (i + 1) j (by omega) (by omega) (by omega) (by omega)]
    have hg := blRegionVal_good hR tL hLL d.1.1 d.1.2 d.2.2.2.1
    have hbi1 := hbox i j (by omega) (by omega) (by omega) (by omega)
    have hbi2 := hbox (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega)
    rcases fin3_cases tL with rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte] at hg hbi1 hbi2
    · have h := hg.ups23 (i := i - (R - 5)) (j := j) (by omega) (by omega)
      simpa only [show R - 5 + (i - (R - 5)) = i by omega,
                  show R - 5 + (i - (R - 5) + 1) = i + 1 by omega] using h
    · have h := hg.ups23 (i := i - (R - 6)) (j := j) (by omega) (by omega)
      simpa only [show R - 6 + (i - (R - 6)) = i by omega,
                  show R - 6 + (i - (R - 6) + 1) = i + 1 by omega] using h
    · have h := hg.ups23 (i := i - (R - 7)) (j := j) (by omega) (by omega)
      simpa only [show R - 7 + (i - (R - 7)) = i by omega,
                  show R - 7 + (i - (R - 7) + 1) = i + 1 by omega] using h
  · have hdm : ∀ a b, i ≤ a → a ≤ i + 1 → j ≤ b → b ≤ j + 2 → InDm R C a b := by
      intro a b ha1 ha2 hb1 hb2
      have h1 : i ≠ 0 := fun hi0 => hR0 ⟨hi0, by omega⟩
      have h2 : i + 1 ≠ R - 1 := fun hiR =>
        if hc : BL_cut tL ≤ j then hBot ⟨hiR, hc⟩ else hBL (Or.inr (Or.inr ⟨hiR, by omega⟩))
      have h3 : j ≠ 0 := fun hj0 => hBL (Or.inl hj0)
      have h4 : j + 2 ≠ C - 1 := fun hjC => hTR (Or.inl hjC)
      have h5 : (i + 1) - j < R - 4 := by
        by_contra hge
        by_cases hj1 : j + 1 ≤ i
        · exact hBL (Or.inr (Or.inl ⟨by omega, hj1⟩))
        · omega
      have h6 : (j + 2) - i < C - 4 := by
        by_contra hge; exact hTR (Or.inr (Or.inl (by omega)))
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    rw [glueEntry_inDm hR hRC tL d (hdm i j (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega),
        glueEntry_inDm hR hRC tL d (hdm i (j + 1) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega),
        glueEntry_inDm hR hRC tL d (hdm i (j + 2) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega),
        glueEntry_inDm hR hRC tL d (hdm (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega),
        glueEntry_inDm hR hRC tL d (hdm (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega),
        glueEntry_inDm hR hRC tL d (hdm (i + 1) j (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega)]
    let m := (i + j - LStart R tL) / 3
    let r := (i + j - LStart R tL) % 3
    have hm1 : m + 1 < nBlks R C tL := by
      have := hba.2.2.2.2.2.2.2.2.1; have := hba.2.2.2.2.2.2.2.2.2 _ (le_refl _); dsimp [m]; omega
    have hne' := hne hm1
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by dsimp [r]; omega
    rcases hr_cases with hr0 | hr1 | hr2
    · have e0 : (i + j - LStart R tL) / 3 = m := rfl
      have e1 : (i + (j + 1) - LStart R tL) / 3 = m := by dsimp [m, r] at *; omega
      have e2 : (i + (j + 2) - LStart R tL) / 3 = m := by dsimp [m, r] at *; omega
      have e3 : (i + 1 + (j + 2) - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      have e4 : (i + 1 + (j + 1) - LStart R tL) / 3 = m := by dsimp [m, r] at *; omega
      have e5 : (i + 1 + j - LStart R tL) / 3 = m := by dsimp [m, r] at *; omega
      rw [e0, e1, e2, e3, e4, e5, L4_ups6]; simpa using Fin.val_ne_of_ne hne'
    · have e0 : (i + j - LStart R tL) / 3 = m := rfl
      have e1 : (i + (j + 1) - LStart R tL) / 3 = m := by dsimp [m, r] at *; omega
      have e2 : (i + (j + 2) - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      have e3 : (i + 1 + (j + 2) - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      have e4 : (i + 1 + (j + 1) - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      have e5 : (i + 1 + j - LStart R tL) / 3 = m := by dsimp [m, r] at *; omega
      rw [e0, e1, e2, e3, e4, e5, L4_ups6]; simpa using Fin.val_ne_of_ne hne'
    · have e0 : (i + j - LStart R tL) / 3 = m := rfl
      have e1 : (i + (j + 1) - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      have e2 : (i + (j + 2) - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      have e3 : (i + 1 + (j + 2) - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      have e4 : (i + 1 + (j + 1) - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      have e5 : (i + 1 + j - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      rw [e0, e1, e2, e3, e4, e5, ← ups6_rot180, L4_ups6]; simpa using Fin.val_ne_of_ne hne'.symm

set_option maxHeartbeats 400000 in
private lemma glueRect_ups32 {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL)
    {i j : ℕ} (hi : i + 2 < R) (hj : j + 1 < C) :
    ups6 (ent (glueRect R C tL d) i j) (ent (glueRect R C tL d) i (j + 1)) (ent (glueRect R C tL d) (i + 1) (j + 1))
         (ent (glueRect R C tL d) (i + 2) (j + 1)) (ent (glueRect R C tL d) (i + 2) j) (ent (glueRect R C tL d) (i + 1) j) = true := by
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hLL := hba.2.2.2.2.2.1
  have hrO := hba.2.2.2.2.2.2.1
  have hnB := nBlks_ge3 hR hRC tL
  have hne : ∀ {m : ℕ}, m + 1 < nBlks R C tL → bAt d.1.1 m ≠ bAt d.1.1 (m + 1) := fun {m} hm => by
    simpa [bAt, show m < nBlks R C tL by omega, hm] using d.1.2 m hm
  have ent_eq : ∀ {a b}, a < R → b < C → ent (glueRect R C tL d) a b = glueEntry R C tL d a b :=
    fun ha hb => ent_glueRect R C tL d ha hb
  rw [ent_eq (by omega) (by omega), ent_eq (by omega) (by omega), ent_eq (by omega) (by omega),
      ent_eq (by omega) (by omega), ent_eq (by omega) (by omega), ent_eq (by omega) (by omega)]
  by_cases hTL : i + j + 1 ≤ LStart R tL
  · rw [glueEntry_TL hR hRC tL d (by omega) (by omega) (by omega) (fun _ => by omega),
        glueEntry_TL hR hRC tL d (by omega) (by omega) (by omega) (fun _ => by omega),
        glueEntry_TL hR hRC tL d (by omega) (by omega) (by omega) (fun _ => by omega),
        glueEntry_TL hR hRC tL d (by omega) (by omega) (by omega) (fun _ => by omega),
        glueEntry_TL hR hRC tL d (by omega) (by omega) (by omega) (fun _ => by omega),
        glueEntry_TL hR hRC tL d (by omega) (by omega) (by omega) (fun _ => by omega)]
    exact isT_ups32 d.2.1.2 i j (by omega)
  by_cases hBR : R + C - 4 - dROf R (tROf R C tL) ≤ i + j
  · rw [glueEntry_BR hR hRC tL d (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩),
        glueEntry_BR hR hRC tL d (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩),
        glueEntry_BR hR hRC tL d (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩),
        glueEntry_BR hR hRC tL d (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩),
        glueEntry_BR hR hRC tL d (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩),
        glueEntry_BR hR hRC tL d (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩)]
    have hsub : (R - 1 - (i + 2)) + (C - 1 - (j + 1)) < dROf R (tROf R C tL) := by omega
    have htu := isT_ups32 d.2.2.1.2 (R - 3 - i) (C - 2 - j) (by omega)
    rw [← ups6_rot180]
    have e1 : R - 3 - i + 1 = R - 2 - i := by omega
    have e2 : R - 3 - i + 2 = R - 1 - i := by omega
    have e3 : C - 2 - j + 1 = C - 1 - j := by omega
    have e4 : R - 1 - (i + 1) = R - 2 - i := by omega
    have e5 : R - 1 - (i + 2) = R - 3 - i := by omega
    have e6 : C - 1 - (j + 1) = C - 2 - j := by omega
    rw [e4, e5, e6]
    simpa only [e1, e2, e3] using htu
  have hmid1 : LStart R tL ≤ i + j := by omega
  have hmid2 : i + j + 3 ≤ R + C - 2 - dROf R (tROf R C tL) := by omega
  by_cases hTR : j + 1 = C - 1 ∨ C - 4 ≤ (j + 1) - i ∨ (i = 0 ∧ RStart C (tROf R C tL) + 2 ≤ j + 1)
  · have hwi : ∀ a b, i ≤ a → a ≤ i + 2 → j ≤ b → b ≤ j + 1 → C - R + a ≤ b + 1 := by
      intro a b ha1 ha2 hb1 hb2
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at hmid2 hTR
      · have : dROf R 0 = R - 5 := rfl; have : RStart C 0 = C - 5 := rfl
        rw [‹dROf R 0 = _›] at hmid2; rw [‹RStart C 0 = _›] at hTR
        rcases hTR with h1 | h2 | h3 <;> omega
      · have : dROf R 1 = R - 7 := rfl; have : RStart C 1 = C - 6 := rfl
        rw [‹dROf R 1 = _›] at hmid2; rw [‹RStart C 1 = _›] at hTR
        rcases hTR with h1 | h2 | h3 <;> omega
      · have : dROf R 2 = R - 6 := rfl; have : RStart C 2 = C - 7 := rfl
        rw [‹dROf R 2 = _›] at hmid2; rw [‹RStart C 2 = _›] at hTR
        rcases hTR with h1 | h2 | h3 <;> omega
    have hbox : ∀ a b, i ≤ a → a ≤ i + 2 → j ≤ b → b ≤ j + 1 →
        if tROf R C tL = 0 then a ≤ 4 ∧ C - 5 ≤ b else if tROf R C tL = 1 then a ≤ 6 ∧ C - 6 ≤ b else a ≤ 5 ∧ C - 7 ≤ b := by
      intro a b ha1 ha2 hb1 hb2
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at hmid2 hTR ⊢ <;>
        simp only [Fin.reduceEq, ↓reduceIte]
      · have : dROf R 0 = R - 5 := rfl; have : RStart C 0 = C - 5 := rfl
        rw [‹dROf R 0 = _›] at hmid2; rw [‹RStart C 0 = _›] at hTR
        rcases hTR with h1 | h2 | h3 <;> omega
      · have : dROf R 1 = R - 7 := rfl; have : RStart C 1 = C - 6 := rfl
        rw [‹dROf R 1 = _›] at hmid2; rw [‹RStart C 1 = _›] at hTR
        rcases hTR with h1 | h2 | h3 <;> omega
      · have : dROf R 2 = R - 6 := rfl; have : RStart C 2 = C - 7 := rfl
        rw [‹dROf R 2 = _›] at hmid2; rw [‹RStart C 2 = _›] at hTR
        rcases hTR with h1 | h2 | h3 <;> omega
    have h7R : R = 7 → tROf R C tL = 1 → ∀ a b, i ≤ a → a ≤ i + 2 → j ≤ b → b ≤ j + 1 → a = 6 → C - 2 ≤ b := by
      intro hR7 ht1 a b ha1 ha2 hb1 hb2 ha6; subst hR7
      have : dROf 7 1 = 0 := rfl; rw [ht1, this] at hmid2
      have : RStart C 1 = C - 6 := rfl; rw [ht1, this] at hTR
      rcases hTR with h1 | h2 | h3 <;> omega
    have hgl : ∀ a b, i ≤ a → a ≤ i + 2 → j ≤ b → b ≤ j + 1 →
        glueEntry R C tL d a b = trRegionVal C (tROf R C tL) (rOff R C tL) d.1.1 d.2.2.2.2.1 a b :=
      fun a b ha1 ha2 hb1 hb2 =>
      glueEntry_trRegion hR hRC tL d (by omega) (by omega) (by omega) (hwi a b ha1 ha2 hb1 hb2)
        (hbox a b ha1 ha2 hb1 hb2)
        (fun h7' ht1' ha6 => h7R h7' ht1' a b ha1 ha2 hb1 hb2 ha6)
    rw [hgl i j (by omega) (by omega) (by omega) (by omega),
        hgl i (j + 1) (by omega) (by omega) (by omega) (by omega),
        hgl (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hgl (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hgl (i + 2) j (by omega) (by omega) (by omega) (by omega),
        hgl (i + 1) j (by omega) (by omega) (by omega) (by omega)]
    have hg := trRegionVal_good (by omega : 7 ≤ C) (tROf R C tL) hrO d.1.1 d.1.2 d.2.2.2.2.1
    have hbi1 := hbox i j (by omega) (by omega) (by omega) (by omega)
    have hbi2 := hbox (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega)
    rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] at hbi1 hbi2
    · rw [if_pos rfl] at hbi1 hbi2
      have h1 : (if tROf R C tL = 0 then 5 else if tROf R C tL = 1 then 7 else 6) = 5 := by rw [ht]; rfl
      have h2 : (if tROf R C tL = 0 then 5 else if tROf R C tL = 1 then 6 else 7) = 5 := by rw [ht]; rfl
      rw [h1, h2] at hg
      have h := hg.ups32 (i := i) (j := j - (C - 5)) (by omega) (by omega)
      simpa only [show C - 5 + (j - (C - 5)) = j by omega,
                  show C - 5 + (j - (C - 5) + 1) = j + 1 by omega] using h
    · rw [if_neg (by decide), if_pos rfl] at hbi1 hbi2
      have h1 : (if tROf R C tL = 0 then 5 else if tROf R C tL = 1 then 7 else 6) = 7 := by rw [ht]; rfl
      have h2 : (if tROf R C tL = 0 then 5 else if tROf R C tL = 1 then 6 else 7) = 6 := by rw [ht]; rfl
      rw [h1, h2] at hg
      have h := hg.ups32 (i := i) (j := j - (C - 6)) (by omega) (by omega)
      simpa only [show C - 6 + (j - (C - 6)) = j by omega,
                  show C - 6 + (j - (C - 6) + 1) = j + 1 by omega] using h
    · rw [if_neg (by decide), if_neg (by decide)] at hbi1 hbi2
      have h1 : (if tROf R C tL = 0 then 5 else if tROf R C tL = 1 then 7 else 6) = 6 := by rw [ht]; rfl
      have h2 : (if tROf R C tL = 0 then 5 else if tROf R C tL = 1 then 6 else 7) = 7 := by rw [ht]; rfl
      rw [h1, h2] at hg
      have h := hg.ups32 (i := i) (j := j - (C - 7)) (by omega) (by omega)
      simpa only [show C - 7 + (j - (C - 7)) = j by omega,
                  show C - 7 + (j - (C - 7) + 1) = j + 1 by omega] using h
  by_cases hBot : i + 2 = R - 1 ∧ BL_cut tL ≤ j
  · have hi_eq : i = R - 3 := by omega
    subst hi_eq
    have hjC : j + 1 < C - 1 := by omega
    rw [show R - 3 + 1 = R - 2 by omega, show R - 3 + 2 = R - 1 by omega]
    exact botRow_ups32 hR hRC tL d hjC hBot.2 (by omega)
  by_cases hBL : j = 0 ∨ R - 4 ≤ (i + 2) - j ∨ (i + 2 = R - 1 ∧ j < BL_cut tL)
  · have hwi : ∀ a b, i ≤ a → a ≤ i + 2 → j ≤ b → b ≤ j + 1 → b ≤ a + 1 := by
      intro a b ha1 ha2 hb1 hb2
      rcases hBL with hj0 | hdiff | ⟨hiR, hcut⟩
      · have : R - 7 ≤ i := by
          rcases fin3_cases tL with rfl | rfl | rfl <;>
            simp only [LStart, fin3_val_0, fin3_val_1, fin3_val_2] at hmid1 <;> omega
        omega
      · omega
      · rcases fin3_cases tL with rfl | rfl | rfl
        · rw [BL_cut_0] at hcut; omega
        · rw [BL_cut_1] at hcut; omega
        · rw [BL_cut_2] at hcut; omega
    have hbox : ∀ a b, i ≤ a → a ≤ i + 2 → j ≤ b → b ≤ j + 1 →
        if tL = 0 then R - 5 ≤ a ∧ b ≤ 4 else if tL = 1 then R - 6 ≤ a ∧ b ≤ 6 else R - 7 ≤ a ∧ b ≤ 5 := by
      intro a b ha1 ha2 hb1 hb2
      rcases fin3_cases tL with rfl | rfl | rfl <;> simp only [Fin.reduceEq, ↓reduceIte]
      · simp only [BL_cut_0, LStart, fin3_val_0] at hBL hBot hmid1
        rcases hBL with hj0 | hdiff | ⟨hiR, hcut⟩
        · omega
        · by_cases h5 : R - 5 ≤ i
          · exact ⟨by omega, by omega⟩
          · exfalso
            have : i = R - 3 ∧ j = 3 := by omega
            exact hBot ⟨by omega, by omega⟩
        · omega
      · simp only [BL_cut_1, LStart, fin3_val_1] at hBL hmid1
        rcases hBL with hj0 | hdiff | ⟨hiR, hcut⟩ <;> omega
      · simp only [BL_cut_2, LStart, fin3_val_2] at hBL hmid1
        rcases hBL with hj0 | hdiff | ⟨hiR, hcut⟩ <;> omega
    have h7 : R = 7 → tL = 2 → ∀ b, j ≤ b → b ≤ j + 1 → i = 0 → b ≤ 1 := by
      intro _ _ b hb1 hb2 _; omega
    have hgl : ∀ a b, i ≤ a → a ≤ i + 2 → j ≤ b → b ≤ j + 1 →
        glueEntry R C tL d a b = blRegionVal R tL d.1.1 d.2.2.2.1 a b := fun a b ha1 ha2 hb1 hb2 =>
      glueEntry_blRegion hR hRC tL d (by omega) (by omega) (by omega) (hwi a b ha1 ha2 hb1 hb2)
        (hbox a b ha1 ha2 hb1 hb2)
        (fun h7' ht2' ha0 => h7 h7' ht2' b hb1 hb2 (by omega))
    rw [hgl i j (by omega) (by omega) (by omega) (by omega),
        hgl i (j + 1) (by omega) (by omega) (by omega) (by omega),
        hgl (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hgl (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
        hgl (i + 2) j (by omega) (by omega) (by omega) (by omega),
        hgl (i + 1) j (by omega) (by omega) (by omega) (by omega)]
    have hg := blRegionVal_good hR tL hLL d.1.1 d.1.2 d.2.2.2.1
    have hbi1 := hbox i j (by omega) (by omega) (by omega) (by omega)
    have hbi2 := hbox (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega)
    rcases fin3_cases tL with rfl | rfl | rfl <;> simp only [Fin.reduceEq, ↓reduceIte] at hg hbi1 hbi2
    · have h := hg.ups32 (i := i - (R - 5)) (j := j) (by omega) (by omega)
      simpa only [show R - 5 + (i - (R - 5)) = i by omega,
                  show R - 5 + (i - (R - 5) + 1) = i + 1 by omega,
                  show R - 5 + (i - (R - 5) + 2) = i + 2 by omega] using h
    · have h := hg.ups32 (i := i - (R - 6)) (j := j) (by omega) (by omega)
      simpa only [show R - 6 + (i - (R - 6)) = i by omega,
                  show R - 6 + (i - (R - 6) + 1) = i + 1 by omega,
                  show R - 6 + (i - (R - 6) + 2) = i + 2 by omega] using h
    · have h := hg.ups32 (i := i - (R - 7)) (j := j) (by omega) (by omega)
      simpa only [show R - 7 + (i - (R - 7)) = i by omega,
                  show R - 7 + (i - (R - 7) + 1) = i + 1 by omega,
                  show R - 7 + (i - (R - 7) + 2) = i + 2 by omega] using h
  by_cases hR0 : i = 0 ∧ j + 1 ≤ RStart C (tROf R C tL) + 1
  · rw [hR0.1]
    have hj1 : 1 ≤ j := by
      by_contra h0; exact hBL (Or.inl (by omega))
    exact topRow_ups32 hR hRC tL d hj hj1 (by omega) hR0.2 (by omega)
  · have hdm : ∀ a b, i ≤ a → a ≤ i + 2 → j ≤ b → b ≤ j + 1 → InDm R C a b := by
      intro a b ha1 ha2 hb1 hb2
      have h1 : i ≠ 0 := fun hi0 => hR0 ⟨hi0, by omega⟩
      have h2 : i + 2 ≠ R - 1 := fun hiR =>
        if hc : BL_cut tL ≤ j then hBot ⟨hiR, hc⟩ else hBL (Or.inr (Or.inr ⟨hiR, by omega⟩))
      have h3 : j ≠ 0 := fun hj0 => hBL (Or.inl hj0)
      have h4 : j + 1 ≠ C - 1 := fun hjC => hTR (Or.inl hjC)
      have h5 : (i + 2) - j < R - 4 := by
        by_contra hge; exact hBL (Or.inr (Or.inl (by omega)))
      have h6 : (j + 1) - i < C - 4 := by
        by_contra hge; exact hTR (Or.inr (Or.inl (by omega)))
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    rw [glueEntry_inDm hR hRC tL d (hdm i j (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega),
        glueEntry_inDm hR hRC tL d (hdm i (j + 1) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega),
        glueEntry_inDm hR hRC tL d (hdm (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega),
        glueEntry_inDm hR hRC tL d (hdm (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega),
        glueEntry_inDm hR hRC tL d (hdm (i + 2) j (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega),
        glueEntry_inDm hR hRC tL d (hdm (i + 1) j (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega)]
    let m := (i + j - LStart R tL) / 3
    let r := (i + j - LStart R tL) % 3
    have hm1 : m + 1 < nBlks R C tL := by
      have := hba.2.2.2.2.2.2.2.2.1; have := hba.2.2.2.2.2.2.2.2.2 _ (le_refl _); dsimp [m]; omega
    have hne' := hne hm1
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by dsimp [r]; omega
    rcases hr_cases with hr0 | hr1 | hr2
    · have e0 : (i + j - LStart R tL) / 3 = m := rfl
      have e1 : (i + (j + 1) - LStart R tL) / 3 = m := by dsimp [m, r] at *; omega
      have e2 : (i + 1 + (j + 1) - LStart R tL) / 3 = m := by dsimp [m, r] at *; omega
      have e3 : (i + 2 + (j + 1) - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      have e4 : (i + 2 + j - LStart R tL) / 3 = m := by dsimp [m, r] at *; omega
      have e5 : (i + 1 + j - LStart R tL) / 3 = m := by dsimp [m, r] at *; omega
      rw [e0, e1, e2, e3, e4, e5, L4_ups6]; simpa using Fin.val_ne_of_ne hne'
    · have e0 : (i + j - LStart R tL) / 3 = m := rfl
      have e1 : (i + (j + 1) - LStart R tL) / 3 = m := by dsimp [m, r] at *; omega
      have e2 : (i + 1 + (j + 1) - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      have e3 : (i + 2 + (j + 1) - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      have e4 : (i + 2 + j - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      have e5 : (i + 1 + j - LStart R tL) / 3 = m := by dsimp [m, r] at *; omega
      rw [e0, e1, e2, e3, e4, e5, L4_ups6]; simpa using Fin.val_ne_of_ne hne'
    · have e0 : (i + j - LStart R tL) / 3 = m := rfl
      have e1 : (i + (j + 1) - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      have e2 : (i + 1 + (j + 1) - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      have e3 : (i + 2 + (j + 1) - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      have e4 : (i + 2 + j - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      have e5 : (i + 1 + j - LStart R tL) / 3 = m + 1 := by dsimp [m, r] at *; omega
      rw [e0, e1, e2, e3, e4, e5, ← ups6_rot180, L4_ups6]; simpa using Fin.val_ne_of_ne hne'.symm

lemma glueRect_goodR {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL) :
    GoodR R C (glueRect R C tL d) :=
  ⟨fun {i j} hi hj => glueRect_ups23 hR hRC tL d hi hj,
   fun {i j} hi hj => glueRect_ups32 hR hRC tL d hi hj⟩

lemma glueRect_good_AD {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL) :
    Good_AD R C (glueRect R C tL d) := by
  have hgR := glueRect_goodR hR hRC tL d
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hnB := nBlks_ge3 hR hRC tL
  have h12 : bAt d.1.1 1 ≠ bAt d.1.1 2 := by
    simpa [bAt, show 1 < nBlks R C tL by omega, show 2 < nBlks R C tL by omega] using d.1.2 1 (by omega)
  let r0 : ℕ := if tL = 2 then R - 5 else R - 4
  let c0 : ℕ := if tL = 0 then 3 else 2
  have hdm : ∀ a b, r0 ≤ a → a ≤ r0 + 1 → c0 ≤ b → b ≤ c0 + 1 → InDm R C a b := by
    intro a b ha1 ha2 hb1 hb2
    rcases fin3_cases tL with rfl | rfl | rfl <;>
      simp only [r0, c0, Fin.reduceEq, ↓reduceIte] at ha1 ha2 hb1 hb2 ⊢ <;>
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hk_range : ∀ a b, r0 ≤ a → a ≤ r0 + 1 → c0 ≤ b → b ≤ c0 + 1 →
      LStart R tL ≤ a + b ∧ a + b ≤ R + C - 2 - dROf R (tROf R C tL) := by
    intro a b ha1 ha2 hb1 hb2
    have hsum : a + b ≤ LStart R tL + 6 := by
      rcases fin3_cases tL with rfl | rfl | rfl <;>
        simp only [r0, c0, LStart, fin3_val_0, fin3_val_1, fin3_val_2, Fin.reduceEq, ↓reduceIte] at ha1 ha2 hb1 hb2 ⊢ <;> omega
    have hlow : LStart R tL ≤ a + b := by
      rcases fin3_cases tL with rfl | rfl | rfl <;>
        simp only [r0, c0, LStart, fin3_val_0, fin3_val_1, fin3_val_2, Fin.reduceEq, ↓reduceIte] at ha1 ha2 hb1 hb2 ⊢ <;> omega
    have hup : LStart R tL + 6 ≤ R + C - 2 - dROf R (tROf R C tL) := by
      have he1 := hba.2.2.2.2.2.2.2.2.1; have h10 := hba.2.2.2.2.2.2.2.2.2 _ (le_refl _)
      omega
    exact ⟨hlow, by omega⟩
  have eval_cell : ∀ a b, r0 ≤ a → a ≤ r0 + 1 → c0 ≤ b → b ≤ c0 + 1 →
      ent (glueRect R C tL d) a b = (bAt d.1.1 ((a + b - LStart R tL) / 3)).val := by
    intro a b ha1 ha2 hb1 hb2
    have hm := hdm a b ha1 ha2 hb1 hb2
    have hr := hk_range a b ha1 ha2 hb1 hb2
    rw [ent_glueRect R C tL d (by rcases hm with ⟨_, h, _⟩; omega) (by rcases hm with ⟨_, _, _, h, _⟩; omega)]
    exact glueEntry_inDm hR hRC tL d hm hr.1 hr.2
  have hsum0 : r0 + c0 = LStart R tL + 4 := by
    rcases fin3_cases tL with rfl | rfl | rfl <;>
      simp only [r0, c0, LStart, fin3_val_0, fin3_val_1, fin3_val_2, Fin.reduceEq, ↓reduceIte] <;> omega
  have hAD0 : AD (ent (glueRect R C tL d)) r0 c0 := by
    dsimp only [AD]
    rw [eval_cell (r0 + 1) c0 (by omega) (by omega) (by omega) (by omega),
        eval_cell r0 (c0 + 1) (by omega) (by omega) (by omega) (by omega),
        show (r0 + 1 + c0 - LStart R tL) / 3 = 1 by omega,
        show (r0 + (c0 + 1) - LStart R tL) / 3 = 1 by omega]
  have hnMD0 : ¬ MD (ent (glueRect R C tL d)) r0 c0 := by
    dsimp only [MD]
    rw [eval_cell (r0 + 1) (c0 + 1) (by omega) (by omega) (by omega) (by omega),
        eval_cell r0 c0 (by omega) (by omega) (by omega) (by omega),
        show (r0 + 1 + (c0 + 1) - LStart R tL) / 3 = 2 by omega,
        show (r0 + c0 - LStart R tL) / 3 = 1 by omega]
    intro heq
    exact h12 (Fin.ext heq.symm)
  have hbounds : 2 ≤ r0 ∧ r0 + 4 ≤ R ∧ 2 ≤ c0 ∧ c0 + 4 ≤ C := by
    rcases fin3_cases tL with rfl | rfl | rfl <;>
      simp only [r0, c0, Fin.reduceEq, ↓reduceIte] <;> omega
  refine ⟨hgR, ?_⟩
  exact full_C_prop (by omega) (by omega) hgR hbounds.1 hbounds.2.1 hbounds.2.2.1 hbounds.2.2.2 hAD0 hnMD0

lemma glueRect_hasPhase {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL) :
    HasPhase (glueRect R C tL d) (pLOfType R tL) := by
  have hv := glueRect_good_AD hR hRC tL d
  obtain ⟨p, hp, _⟩ := fDiag_period3_diff (by omega) hRC (by omega) hv
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hnB := nBlks_ge3 hR hRC tL
  let k0 := LStart R tL + 2
  have hk0_ge : 2 ≤ k0 := by
    rcases fin3_cases tL with rfl | rfl | rfl <;>
      simp only [k0, LStart, fin3_val_0, fin3_val_1, fin3_val_2] <;> omega
  have hk0_le : k0 + 5 ≤ R + C := by
    rcases fin3_cases tL with rfl | rfl | rfl <;>
      simp only [k0, LStart, fin3_val_0, fin3_val_1, fin3_val_2] <;> omega
  have hm0 := mid_in_Dm (by omega : 6 ≤ R) hRC (show 2 ≤ k0 by omega) (show k0 + 4 ≤ R + C by omega)
  have hm1 := mid_in_Dm (by omega : 6 ≤ R) hRC (show 2 ≤ k0 + 1 by omega) (show (k0 + 1) + 4 ≤ R + C by omega)
  have heq0 : fDiag (glueRect R C tL d) k0 = (bAt d.1.1 0).val := by
    dsimp only [fDiag]
    have hsum : iMid R C k0 + (k0 - iMid R C k0) = k0 := by dsimp [iMid]; split_ifs <;> omega
    have hk0_def : k0 = LStart R tL + 2 := rfl
    have hhi : iMid R C k0 < R := by rcases hm0 with ⟨_, h, _⟩; omega
    have hhj : k0 - iMid R C k0 < C := by rcases hm0 with ⟨_, _, _, h, _⟩; omega
    rw [ent_glueRect R C tL d hhi hhj,
        glueEntry_inDm hR hRC tL d hm0 (by rw [hsum, hk0_def]; omega) (by
          have he1 := hba.2.2.2.2.2.2.2.2.1; have h10 := hba.2.2.2.2.2.2.2.2.2 _ (le_refl _)
          rw [hsum, hk0_def]; omega),
        show (iMid R C k0 + (k0 - iMid R C k0) - LStart R tL) / 3 = 0 by rw [hsum, hk0_def]; omega]
  have heq1 : fDiag (glueRect R C tL d) (k0 + 1) = (bAt d.1.1 1).val := by
    dsimp only [fDiag]
    have hsum : iMid R C (k0 + 1) + (k0 + 1 - iMid R C (k0 + 1)) = k0 + 1 := by dsimp [iMid]; split_ifs <;> omega
    have hk0_def : k0 = LStart R tL + 2 := rfl
    have hhi : iMid R C (k0 + 1) < R := by rcases hm1 with ⟨_, h, _⟩; omega
    have hhj : k0 + 1 - iMid R C (k0 + 1) < C := by rcases hm1 with ⟨_, _, _, h, _⟩; omega
    rw [ent_glueRect R C tL d hhi hhj,
        glueEntry_inDm hR hRC tL d hm1 (by rw [hsum, hk0_def]; omega) (by
          have he1 := hba.2.2.2.2.2.2.2.2.1; have h10 := hba.2.2.2.2.2.2.2.2.2 _ (le_refl _)
          rw [hsum, hk0_def]; omega),
        show (iMid R C (k0 + 1) + (k0 + 1 - iMid R C (k0 + 1)) - LStart R tL) / 3 = 1 by rw [hsum, hk0_def]; omega]
  have hne : fDiag (glueRect R C tL d) k0 ≠ fDiag (glueRect R C tL d) (k0 + 1) := by
    rw [heq0, heq1]
    have h01 := d.1.2 0 (by omega)
    intro heq; apply h01; apply Fin.ext
    simpa [bAt, show 0 < nBlks R C tL by omega, show 1 < nBlks R C tL by omega] using heq
  have hp_k0 := (hp k0 hk0_ge hk0_le).mp hne
  have hpl : k0 % 3 = (pLOfType R tL).val := by
    have := pLOfType_jump_iff hR tL 0 2
    simpa [k0] using this.mpr rfl
  have hp_eq : p = pLOfType R tL := Fin.ext (hp_k0.symm.trans hpl)
  rwa [← hp_eq]

private lemma bAt_mk {nB : ℕ} (f : ℕ → Fin 4) {m : ℕ} (hm : m < nB) :
    bAt (fun k : Fin nB => f k.val) m = f m := by
  simp [bAt, hm]

private lemma dROf_eq_LStart (R : ℕ) (tR : Fin 3) :
    dROf R tR = LStart R (tRToDual tR) := by
  rcases fin3_cases tR with rfl | rfl | rfl <;> rfl

private def tSetCast {d1 d2 : ℕ} (hd : d1 = d2) {b1 b2 : Fin 4} (hb : b1 = b2)
    (t : TSet d1 b1) : TSet d2 b2 := by
  subst hd; subst hb; exact t

private lemma ent_row0_start {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    (tL : Fin 3) (hp : HasPhase v (pLOfType R tL)) :
    ent v 0 (LStart R tL) = (bNatOf v tL 0).val ∧ ent v 0 (LStart R tL + 1) = (bNatOf v tL 0).val := by
  by_cases hr : 0 < rOff R C tL
  · have h0 := row0_forced hR hRC hv hp 0 hr
    simpa using ⟨h0.1, h0.2.1⟩
  · have hr0 : rOff R C tL = 0 := by omega
    have hRS := (blk_arith hR hRC tL).2.2.2.2.2.2.2.1
    rw [hr0, Nat.mul_zero, Nat.add_zero] at hRS
    have hre := RightEnd_row0 hR hRC hv hp
    rw [← hRS, hr0] at hre
    exact hre

private def tLTri {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (v : Rect R C) (tL : Fin 3) :
    Tri (LStart R tL) → Fin 4 :=
  fun z => v ⟨z.1.1.val, by have := z.2; simp [LStart] at *; omega⟩
             ⟨z.1.2.val, by have := z.2; simp [LStart] at *; omega⟩

private lemma tLTri_isT {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    (tL : Fin 3) (hp : HasPhase v (pLOfType R tL)) :
    IsT (LStart R tL) (bNatOf v tL 0) (tLTri hR hRC v tL) := by
  intro i j hij
  have hL_le : LStart R tL ≤ R - 5 := by
    rcases fin3_cases tL with rfl | rfl | rfl <;> simp [LStart] <;> omega
  have hagree : ∀ a b, a + b ≤ LStart R tL + 2 → (1 ≤ a ∧ 1 ≤ b ∨ a + b ≤ LStart R tL + 1) →
      extT (LStart R tL) (bNatOf v tL 0) (tLTri hR hRC v tL) a b = ent v a b := by
    intro a b hab hpos
    by_cases hlt : a + b < LStart R tL
    · rw [extT_in _ hlt]
      have ha : a < R := by omega
      have hb : b < C := by omega
      symm; exact ent_val v ha hb
    · rw [extT_mid _ a b (by omega) hab]
      rcases hpos with ⟨ha1, hb1⟩ | hab1
      · have hin : InDm R C a b := ⟨ha1, by omega, hb1, by omega, by omega, by omega⟩
        have heq := ent_InDm_eq hR hRC hv hp hin (by omega) (by omega)
        have hdiv : (a + b - LStart R tL) / 3 = 0 := by omega
        rw [heq, hdiv]
      · by_cases ha0 : a = 0
        · subst ha0
          have hrs := ent_row0_start hR hRC hv tL hp
          have hb_cases : b = LStart R tL ∨ b = LStart R tL + 1 := by omega
          rcases hb_cases with rfl | rfl <;> simp [hrs.1, hrs.2]
        · by_cases hb0 : b = 0
          · subst hb0
            have ha_cases : a = LStart R tL ∨ a = LStart R tL + 1 := by omega
            rcases fin3_cases tL with rfl | rfl | rfl
            · have hle := LeftEnd_0 hR hRC hv hp
              simp only [LStart, fin3_val_0] at ha_cases ⊢
              rcases ha_cases with h0 | h1
              · have ha' : a = R - 5 := by omega
                subst ha'; exact hle.2.1.symm
              · have ha' : a = R - 4 := by omega
                subst ha'; exact hle.2.2.1.symm
            · have hle := LeftEnd_1 hR hRC hv hp
              simp only [LStart, fin3_val_1] at ha_cases ⊢
              rcases ha_cases with h0 | h1
              · have ha' : a = R - 6 := by omega
                subst ha'; exact hle.2.1.symm
              · have ha' : a = R - 5 := by omega
                subst ha'; exact hle.2.2.1.symm
            · have hle := LeftEnd_2 hR hRC hv hp
              simp only [LStart, fin3_val_2] at ha_cases ⊢
              rcases ha_cases with h0 | h1
              · have ha' : a = R - 7 := by omega
                subst ha'; exact hle.2.1.symm
              · have ha' : a = R - 6 := by omega
                subst ha'; exact hle.2.2.2.1.symm
          · have hin : InDm R C a b := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
            have heq := ent_InDm_eq hR hRC hv hp hin (by omega) (by omega)
            have hdiv : (a + b - LStart R tL) / 3 = 0 := by omega
            rw [heq, hdiv]
  constructor
  · apply (ups_eq_one_iff_ups6 (cyc23 (extT (LStart R tL) (bNatOf v tL 0) (tLTri hR hRC v tL)) i j)).2
    dsimp only [cyc23]
    rw [hagree i j (by omega) (Or.inr (by omega)),
        hagree i (j + 1) (by omega) (Or.inr (by omega)),
        hagree i (j + 2) (by omega) (Or.inr (by omega)),
        hagree (i + 1) (j + 2) (by omega) (Or.inl ⟨by omega, by omega⟩),
        hagree (i + 1) (j + 1) (by omega) (Or.inr (by omega)),
        hagree (i + 1) j (by omega) (Or.inr (by omega))]
    exact hv.1.ups23 (by omega) (by omega)
  · apply (ups_eq_one_iff_ups6 (cyc32 (extT (LStart R tL) (bNatOf v tL 0) (tLTri hR hRC v tL)) i j)).2
    dsimp only [cyc32]
    rw [hagree i j (by omega) (Or.inr (by omega)),
        hagree i (j + 1) (by omega) (Or.inr (by omega)),
        hagree (i + 1) (j + 1) (by omega) (Or.inr (by omega)),
        hagree (i + 2) (j + 1) (by omega) (Or.inl ⟨by omega, by omega⟩),
        hagree (i + 2) j (by omega) (Or.inr (by omega)),
        hagree (i + 1) j (by omega) (Or.inr (by omega))]
    exact hv.1.ups32 (by omega) (by omega)

private def rect_leftBelt {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    (tL : Fin 3) (hp : HasPhase v (pLOfType R tL)) :
    LeftBeltSet tL (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val) :=
  match tL with
  | ⟨0, _⟩ =>
    (⟨leftB0Free v, by
      have hnB := nBlks_ge3 hR hRC 0
      have h0 : bAt (fun m : Fin (nBlks R C 0) => bNatOf v 0 m.val) 0 = bNatOf v 0 0 := bAt_mk (bNatOf v 0) (by omega)
      have h1 : bAt (fun m : Fin (nBlks R C 0) => bNatOf v 0 m.val) 1 = bNatOf v 0 1 := bAt_mk (bNatOf v 0) (by omega)
      have h2 : bAt (fun m : Fin (nBlks R C 0) => bNatOf v 0 m.val) 2 = bNatOf v 0 2 := bAt_mk (bNatOf v 0) (by omega)
      rw [h0, h1, h2]
      exact (LeftEnd_0 hR hRC hv hp).1⟩ : LeftBeltSet 0 (fun m : Fin (nBlks R C 0) => bNatOf v 0 m.val))
  | ⟨1, _⟩ =>
    (⟨leftA1Free v, by
      have hLL := (blk_arith hR hRC 1).2.2.2.2.2.1
      rw [LLen_1] at hLL
      have h0 : bAt (fun m : Fin (nBlks R C 1) => bNatOf v 1 m.val) 0 = bNatOf v 1 0 := bAt_mk (bNatOf v 1) (by omega)
      have h1 : bAt (fun m : Fin (nBlks R C 1) => bNatOf v 1 m.val) 1 = bNatOf v 1 1 := bAt_mk (bNatOf v 1) (by omega)
      have h2 : bAt (fun m : Fin (nBlks R C 1) => bNatOf v 1 m.val) 2 = bNatOf v 1 2 := bAt_mk (bNatOf v 1) (by omega)
      have h3 : bAt (fun m : Fin (nBlks R C 1) => bNatOf v 1 m.val) 3 = bNatOf v 1 3 := bAt_mk (bNatOf v 1) (by omega)
      rw [h0, h1, h2, h3]
      exact (LeftEnd_1 hR hRC hv hp).1⟩ : LeftBeltSet 1 (fun m : Fin (nBlks R C 1) => bNatOf v 1 m.val))
  | ⟨2, _⟩ =>
    (⟨leftA2Free v, by
      have hLL := (blk_arith hR hRC 2).2.2.2.2.2.1
      rw [LLen_2] at hLL
      have h0 : bAt (fun m : Fin (nBlks R C 2) => bNatOf v 2 m.val) 0 = bNatOf v 2 0 := bAt_mk (bNatOf v 2) (by omega)
      have h1 : bAt (fun m : Fin (nBlks R C 2) => bNatOf v 2 m.val) 1 = bNatOf v 2 1 := bAt_mk (bNatOf v 2) (by omega)
      have h2 : bAt (fun m : Fin (nBlks R C 2) => bNatOf v 2 m.val) 2 = bNatOf v 2 2 := bAt_mk (bNatOf v 2) (by omega)
      have h3 : bAt (fun m : Fin (nBlks R C 2) => bNatOf v 2 m.val) 3 = bNatOf v 2 3 := bAt_mk (bNatOf v 2) (by omega)
      rw [h0, h1, h2, h3]
      exact (LeftEnd_2 hR hRC hv hp).1⟩ : LeftBeltSet 2 (fun m : Fin (nBlks R C 2) => bNatOf v 2 m.val))
  | ⟨_ + 3, h⟩ => absurd h (by omega)

set_option maxHeartbeats 400000 in
private lemma rect_blRegionVal {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    (tL : Fin 3) (hp : HasPhase v (pLOfType R tL)) {i j : ℕ} (hi : i < R)
    (hk1 : LStart R tL ≤ i + j)
    (hBL : j = 0 ∨ (1 ≤ i ∧ i + 5 > R + j) ∨ (i = R - 1 ∧ j + (R - 1) < LStart R tL + 3 * LLen tL)) :
    ent v i j = blRegionVal R tL (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val) (rect_leftBelt hR hRC hv tL hp) i j := by
  have hnB := nBlks_ge3 hR hRC tL
  have hLL := (blk_arith hR hRC tL).2.2.2.2.2.1
  rcases fin3_cases tL with rfl | rfl | rfl
  · have hle := LeftEnd_0 hR hRC hv hp
    simp only [LStart, LLen_0, fin3_val_0] at hk1 hBL
    have h0 : bAt (fun m : Fin (nBlks R C 0) => bNatOf v 0 m.val) 0 = bNatOf v 0 0 := bAt_mk (bNatOf v 0) (by omega)
    have h1 : bAt (fun m : Fin (nBlks R C 0) => bNatOf v 0 m.val) 1 = bNatOf v 0 1 := bAt_mk (bNatOf v 0) (by omega)
    have h2 : bAt (fun m : Fin (nBlks R C 0) => bNatOf v 0 m.val) 2 = bNatOf v 0 2 := bAt_mk (bNatOf v 0) (by omega)
    dsimp only [rect_leftBelt, blRegionVal]
    rw [h0, h1, h2]
    have hcases : (R - 1 - i = 0 ∧ (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4)) ∨
                  (R - 1 - i = 1 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ∨
                  (R - 1 - i = 2 ∧ (j = 0 ∨ j = 1)) ∨
                  (R - 1 - i = 3 ∧ j = 0) ∨
                  (R - 1 - i = 4 ∧ j = 0) := by
      rcases hBL with rfl | ⟨_, _⟩ | ⟨_, _⟩
      · have : R - 1 - i = 0 ∨ R - 1 - i = 1 ∨ R - 1 - i = 2 ∨ R - 1 - i = 3 ∨ R - 1 - i = 4 := by omega
        omega
      · have : R - 1 - i = 0 ∨ R - 1 - i = 1 ∨ R - 1 - i = 2 ∨ R - 1 - i = 3 := by omega
        omega
      · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        omega
    rcases hcases with ⟨hdi, hjc⟩ | ⟨hdi, hjc⟩ | ⟨hdi, hjc⟩ | ⟨hdi, rfl⟩ | ⟨hdi, rfl⟩
    · have hi' : i = R - 1 := by omega
      subst hi'
      rcases hjc with rfl | rfl | rfl | rfl | rfl
      · simp [hdi, blVal0, leftB0Free]; have := ent_lt4 v (R - 1) 0; omega
      · simp [hdi, blVal0, leftB0Free]; have := ent_lt4 v (R - 1) 1; omega
      · simp [hdi, blVal0, leftB0Free]; have := ent_lt4 v (R - 1) 2; omega
      · simp [hdi, blVal0, bandVal0, hle.2.2.2.1]
      · simp [hdi, blVal0, bandVal0, hle.2.2.2.2]
    · have hi' : i = R - 2 := by omega
      subst hi'
      rcases hjc with rfl | rfl | rfl
      · simp [hdi, blVal0, leftB0Free]; have := ent_lt4 v (R - 2) 0; omega
      · simp [hdi, blVal0, leftB0Free]; have := ent_lt4 v (R - 2) 1; omega
      · simp [hdi, blVal0, leftB0Free]; have := ent_lt4 v (R - 2) 2; omega
    · have hi' : i = R - 3 := by omega
      subst hi'
      rcases hjc with rfl | rfl
      · simp [hdi, blVal0, leftB0Free]; have := ent_lt4 v (R - 3) 0; omega
      · simp [hdi, blVal0, leftB0Free]; have := ent_lt4 v (R - 3) 1; omega
    · have hi' : i = R - 4 := by omega
      subst hi'; simp [hdi, blVal0, bandVal0, hle.2.2.1]
    · have hi' : i = R - 5 := by omega
      subst hi'; simp [hdi, blVal0, bandVal0, hle.2.1]
  · rw [LLen_1] at hLL
    have hle := LeftEnd_1 hR hRC hv hp
    simp only [LStart, LLen_1, fin3_val_1] at hk1 hBL
    have h0 : bAt (fun m : Fin (nBlks R C 1) => bNatOf v 1 m.val) 0 = bNatOf v 1 0 := bAt_mk (bNatOf v 1) (by omega)
    have h1 : bAt (fun m : Fin (nBlks R C 1) => bNatOf v 1 m.val) 1 = bNatOf v 1 1 := bAt_mk (bNatOf v 1) (by omega)
    have h2 : bAt (fun m : Fin (nBlks R C 1) => bNatOf v 1 m.val) 2 = bNatOf v 1 2 := bAt_mk (bNatOf v 1) (by omega)
    have h3 : bAt (fun m : Fin (nBlks R C 1) => bNatOf v 1 m.val) 3 = bNatOf v 1 3 := bAt_mk (bNatOf v 1) (by omega)
    dsimp only [rect_leftBelt, blRegionVal]
    rw [h0, h1, h2, h3]
    have hcases : (R - 1 - i = 0 ∧ (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6)) ∨
                  (R - 1 - i = 1 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ∨
                  (R - 1 - i = 2 ∧ (j = 0 ∨ j = 1)) ∨
                  (R - 1 - i = 3 ∧ j = 0) ∨
                  (R - 1 - i = 4 ∧ j = 0) ∨
                  (R - 1 - i = 5 ∧ j = 0) := by
      rcases hBL with rfl | ⟨_, _⟩ | ⟨_, _⟩
      · have : R - 1 - i = 0 ∨ R - 1 - i = 1 ∨ R - 1 - i = 2 ∨ R - 1 - i = 3 ∨ R - 1 - i = 4 ∨ R - 1 - i = 5 := by omega
        omega
      · have : R - 1 - i = 0 ∨ R - 1 - i = 1 ∨ R - 1 - i = 2 ∨ R - 1 - i = 3 := by omega
        omega
      · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
        omega
    rcases hcases with ⟨hdi, hjc⟩ | ⟨hdi, hjc⟩ | ⟨hdi, hjc⟩ | ⟨hdi, rfl⟩ | ⟨hdi, rfl⟩ | ⟨hdi, rfl⟩
    · have hi' : i = R - 1 := by omega
      subst hi'
      rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hdi, blVal1, leftA1Free]; have := ent_lt4 v (R - 1) 0; omega
      · simp [hdi, blVal1, leftA1Free]; have := ent_lt4 v (R - 1) 1; omega
      · simp [hdi, blVal1, leftA1Free]; have := ent_lt4 v (R - 1) 2; omega
      · simp [hdi, blVal1, leftA1Free]; have := ent_lt4 v (R - 1) 3; omega
      · simp [hdi, blVal1, leftA1Free]; have := ent_lt4 v (R - 1) 4; omega
      · simp [hdi, blVal1, bandVal1, hle.2.2.2.2.1]
      · simp [hdi, blVal1, bandVal1, hle.2.2.2.2.2]
    · have hi' : i = R - 2 := by omega
      subst hi'
      rcases hjc with rfl | rfl | rfl
      · simp [hdi, blVal1, leftA1Free]; have := ent_lt4 v (R - 2) 0; omega
      · simp [hdi, blVal1, leftA1Free]; have := ent_lt4 v (R - 2) 1; omega
      · simp [hdi, blVal1, leftA1Free]; have := ent_lt4 v (R - 2) 2; omega
    · have hi' : i = R - 3 := by omega
      subst hi'
      rcases hjc with rfl | rfl
      · simp [hdi, blVal1, leftA1Free]; have := ent_lt4 v (R - 3) 0; omega
      · simp [hdi, blVal1, bandVal1, hle.2.2.2.1]
    · have hi' : i = R - 4 := by omega
      subst hi'; simp [hdi, blVal1, leftA1Free]; have := ent_lt4 v (R - 4) 0; omega
    · have hi' : i = R - 5 := by omega
      subst hi'; simp [hdi, blVal1, bandVal1, hle.2.2.1]
    · have hi' : i = R - 6 := by omega
      subst hi'; simp [hdi, blVal1, bandVal1, hle.2.1]
  · rw [LLen_2] at hLL
    have hle := LeftEnd_2 hR hRC hv hp
    simp only [LStart, LLen_2, fin3_val_2] at hk1 hBL
    have h0 : bAt (fun m : Fin (nBlks R C 2) => bNatOf v 2 m.val) 0 = bNatOf v 2 0 := bAt_mk (bNatOf v 2) (by omega)
    have h1 : bAt (fun m : Fin (nBlks R C 2) => bNatOf v 2 m.val) 1 = bNatOf v 2 1 := bAt_mk (bNatOf v 2) (by omega)
    have h2 : bAt (fun m : Fin (nBlks R C 2) => bNatOf v 2 m.val) 2 = bNatOf v 2 2 := bAt_mk (bNatOf v 2) (by omega)
    have h3 : bAt (fun m : Fin (nBlks R C 2) => bNatOf v 2 m.val) 3 = bNatOf v 2 3 := bAt_mk (bNatOf v 2) (by omega)
    dsimp only [rect_leftBelt, blRegionVal]
    rw [h0, h1, h2, h3]
    have hcases : (R - 1 - i = 0 ∧ (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5)) ∨
                  (R - 1 - i = 1 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ∨
                  (R - 1 - i = 2 ∧ (j = 0 ∨ j = 1)) ∨
                  (R - 1 - i = 3 ∧ j = 0) ∨
                  (R - 1 - i = 4 ∧ j = 0) ∨
                  (R - 1 - i = 5 ∧ j = 0) ∨
                  (R - 1 - i = 6 ∧ j = 0) := by
      rcases hBL with rfl | ⟨_, _⟩ | ⟨_, _⟩
      · have : R - 1 - i = 0 ∨ R - 1 - i = 1 ∨ R - 1 - i = 2 ∨ R - 1 - i = 3 ∨ R - 1 - i = 4 ∨ R - 1 - i = 5 ∨ R - 1 - i = 6 := by omega
        omega
      · have : R - 1 - i = 0 ∨ R - 1 - i = 1 ∨ R - 1 - i = 2 ∨ R - 1 - i = 3 := by omega
        omega
      · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        omega
    rcases hcases with ⟨hdi, hjc⟩ | ⟨hdi, hjc⟩ | ⟨hdi, hjc⟩ | ⟨hdi, rfl⟩ | ⟨hdi, rfl⟩ | ⟨hdi, rfl⟩ | ⟨hdi, rfl⟩
    · have hi' : i = R - 1 := by omega
      subst hi'
      rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hdi, blVal2, leftA2Free]
      · simp [hdi, blVal2, leftA2Free]
      · simp [hdi, blVal2, leftA2Free]
      · simp [hdi, blVal2, leftA2Free]
      · simp [hdi, blVal2, bandVal1, hle.2.2.2.2.2.1]
      · simp [hdi, blVal2, bandVal1, hle.2.2.2.2.2.2]
    · have hi' : i = R - 2 := by omega
      subst hi'
      rcases hjc with rfl | rfl | rfl
      · simp [hdi, blVal2, leftA2Free]
      · simp [hdi, blVal2, leftA2Free]
      · simp [hdi, blVal2, bandVal1, hle.2.2.2.2.1]
    · have hi' : i = R - 3 := by omega
      subst hi'
      rcases hjc with rfl | rfl
      · simp [hdi, blVal2, leftA2Free]
      · simp [hdi, blVal2, leftA2Free]
    · have hi' : i = R - 4 := by omega
      subst hi'; simp [hdi, blVal2, leftA2Free]
    · have hi' : i = R - 5 := by omega
      subst hi'; simp [hdi, blVal2, leftA2Free]
    · have hi' : i = R - 6 := by omega
      subst hi'; simp [hdi, blVal2, bandVal1, hle.2.2.2.1]
    · have hi' : i = R - 7 := by omega
      subst hi'; simp [hdi, blVal2, bandVal1, hle.2.1]

private def rect_rightBelt_of {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    (tL : Fin 3) (hp : HasPhase v (pLOfType R tL)) (tR : Fin 3) (ht : tROf R C tL = tR) :
    RightBeltSet tR (rOff R C tL) (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val) :=
  let hv' := rect_rot180_good_AD (by omega) (by omega) hv
  let hp' := HasPhase_rot180 hR hRC hv hp
  let hba := blk_arith hR hRC tL
  let hrO := hba.2.2.2.2.2.2.1
  let hb_rot : ∀ {m'}, m' < nBlks R C tL → bNatOf (rot180 v) (tRToDual (tROf R C tL)) m' = bNatOf v tL (nBlks R C tL - 1 - m') :=
    fun hm' => bNatOf_rot180 hR hRC hv hp hm'
  match tR with
  | ⟨0, _⟩ =>
    (⟨rightB0Free v, by
      have ht0 : tROf R C tL = 0 := ht.trans rfl
      have hr0 : rOff R C tL + 3 = nBlks R C tL := by rw [ht0, RLen_0] at hrO; exact hrO
      have hd0 : tRToDual (tROf R C tL) = 0 := by rw [ht0]; rfl
      have hp0 : HasPhase (rot180 v) (pLOfType R 0) := by simpa [ht0] using hp'
      have hx := (LeftEnd_0 hR hRC hv' hp0).1
      rw [bAt_mk (bNatOf v tL) (by omega), bAt_mk (bNatOf v tL) (by omega), bAt_mk (bNatOf v tL) (by omega)]
      have e0 := hb_rot (by omega : 0 < nBlks R C tL)
      have e1 := hb_rot (by omega : 1 < nBlks R C tL)
      have e2 := hb_rot (by omega : 2 < nBlks R C tL)
      rw [hd0] at e0 e1 e2
      rw [show nBlks R C tL - 1 - 0 = rOff R C tL + 2 by omega] at e0
      rw [show nBlks R C tL - 1 - 1 = rOff R C tL + 1 by omega] at e1
      rw [show nBlks R C tL - 1 - 2 = rOff R C tL by omega] at e2
      simpa only [rightB0Free, e0, e1, e2] using hx⟩ :
      RightBeltSet 0 (rOff R C tL) (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val))
  | ⟨1, _⟩ =>
    (⟨rightA2Free v, by
      have ht1 : tROf R C tL = 1 := ht.trans rfl
      have hr1 : rOff R C tL + 4 = nBlks R C tL := by rw [ht1, RLen_1] at hrO; exact hrO
      have hd1 : tRToDual (tROf R C tL) = 2 := by rw [ht1]; rfl
      have hp2 : HasPhase (rot180 v) (pLOfType R 2) := by simpa [ht1] using hp'
      have hx := (LeftEnd_2 hR hRC hv' hp2).1
      rw [bAt_mk (bNatOf v tL) (by omega), bAt_mk (bNatOf v tL) (by omega), bAt_mk (bNatOf v tL) (by omega), bAt_mk (bNatOf v tL) (by omega)]
      have e0 := hb_rot (by omega : 0 < nBlks R C tL)
      have e1 := hb_rot (by omega : 1 < nBlks R C tL)
      have e2 := hb_rot (by omega : 2 < nBlks R C tL)
      have e3 := hb_rot (by omega : 3 < nBlks R C tL)
      rw [hd1] at e0 e1 e2 e3
      rw [show nBlks R C tL - 1 - 0 = rOff R C tL + 3 by omega] at e0
      rw [show nBlks R C tL - 1 - 1 = rOff R C tL + 2 by omega] at e1
      rw [show nBlks R C tL - 1 - 2 = rOff R C tL + 1 by omega] at e2
      rw [show nBlks R C tL - 1 - 3 = rOff R C tL by omega] at e3
      simpa only [rightA2Free, e0, e1, e2, e3] using hx⟩ :
      RightBeltSet 1 (rOff R C tL) (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val))
  | ⟨2, _⟩ =>
    (⟨rightA1Free v, by
      have ht2 : tROf R C tL = 2 := ht.trans rfl
      have hr2 : rOff R C tL + 4 = nBlks R C tL := by rw [ht2, RLen_2] at hrO; exact hrO
      have hd2 : tRToDual (tROf R C tL) = 1 := by rw [ht2]; rfl
      have hp1 : HasPhase (rot180 v) (pLOfType R 1) := by simpa [ht2] using hp'
      have hx := (LeftEnd_1 hR hRC hv' hp1).1
      rw [bAt_mk (bNatOf v tL) (by omega), bAt_mk (bNatOf v tL) (by omega), bAt_mk (bNatOf v tL) (by omega), bAt_mk (bNatOf v tL) (by omega)]
      have e0 := hb_rot (by omega : 0 < nBlks R C tL)
      have e1 := hb_rot (by omega : 1 < nBlks R C tL)
      have e2 := hb_rot (by omega : 2 < nBlks R C tL)
      have e3 := hb_rot (by omega : 3 < nBlks R C tL)
      rw [hd2] at e0 e1 e2 e3
      rw [show nBlks R C tL - 1 - 0 = rOff R C tL + 3 by omega] at e0
      rw [show nBlks R C tL - 1 - 1 = rOff R C tL + 2 by omega] at e1
      rw [show nBlks R C tL - 1 - 2 = rOff R C tL + 1 by omega] at e2
      rw [show nBlks R C tL - 1 - 3 = rOff R C tL by omega] at e3
      simpa only [rightA1Free, e0, e1, e2, e3] using hx⟩ :
      RightBeltSet 2 (rOff R C tL) (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val))
  | ⟨_ + 3, h⟩ => absurd h (by omega)

private def rect_rightBelt {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    (tL : Fin 3) (hp : HasPhase v (pLOfType R tL)) :
    RightBeltSet (tROf R C tL) (rOff R C tL) (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val) :=
  rect_rightBelt_of hR hRC hv tL hp (tROf R C tL) rfl

private lemma rect_leftBelt_val_congr {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    {t1 t2 : Fin 3} (ht : t1 = t2) (hp1 : HasPhase v (pLOfType R t1)) (hp2 : HasPhase v (pLOfType R t2))
    (i j : ℕ) :
    blRegionVal R t1 (fun m : Fin (nBlks R C t1) => bNatOf v t1 m.val) (rect_leftBelt hR hRC hv t1 hp1) i j =
    blRegionVal R t2 (fun m : Fin (nBlks R C t2) => bNatOf v t2 m.val) (rect_leftBelt hR hRC hv t2 hp2) i j := by
  subst ht; rfl

set_option maxHeartbeats 400000 in
private lemma rect_trRegionVal_of {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    (tL : Fin 3) (hp : HasPhase v (pLOfType R tL)) (tR : Fin 3) (ht : tROf R C tL = tR)
    {i j : ℕ} (hi : i < R) (hj : j < C)
    (hk2 : i + j ≤ R + C - 2 - dROf R tR)
    (hTR : j = C - 1 ∨ (i ≤ R - 2 ∧ j + 5 > C + i) ∨ (i = 0 ∧ RStart C tR ≤ j)) :
    ent v i j = trRegionVal C tR (rOff R C tL) (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val)
      (rect_rightBelt_of hR hRC hv tL hp tR ht) i j := by
  have hv' := rect_rot180_good_AD (by omega) (by omega) hv
  have hp' := HasPhase_rot180 hR hRC hv hp
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hrO := hba.2.2.2.2.2.2.1
  have hb_rot : ∀ {m'}, m' < nBlks R C tL → bNatOf (rot180 v) (tRToDual (tROf R C tL)) m' = bNatOf v tL (nBlks R C tL - 1 - m') :=
    fun hm' => bNatOf_rot180 hR hRC hv hp hm'
  have hL'_eq : LStart R (tRToDual tR) = dROf R tR := (dROf_eq_LStart R _).symm
  have hlen'_eq : LLen (tRToDual tR) = RLen tR := by
    rcases fin3_cases tR with rfl | rfl | rfl <;> rfl
  have hD_le : dROf R tR ≤ R - 5 := by
    rcases fin3_cases tR with rfl | rfl | rfl <;> simp [dROf] <;> omega
  have hk1' : LStart R (tRToDual (tROf R C tL)) ≤ (R - 1 - i) + (C - 1 - j) := by
    rw [ht, hL'_eq]; omega
  have hBL' : C - 1 - j = 0 ∨ (1 ≤ R - 1 - i ∧ (R - 1 - i) + 5 > R + (C - 1 - j)) ∨
      (R - 1 - i = R - 1 ∧ (C - 1 - j) + (R - 1) < LStart R (tRToDual (tROf R C tL)) + 3 * LLen (tRToDual (tROf R C tL))) := by
    rcases hTR with hjC | ⟨hiR, hji⟩ | ⟨rfl, hRS⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      rw [ht, hL'_eq, hlen'_eq]
      rcases fin3_cases tR with rfl | rfl | rfl <;>
        simp only [dROf, RStart, RLen_0, RLen_1, RLen_2, fin3_val_0, fin3_val_1, fin3_val_2] at hRS ⊢ <;> omega
  have hbl := rect_blRegionVal hR hRC hv' (tRToDual (tROf R C tL)) hp' (by omega : R - 1 - i < R) hk1' hBL'
  have hent_rot : ent v i j = ent (rot180 v) (R - 1 - i) (C - 1 - j) := by
    rw [ent_rot180 v (by omega) (by omega)]; congr 1 <;> omega
  rw [hent_rot, hbl]
  have hnB_tL := nBlks_ge3 hR hRC tL
  rcases fin3_cases tR with rfl | rfl | rfl
  · have hnB0 := nBlks_ge3 hR hRC 0
    have hr0 : rOff R C tL + 3 = nBlks R C tL := by rw [ht, RLen_0] at hrO; exact hrO
    have hd0 : tRToDual (tROf R C tL) = 0 := by rw [ht]; rfl
    have hp0 : HasPhase (rot180 v) (pLOfType R 0) := by simpa [ht] using hp'
    have hbl_eq := rect_leftBelt_val_congr hR hRC hv' hd0 hp' hp0 (R - 1 - i) (C - 1 - j)
    rw [hbl_eq]
    have e0 := hb_rot (by omega : 0 < nBlks R C tL)
    have e1 := hb_rot (by omega : 1 < nBlks R C tL)
    have e2 := hb_rot (by omega : 2 < nBlks R C tL)
    rw [hd0] at e0 e1 e2
    rw [show nBlks R C tL - 1 - 0 = rOff R C tL + 2 by omega] at e0
    rw [show nBlks R C tL - 1 - 1 = rOff R C tL + 1 by omega] at e1
    rw [show nBlks R C tL - 1 - 2 = rOff R C tL by omega] at e2
    have h0a : bAt (fun m : Fin (nBlks R C 0) => bNatOf (rot180 v) 0 m.val) 0 = bNatOf v tL (rOff R C tL + 2) := by
      rw [bAt_mk (bNatOf (rot180 v) 0) (by omega)]; exact e0
    have h1a : bAt (fun m : Fin (nBlks R C 0) => bNatOf (rot180 v) 0 m.val) 1 = bNatOf v tL (rOff R C tL + 1) := by
      rw [bAt_mk (bNatOf (rot180 v) 0) (by omega)]; exact e1
    have h2a : bAt (fun m : Fin (nBlks R C 0) => bNatOf (rot180 v) 0 m.val) 2 = bNatOf v tL (rOff R C tL) := by
      rw [bAt_mk (bNatOf (rot180 v) 0) (by omega)]; exact e2
    have h0b : bAt (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val) (rOff R C tL + 2) = bNatOf v tL (rOff R C tL + 2) :=
      bAt_mk (bNatOf v tL) (by omega)
    have h1b : bAt (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val) (rOff R C tL + 1) = bNatOf v tL (rOff R C tL + 1) :=
      bAt_mk (bNatOf v tL) (by omega)
    have h2b : bAt (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val) (rOff R C tL) = bNatOf v tL (rOff R C tL) :=
      bAt_mk (bNatOf v tL) (by omega)
    have hinv : R - 1 - (R - 1 - i) = i := by omega
    have hL0 : (rect_leftBelt hR hRC hv' 0 hp0).1 = leftB0Free (rot180 v) := rfl
    have hR0 : (rect_rightBelt_of hR hRC hv tL hp 0 ht).1 = rightB0Free v := rfl
    simp only [blRegionVal, trRegionVal, hL0, hR0, rightB0Free, hinv]
    rw [h0a, h1a, h2a, h0b, h1b, h2b]
  · have hLL2 := (blk_arith hR hRC 2).2.2.2.2.2.1
    rw [LLen_2] at hLL2
    have hr1 : rOff R C tL + 4 = nBlks R C tL := by rw [ht, RLen_1] at hrO; exact hrO
    have hd1 : tRToDual (tROf R C tL) = 2 := by rw [ht]; rfl
    have hp2 : HasPhase (rot180 v) (pLOfType R 2) := by simpa [ht] using hp'
    have hbl_eq := rect_leftBelt_val_congr hR hRC hv' hd1 hp' hp2 (R - 1 - i) (C - 1 - j)
    rw [hbl_eq]
    have e0 := hb_rot (by omega : 0 < nBlks R C tL)
    have e1 := hb_rot (by omega : 1 < nBlks R C tL)
    have e2 := hb_rot (by omega : 2 < nBlks R C tL)
    have e3 := hb_rot (by omega : 3 < nBlks R C tL)
    rw [hd1] at e0 e1 e2 e3
    rw [show nBlks R C tL - 1 - 0 = rOff R C tL + 3 by omega] at e0
    rw [show nBlks R C tL - 1 - 1 = rOff R C tL + 2 by omega] at e1
    rw [show nBlks R C tL - 1 - 2 = rOff R C tL + 1 by omega] at e2
    rw [show nBlks R C tL - 1 - 3 = rOff R C tL by omega] at e3
    have h0a : bAt (fun m : Fin (nBlks R C 2) => bNatOf (rot180 v) 2 m.val) 0 = bNatOf v tL (rOff R C tL + 3) := by
      rw [bAt_mk (bNatOf (rot180 v) 2) (by omega)]; exact e0
    have h1a : bAt (fun m : Fin (nBlks R C 2) => bNatOf (rot180 v) 2 m.val) 1 = bNatOf v tL (rOff R C tL + 2) := by
      rw [bAt_mk (bNatOf (rot180 v) 2) (by omega)]; exact e1
    have h2a : bAt (fun m : Fin (nBlks R C 2) => bNatOf (rot180 v) 2 m.val) 2 = bNatOf v tL (rOff R C tL + 1) := by
      rw [bAt_mk (bNatOf (rot180 v) 2) (by omega)]; exact e2
    have h3a : bAt (fun m : Fin (nBlks R C 2) => bNatOf (rot180 v) 2 m.val) 3 = bNatOf v tL (rOff R C tL) := by
      rw [bAt_mk (bNatOf (rot180 v) 2) (by omega)]; exact e3
    have h0b : bAt (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val) (rOff R C tL + 3) = bNatOf v tL (rOff R C tL + 3) :=
      bAt_mk (bNatOf v tL) (by omega)
    have h1b : bAt (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val) (rOff R C tL + 2) = bNatOf v tL (rOff R C tL + 2) :=
      bAt_mk (bNatOf v tL) (by omega)
    have h2b : bAt (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val) (rOff R C tL + 1) = bNatOf v tL (rOff R C tL + 1) :=
      bAt_mk (bNatOf v tL) (by omega)
    have h3b : bAt (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val) (rOff R C tL) = bNatOf v tL (rOff R C tL) :=
      bAt_mk (bNatOf v tL) (by omega)
    have hinv : R - 1 - (R - 1 - i) = i := by omega
    have hL2 : (rect_leftBelt hR hRC hv' 2 hp2).1 = leftA2Free (rot180 v) := rfl
    have hR1 : (rect_rightBelt_of hR hRC hv tL hp 1 ht).1 = rightA2Free v := rfl
    simp only [blRegionVal, trRegionVal, hL2, hR1, rightA2Free, hinv]
    rw [h0a, h1a, h2a, h3a, h0b, h1b, h2b, h3b]
  · have hLL1 := (blk_arith hR hRC 1).2.2.2.2.2.1
    rw [LLen_1] at hLL1
    have hr2 : rOff R C tL + 4 = nBlks R C tL := by rw [ht, RLen_2] at hrO; exact hrO
    have hd2 : tRToDual (tROf R C tL) = 1 := by rw [ht]; rfl
    have hp1 : HasPhase (rot180 v) (pLOfType R 1) := by simpa [ht] using hp'
    have hbl_eq := rect_leftBelt_val_congr hR hRC hv' hd2 hp' hp1 (R - 1 - i) (C - 1 - j)
    rw [hbl_eq]
    have e0 := hb_rot (by omega : 0 < nBlks R C tL)
    have e1 := hb_rot (by omega : 1 < nBlks R C tL)
    have e2 := hb_rot (by omega : 2 < nBlks R C tL)
    have e3 := hb_rot (by omega : 3 < nBlks R C tL)
    rw [hd2] at e0 e1 e2 e3
    rw [show nBlks R C tL - 1 - 0 = rOff R C tL + 3 by omega] at e0
    rw [show nBlks R C tL - 1 - 1 = rOff R C tL + 2 by omega] at e1
    rw [show nBlks R C tL - 1 - 2 = rOff R C tL + 1 by omega] at e2
    rw [show nBlks R C tL - 1 - 3 = rOff R C tL by omega] at e3
    have h0a : bAt (fun m : Fin (nBlks R C 1) => bNatOf (rot180 v) 1 m.val) 0 = bNatOf v tL (rOff R C tL + 3) := by
      rw [bAt_mk (bNatOf (rot180 v) 1) (by omega)]; exact e0
    have h1a : bAt (fun m : Fin (nBlks R C 1) => bNatOf (rot180 v) 1 m.val) 1 = bNatOf v tL (rOff R C tL + 2) := by
      rw [bAt_mk (bNatOf (rot180 v) 1) (by omega)]; exact e1
    have h2a : bAt (fun m : Fin (nBlks R C 1) => bNatOf (rot180 v) 1 m.val) 2 = bNatOf v tL (rOff R C tL + 1) := by
      rw [bAt_mk (bNatOf (rot180 v) 1) (by omega)]; exact e2
    have h3a : bAt (fun m : Fin (nBlks R C 1) => bNatOf (rot180 v) 1 m.val) 3 = bNatOf v tL (rOff R C tL) := by
      rw [bAt_mk (bNatOf (rot180 v) 1) (by omega)]; exact e3
    have h0b : bAt (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val) (rOff R C tL + 3) = bNatOf v tL (rOff R C tL + 3) :=
      bAt_mk (bNatOf v tL) (by omega)
    have h1b : bAt (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val) (rOff R C tL + 2) = bNatOf v tL (rOff R C tL + 2) :=
      bAt_mk (bNatOf v tL) (by omega)
    have h2b : bAt (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val) (rOff R C tL + 1) = bNatOf v tL (rOff R C tL + 1) :=
      bAt_mk (bNatOf v tL) (by omega)
    have h3b : bAt (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val) (rOff R C tL) = bNatOf v tL (rOff R C tL) :=
      bAt_mk (bNatOf v tL) (by omega)
    have hinv : R - 1 - (R - 1 - i) = i := by omega
    have hL1 : (rect_leftBelt hR hRC hv' 1 hp1).1 = leftA1Free (rot180 v) := rfl
    have hR2 : (rect_rightBelt_of hR hRC hv tL hp 2 ht).1 = rightA1Free v := rfl
    simp only [blRegionVal, trRegionVal, hL1, hR2, rightA1Free, hinv]
    rw [h0a, h1a, h2a, h3a, h0b, h1b, h2b, h3b]

private lemma rect_trRegionVal {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) {v : Rect R C} (hv : Good_AD R C v)
    (tL : Fin 3) (hp : HasPhase v (pLOfType R tL)) {i j : ℕ} (hi : i < R) (hj : j < C)
    (hk2 : i + j ≤ R + C - 2 - dROf R (tROf R C tL))
    (hTR : j = C - 1 ∨ (i ≤ R - 2 ∧ j + 5 > C + i) ∨ (i = 0 ∧ RStart C (tROf R C tL) ≤ j)) :
    ent v i j = trRegionVal C (tROf R C tL) (rOff R C tL) (fun m : Fin (nBlks R C tL) => bNatOf v tL m.val)
      (rect_rightBelt hR hRC hv tL hp) i j :=
  rect_trRegionVal_of hR hRC hv tL hp (tROf R C tL) rfl hi hj hk2 hTR

def Rect_to_ADData {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3)
    (v : { v : Rect R C // Good_AD R C v ∧ HasPhase v (pLOfType R tL) }) : ADData R C tL :=
  let hv := v.2.1
  let hp := v.2.2
  let hba := blk_arith hR hRC tL
  let hnB := nBlks_ge3 hR hRC tL
  let bc : ValidChain (nBlks R C tL) :=
    ⟨fun m => bNatOf v.1 tL m.val, fun m hm => by simpa [Fin.eta] using bNatOf_ne hR hRC hp hm⟩
  let dL : TSet (LStart R tL) (bAt bc.1 0) :=
    ⟨tLTri hR hRC v.1 tL, by
      rw [bAt_mk (bNatOf v.1 tL) (by omega)]
      exact tLTri_isT hR hRC hv tL hp⟩
  let hv' := rect_rot180_good_AD (by omega) (by omega) hv
  let hp' := HasPhase_rot180 hR hRC hv hp
  let dR : TSet (dROf R (tROf R C tL)) (bAt bc.1 (nBlks R C tL - 1)) :=
    tSetCast (dROf_eq_LStart R (tROf R C tL)).symm
      (by rw [bAt_mk (bNatOf v.1 tL) (by omega)]; exact bNatOf_rot180 hR hRC hv hp (by omega))
      ⟨tLTri hR hRC (rot180 v.1) (tRToDual (tROf R C tL)), tLTri_isT hR hRC hv' (tRToDual (tROf R C tL)) hp'⟩
  let xBL : LeftBeltSet tL bc.1 := rect_leftBelt hR hRC hv tL hp
  let xTR : RightBeltSet (tROf R C tL) (rOff R C tL) bc.1 := rect_rightBelt hR hRC hv tL hp
  let xTop : ∀ m : Fin (rOff R C tL),
      { x : Fin 4 // inArc x.val (bAt bc.1 (m.val + 1)).val (bAt bc.1 m.val).val = true } := fun m =>
    ⟨⟨ent v.1 0 (LStart R tL + 3 * m.val + 2), ent_lt4 v.1 _ _⟩, by
      have hm1 : m.val + 1 < nBlks R C tL := by have := hba.2.2.2.2.1; have := hba.2.2.2.2.2.2.1; omega
      have h0 : bAt bc.1 m.val = bNatOf v.1 tL m.val := bAt_mk (bNatOf v.1 tL) (by omega)
      have h1 : bAt bc.1 (m.val + 1) = bNatOf v.1 tL (m.val + 1) := bAt_mk (bNatOf v.1 tL) hm1
      rw [h0, h1]
      exact (row0_forced hR hRC hv hp m.val m.isLt).2.2⟩
  let xBot : ∀ m : Fin (nBlks R C tL - LLen tL),
      { x : Fin 4 // inArc x.val (bAt bc.1 (LLen tL + m.val - 1)).val (bAt bc.1 (LLen tL + m.val)).val = true } := fun m =>
    ⟨⟨ent v.1 (R - 1) (LStart R tL + 3 * (LLen tL + m.val) - (R - 1)), ent_lt4 v.1 _ _⟩, by
      have hm1 : LLen tL + m.val < nBlks R C tL := by omega
      have hLLg : 3 ≤ LLen tL := hba.2.2.2.1
      have h0 : bAt bc.1 (LLen tL + m.val - 1) = bNatOf v.1 tL (LLen tL + m.val - 1) := bAt_mk (bNatOf v.1 tL) (by omega)
      have h1 : bAt bc.1 (LLen tL + m.val) = bNatOf v.1 tL (LLen tL + m.val) := bAt_mk (bNatOf v.1 tL) hm1
      rw [h0, h1]
      exact (rowR1_forced hR hRC hv hp (LLen tL + m.val) (by omega) hm1).1⟩
  ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩

private lemma extT_tSetCast {d1 d2 : ℕ} (hd : d1 = d2) {b1 b2 : Fin 4} (hb : b1 = b2)
    (t : TSet d1 b1) {i j : ℕ} (hij : i + j < d2) :
    extT d2 b2 (tSetCast hd hb t).1 i j = extT d1 b1 t.1 i j := by
  subst hd; subst hb; rfl

lemma glueRect_to_ADData {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3)
    (v : { v : Rect R C // Good_AD R C v ∧ HasPhase v (pLOfType R tL) }) :
    glueRect R C tL (Rect_to_ADData hR hRC tL v) = v.1 := by
  ext i j
  have hv := v.2.1
  have hp := v.2.2
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hnB := nBlks_ge3 hR hRC tL
  have hL_le : LStart R tL ≤ R - 5 := by
    rcases fin3_cases tL with rfl | rfl | rfl <;> simp [LStart] <;> omega
  have hD_le : dROf R (tROf R C tL) ≤ R - 5 := by
    rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] <;> simp [dROf] <;> omega
  change glueEntry R C tL (Rect_to_ADData hR hRC tL v) i.val j.val = (v.1 i j).val
  have hent_eq : ent v.1 i.val j.val = (v.1 i j).val := ent_val v.1 i.isLt j.isLt
  rw [← hent_eq]
  dsimp only [glueEntry]
  split_ifs with hTL hBR hBL hTR hi0 hmod0 hmi hiR hmodR hmR
  · simp only [Rect_to_ADData, bAt_mk (bNatOf v.1 tL) (by omega), tLTri, extT_in _ hTL]
    symm; exact ent_val v.1 i.isLt j.isLt
  · have hsub : (R - 1 - i.val) + (C - 1 - j.val) < dROf R (tROf R C tL) := by omega
    simp only [Rect_to_ADData]
    rw [extT_tSetCast (dROf_eq_LStart R (tROf R C tL)).symm _ _ hsub, extT_in _ (by rw [← dROf_eq_LStart]; exact hsub)]
    simp only [tLTri, rot180, ent_val v.1 i.isLt j.isLt]
    have hi_eq : (⟨R - 1 - (R - 1 - i.val), by omega⟩ : Fin R) = i := Fin.ext (by dsimp; omega)
    have hj_eq : (⟨C - 1 - (C - 1 - j.val), by omega⟩ : Fin C) = j := Fin.ext (by dsimp; omega)
    rw [hi_eq, hj_eq]
  · exact (rect_blRegionVal hR hRC hv tL hp i.isLt (by omega) hBL).symm
  · exact (rect_trRegionVal hR hRC hv tL hp i.isLt j.isLt (by omega) hTR).symm
  · rw [hi0]; dsimp only [Rect_to_ADData]
    have hj_eq : LStart R tL + 3 * ((j.val - LStart R tL) / 3) + 2 = j.val := by omega
    rw [hj_eq]
  · exfalso
    have hRS := hba.2.2.2.2.2.2.2.1
    have hRSj : j.val < RStart C (tROf R C tL) := by
      by_contra hge; exact hTR (Or.inr (Or.inr ⟨hi0, by omega⟩))
    omega
  · rw [hi0]; dsimp only [Rect_to_ADData]
    rw [bAt_mk (bNatOf v.1 tL) (by
      have hRS := hba.2.2.2.2.2.2.2.1
      have hRL := hba.2.2.2.2.1
      have hrO := hba.2.2.2.2.2.2.1
      have hRSj : j.val < RStart C (tROf R C tL) := by
        by_contra hge; exact hTR (Or.inr (Or.inr ⟨hi0, by omega⟩))
      omega)]
    have hlt_rO : (j.val - LStart R tL) / 3 < rOff R C tL := by
      have hRS := hba.2.2.2.2.2.2.2.1
      have hRSj : j.val < RStart C (tROf R C tL) := by
        by_contra hge; exact hTR (Or.inr (Or.inr ⟨hi0, by omega⟩))
      omega
    have hrow := row0_forced hR hRC hv hp ((j.val - LStart R tL) / 3) hlt_rO
    have hr01 : (j.val - LStart R tL) % 3 = 0 ∨ (j.val - LStart R tL) % 3 = 1 := by omega
    rcases hr01 with hr0 | hr1
    · have hj_eq : LStart R tL + 3 * ((j.val - LStart R tL) / 3) = j.val := by omega
      conv_rhs => rw [← hj_eq]
      exact hrow.1.symm
    · have hj_eq : LStart R tL + 3 * ((j.val - LStart R tL) / 3) + 1 = j.val := by omega
      conv_rhs => rw [← hj_eq]
      exact hrow.2.1.symm
  · rw [hiR]; dsimp only [Rect_to_ADData]
    have hge_L : LLen tL ≤ (R - 1 + j.val - LStart R tL) / 3 := by
      have : ¬ (j.val + (R - 1) < LStart R tL + 3 * LLen tL) := fun h => hBL (Or.inr (Or.inr ⟨hiR, h⟩))
      omega
    have hlt_nB : (R - 1 + j.val - LStart R tL) / 3 < nBlks R C tL := by
      have he1 := hba.2.2.2.2.2.2.2.2.1
      have h10 := hba.2.2.2.2.2.2.2.2.2 _ (le_refl _)
      omega
    have hj_eq : LStart R tL + 3 * (LLen tL + ((R - 1 + j.val - LStart R tL) / 3 - LLen tL)) - (R - 1) = j.val := by omega
    rw [hj_eq]
  · exfalso
    have hge_L : LLen tL ≤ (R - 1 + j.val - LStart R tL) / 3 := by
      have : ¬ (j.val + (R - 1) < LStart R tL + 3 * LLen tL) := fun h => hBL (Or.inr (Or.inr ⟨hiR, h⟩))
      omega
    have hlt_nB : (R - 1 + j.val - LStart R tL) / 3 < nBlks R C tL := by
      have he1 := hba.2.2.2.2.2.2.2.2.1
      have h10 := hba.2.2.2.2.2.2.2.2.2 _ (le_refl _)
      omega
    omega
  · rw [hiR]; dsimp only [Rect_to_ADData]
    have hge_L : LLen tL ≤ (R - 1 + j.val - LStart R tL) / 3 := by
      have : ¬ (j.val + (R - 1) < LStart R tL + 3 * LLen tL) := fun h => hBL (Or.inr (Or.inr ⟨hiR, h⟩))
      omega
    have hlt_nB : (R - 1 + j.val - LStart R tL) / 3 < nBlks R C tL := by
      have he1 := hba.2.2.2.2.2.2.2.2.1
      have h10 := hba.2.2.2.2.2.2.2.2.2 _ (le_refl _)
      omega
    rw [bAt_mk (bNatOf v.1 tL) hlt_nB]
    have hrow := rowR1_forced hR hRC hv hp ((R - 1 + j.val - LStart R tL) / 3) hge_L hlt_nB
    have hr12 : (R - 1 + j.val - LStart R tL) % 3 = 1 ∨ (R - 1 + j.val - LStart R tL) % 3 = 2 := by omega
    rcases hr12 with hr1 | hr2
    · have hj_eq : LStart R tL + 3 * ((R - 1 + j.val - LStart R tL) / 3) - (R - 1) + 1 = j.val := by omega
      conv_rhs => rw [← hj_eq]
      exact hrow.2.1.symm
    · have hj_eq : LStart R tL + 3 * ((R - 1 + j.val - LStart R tL) / 3) - (R - 1) + 2 = j.val := by omega
      conv_rhs => rw [← hj_eq]
      exact hrow.2.2.symm
  · have hin : InDm R C i.val j.val := by
      have hj0 : j.val ≠ 0 := fun h => hBL (Or.inl h)
      have hjC : j.val ≠ C - 1 := fun h => hTR (Or.inl h)
      have h5 : i.val ≤ j.val + (R - 5) := by
        by_contra hlt; exact hBL (Or.inr (Or.inl ⟨by omega, by omega⟩))
      have h6 : j.val ≤ i.val + (C - 5) := by
        by_contra hlt; exact hTR (Or.inr (Or.inl ⟨by omega, by omega⟩))
      exact ⟨by omega, by omega, by omega, by omega, h5, h6⟩
    have hlt_nB : (i.val + j.val - LStart R tL) / 3 < nBlks R C tL := by
      have he1 := hba.2.2.2.2.2.2.2.2.1
      have h10 := hba.2.2.2.2.2.2.2.2.2 _ (le_refl _)
      omega
    dsimp only [Rect_to_ADData]
    rw [bAt_mk (bNatOf v.1 tL) hlt_nB]
    symm; exact ent_InDm_eq hR hRC hv hp hin (by omega) (by omega)

private def leftBeltKey (tL : Fin 3) {nB : ℕ} {b : Fin nB → Fin 4} :
    LeftBeltSet tL b → FreeB8 ⊕ FreeA10 :=
  match tL with
  | ⟨0, _⟩ => fun x => Sum.inl x.1
  | ⟨1, _⟩ => fun x => Sum.inr x.1
  | ⟨2, _⟩ => fun x => Sum.inr x.1
  | ⟨_ + 3, h⟩ => absurd h (by omega)

private def rightBeltKey (tR : Fin 3) {nB rO : ℕ} {b : Fin nB → Fin 4} :
    RightBeltSet tR rO b → FreeB8 ⊕ FreeA10 :=
  match tR with
  | ⟨0, _⟩ => fun x => Sum.inl x.1
  | ⟨1, _⟩ => fun x => Sum.inr x.1
  | ⟨2, _⟩ => fun x => Sum.inr x.1
  | ⟨_ + 3, h⟩ => absurd h (by omega)

private lemma adData_eq_of {R C : ℕ} {tL : Fin 3}
    {bc1 bc2 : ValidChain (nBlks R C tL)} (hbc : bc1 = bc2)
    {dL1 : TSet (LStart R tL) (bAt bc1.1 0)} {dL2 : TSet (LStart R tL) (bAt bc2.1 0)}
    (hdL : ∀ z, (dL1.1 z).val = (dL2.1 z).val)
    {dR1 : TSet (dROf R (tROf R C tL)) (bAt bc1.1 (nBlks R C tL - 1))}
    {dR2 : TSet (dROf R (tROf R C tL)) (bAt bc2.1 (nBlks R C tL - 1))}
    (hdR : ∀ z, (dR1.1 z).val = (dR2.1 z).val)
    {xBL1 : LeftBeltSet tL bc1.1} {xBL2 : LeftBeltSet tL bc2.1}
    (hxBL : leftBeltKey tL xBL1 = leftBeltKey tL xBL2)
    {xTR1 : RightBeltSet (tROf R C tL) (rOff R C tL) bc1.1}
    {xTR2 : RightBeltSet (tROf R C tL) (rOff R C tL) bc2.1}
    (hxTR : rightBeltKey (tROf R C tL) xTR1 = rightBeltKey (tROf R C tL) xTR2)
    {xTop1 : ∀ m : Fin (rOff R C tL), { x : Fin 4 // inArc x.val (bAt bc1.1 (m.val + 1)).val (bAt bc1.1 m.val).val = true }}
    {xTop2 : ∀ m : Fin (rOff R C tL), { x : Fin 4 // inArc x.val (bAt bc2.1 (m.val + 1)).val (bAt bc2.1 m.val).val = true }}
    (hxTop : ∀ m, (xTop1 m).1.val = (xTop2 m).1.val)
    {xBot1 : ∀ m : Fin (nBlks R C tL - LLen tL), { x : Fin 4 // inArc x.val (bAt bc1.1 (LLen tL + m.val - 1)).val (bAt bc1.1 (LLen tL + m.val)).val = true }}
    {xBot2 : ∀ m : Fin (nBlks R C tL - LLen tL), { x : Fin 4 // inArc x.val (bAt bc2.1 (LLen tL + m.val - 1)).val (bAt bc2.1 (LLen tL + m.val)).val = true }}
    (hxBot : ∀ m, (xBot1 m).1.val = (xBot2 m).1.val) :
    (⟨bc1, dL1, dR1, xBL1, xTR1, xTop1, xBot1⟩ : ADData R C tL) =
      ⟨bc2, dL2, dR2, xBL2, xTR2, xTop2, xBot2⟩ := by
  subst hbc
  have edL : dL1 = dL2 := Subtype.ext (funext fun z => Fin.ext (hdL z))
  have edR : dR1 = dR2 := Subtype.ext (funext fun z => Fin.ext (hdR z))
  have exBL : xBL1 = xBL2 := by
    rcases fin3_cases tL with rfl | rfl | rfl <;> exact Subtype.ext (by simpa [leftBeltKey] using hxBL)
  have exTR : xTR1 = xTR2 := by
    generalize ht : tROf R C tL = tR at xTR1 xTR2 hxTR
    rcases fin3_cases tR with rfl | rfl | rfl <;> exact Subtype.ext (by simpa [rightBeltKey] using hxTR)
  have exTop : xTop1 = xTop2 := funext fun m => Subtype.ext (Fin.ext (hxTop m))
  have exBot : xBot1 = xBot2 := funext fun m => Subtype.ext (Fin.ext (hxBot m))
  subst edL; subst edR; subst exBL; subst exTR; subst exTop; subst exBot; rfl

set_option maxHeartbeats 1200000 in
lemma toADData_glueRect {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) (d : ADData R C tL) :
    Rect_to_ADData hR hRC tL ⟨glueRect R C tL d, glueRect_good_AD hR hRC tL d, glueRect_hasPhase hR hRC tL d⟩ = d := by
  rcases d with ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩
  have hba := blk_arith hR hRC tL
  dsimp only at hba
  have hnB := nBlks_ge3 hR hRC tL
  have he1 := hba.2.2.2.2.2.2.2.2.1
  have h10 := hba.2.2.2.2.2.2.2.2.2 _ (le_refl _)
  have hRS := hba.2.2.2.2.2.2.2.1
  have hb_eq : ∀ m (hm : m < nBlks R C tL),
      bNatOf (glueRect R C tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) tL m = bAt bc.1 m := by
    intro m hm
    let k := if m = 0 then LStart R tL + 2 else LStart R tL + 3 * m
    have hk_lo : 2 ≤ k := by
      rcases fin3_cases tL with rfl | rfl | rfl <;> simp only [k, LStart, fin3_val_0, fin3_val_1, fin3_val_2] <;>
        split_ifs <;> omega
    have hL_le : LStart R tL ≤ R - 5 := by
      rcases fin3_cases tL with rfl | rfl | rfl <;> simp [LStart] <;> omega
    have hD_le : dROf R (tROf R C tL) ≤ R - 5 := by
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] <;> simp [dROf] <;> omega
    have hk_hi : k + 4 ≤ R + C := by
      by_cases hm0 : m = 0
      · simp [k, hm0]; omega
      · simp [k, hm0]
        have hm_le : 3 * m ≤ 3 * (nBlks R C tL - 1) := Nat.mul_le_mul_left 3 (by omega)
        omega
    have hmid := mid_in_Dm (by omega : 6 ≤ R) hRC hk_lo hk_hi
    have hsum : iMid R C k + (k - iMid R C k) = k := by rcases hmid with ⟨_, _, _, _⟩; omega
    have hhi : iMid R C k < R := by rcases hmid with ⟨_, h, _⟩; omega
    have hhj : k - iMid R C k < C := by rcases hmid with ⟨_, _, _, h, _⟩; omega
    apply Fin.ext
    change fDiag (glueRect R C tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) k = (bAt bc.1 m).val
    dsimp only [fDiag]
    rw [ent_glueRect R C tL _ hhi hhj,
        glueEntry_inDm hR hRC tL _ hmid (by dsimp [k] at *; split_ifs at * <;> omega)
          (by dsimp [k] at *; split_ifs at * <;> omega)]
    have hdiv : (iMid R C k + (k - iMid R C k) - LStart R tL) / 3 = m := by
      rw [hsum]; dsimp only [k]; split_ifs with hm0 <;> [subst hm0; skip] <;> omega
    rw [hdiv]
  have hbc : (⟨fun m => bNatOf (glueRect R C tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) tL m.val,
      fun m hm => by simpa [Fin.eta] using bNatOf_ne hR hRC (glueRect_hasPhase hR hRC tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) hm⟩ :
      ValidChain (nBlks R C tL)) = bc := by
    apply Subtype.ext; funext m
    simpa [bAt, m.isLt] using hb_eq m.val m.isLt
  refine adData_eq_of hbc ?_ ?_ ?_ ?_ ?_ ?_
  · intro z
    dsimp only [Rect_to_ADData, tLTri]
    have hhi : z.1.1.val < R := by have := z.2; simp [LStart] at *; omega
    have hhj : z.1.2.val < C := by have := z.2; simp [LStart] at *; omega
    have hent : ((glueRect R C tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) ⟨z.1.1.val, hhi⟩ ⟨z.1.2.val, hhj⟩).val =
        glueEntry R C tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩ z.1.1.val z.1.2.val := rfl
    rw [hent, glueEntry_TL hR hRC tL _ hhi hhj (by have := z.2; omega) (fun h => absurd h (by have := z.2; omega)),
        extT_in _ z.2]
  · intro z
    dsimp only [Rect_to_ADData]
    have hsub' : z.1.1.val + z.1.2.val < dROf R (tROf R C tL) := z.2
    have hsub : z.1.1.val + z.1.2.val < LStart R (tRToDual (tROf R C tL)) := by
      rw [← dROf_eq_LStart]; exact hsub'
    have hR' : R - 1 - z.1.1.val < R := by omega
    have hC' : C - 1 - z.1.2.val < C := by omega
    have hD_le : dROf R (tROf R C tL) ≤ R - 5 := by
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] <;> simp [dROf] <;> omega
    have hc : ∀ (d1 d2 : ℕ) (hd : d1 = d2) (b1 b2 : Fin 4) (hb : b1 = b2) (t : TSet d1 b1)
        (z' : Tri d2), ((tSetCast hd hb t).1 z').val =
          (t.1 ⟨(⟨z'.1.1.val, by omega⟩, ⟨z'.1.2.val, by omega⟩), by have := z'.2; dsimp only; omega⟩).val := by
      intro d1 d2 hd b1 b2 hb t z'; subst hd; subst hb; rfl
    rw [hc]
    have hent : (tLTri hR hRC (rot180 (glueRect R C tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩)) (tRToDual (tROf R C tL))
        ⟨(⟨z.1.1.val, by omega⟩, ⟨z.1.2.val, by omega⟩), hsub⟩).val =
        glueEntry R C tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩ (R - 1 - z.1.1.val) (C - 1 - z.1.2.val) := rfl
    rw [hent, glueEntry_BR hR hRC tL _ hR' hC' (by omega) (fun h => absurd h (by omega)), extT_in _ (by omega)]
    dsimp only
    exact congrArg (fun p : Tri (dROf R (tROf R C tL)) => (dR.1 p).val)
      (Subtype.ext (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))))
  · have hgl_bl : ∀ {i j}, i < R → j < C → LStart R tL ≤ i + j → j ≤ i + 1 →
        (if tL = 0 then R - 5 ≤ i ∧ j ≤ 4 else if tL = 1 then R - 6 ≤ i ∧ j ≤ 6 else R - 7 ≤ i ∧ j ≤ 5) →
        (R = 7 → tL = 2 → i = 0 → j ≤ 1) →
        ent (glueRect R C tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) i j = blRegionVal R tL bc.1 xBL i j := by
      intro i j hi hj hk1 hwi hbox h7
      rw [ent_glueRect R C tL _ hi hj]
      exact glueEntry_blRegion hR hRC tL _ hi hj hk1 hwi hbox h7
    rcases fin3_cases tL with rfl | rfl | rfl
    · dsimp only [Rect_to_ADData]
      have hkey : leftBeltKey 0 (rect_leftBelt hR hRC (glueRect_good_AD hR hRC 0 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) 0
          (glueRect_hasPhase hR hRC 0 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩)) =
          Sum.inl (leftB0Free (glueRect R C 0 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩)) := rfl
      rw [hkey]
      have f1 : ent (glueRect R C 0 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 2) 2 = 3 - xBL.1.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal0, show R - 1 - (R - 2) = 1 by omega] <;> try omega
      have f2 : ent (glueRect R C 0 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 1) 2 = 3 - xBL.1.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal0, show R - 1 - (R - 1) = 0 by omega] <;> try omega
      have f3 : ent (glueRect R C 0 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 3) 1 = 3 - xBL.1.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal0, show R - 1 - (R - 3) = 2 by omega] <;> try omega
      have f4 : ent (glueRect R C 0 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 2) 1 = 3 - xBL.1.2.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal0, show R - 1 - (R - 2) = 1 by omega] <;> try omega
      have f5 : ent (glueRect R C 0 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 1) 1 = 3 - xBL.1.2.2.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal0, show R - 1 - (R - 1) = 0 by omega] <;> try omega
      have f6 : ent (glueRect R C 0 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 3) 0 = 3 - xBL.1.2.2.2.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal0, show R - 1 - (R - 3) = 2 by omega] <;> try omega
      have f7 : ent (glueRect R C 0 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 2) 0 = 3 - xBL.1.2.2.2.2.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal0, show R - 1 - (R - 2) = 1 by omega] <;> try omega
      have f8 : ent (glueRect R C 0 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 1) 0 = 3 - xBL.1.2.2.2.2.2.2.2.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal0, show R - 1 - (R - 1) = 0 by omega] <;> try omega
      dsimp only [leftBeltKey, leftB0Free]
      simp only [f1, f2, f3, f4, f5, f6, f7, f8]
      try (congr 1; ext <;> (dsimp only; first | rfl | omega))
    · dsimp only [Rect_to_ADData]
      have hkey : leftBeltKey 1 (rect_leftBelt hR hRC (glueRect_good_AD hR hRC 1 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) 1
          (glueRect_hasPhase hR hRC 1 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩)) =
          Sum.inr (leftA1Free (glueRect R C 1 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩)) := rfl
      rw [hkey]
      have f1 : ent (glueRect R C 1 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 1) 4 = 3 - xBL.1.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal1, show R - 1 - (R - 1) = 0 by omega] <;> try omega
      have f2 : ent (glueRect R C 1 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 1) 3 = 3 - xBL.1.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal1, show R - 1 - (R - 1) = 0 by omega] <;> try omega
      have f3 : ent (glueRect R C 1 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 2) 2 = 3 - xBL.1.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal1, show R - 1 - (R - 2) = 1 by omega] <;> try omega
      have f4 : ent (glueRect R C 1 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 1) 2 = 3 - xBL.1.2.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal1, show R - 1 - (R - 1) = 0 by omega] <;> try omega
      have f5 : ent (glueRect R C 1 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 2) 1 = 3 - xBL.1.2.2.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal1, show R - 1 - (R - 2) = 1 by omega] <;> try omega
      have f6 : ent (glueRect R C 1 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 1) 1 = 3 - xBL.1.2.2.2.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal1, show R - 1 - (R - 1) = 0 by omega] <;> try omega
      have f7 : ent (glueRect R C 1 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 4) 0 = 3 - xBL.1.2.2.2.2.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal1, show R - 1 - (R - 4) = 3 by omega] <;> try omega
      have f8 : ent (glueRect R C 1 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 3) 0 = 3 - xBL.1.2.2.2.2.2.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal1, show R - 1 - (R - 3) = 2 by omega] <;> try omega
      have f9 : ent (glueRect R C 1 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 2) 0 = 3 - xBL.1.2.2.2.2.2.2.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal1, show R - 1 - (R - 2) = 1 by omega] <;> try omega
      have f10 : ent (glueRect R C 1 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 1) 0 = 3 - xBL.1.2.2.2.2.2.2.2.2.2.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro; omega)]
        simp [blRegionVal, blVal1, show R - 1 - (R - 1) = 0 by omega] <;> try omega
      dsimp only [leftBeltKey, leftA1Free]
      simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10]
      try (congr 1; ext <;> (dsimp only; first | rfl | omega))
    · dsimp only [Rect_to_ADData]
      have hkey : leftBeltKey 2 (rect_leftBelt hR hRC (glueRect_good_AD hR hRC 2 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) 2
          (glueRect_hasPhase hR hRC 2 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩)) =
          Sum.inr (leftA2Free (glueRect R C 2 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩)) := rfl
      rw [hkey]
      have f1 : ent (glueRect R C 2 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 5) 0 = xBL.1.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro _ _ _; omega)]
        simp [blRegionVal, blVal2, show R - 1 - (R - 5) = 4 by omega]
      have f2 : ent (glueRect R C 2 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 4) 0 = xBL.1.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro _ _ _; omega)]
        simp [blRegionVal, blVal2, show R - 1 - (R - 4) = 3 by omega]
      have f3 : ent (glueRect R C 2 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 3) 1 = xBL.1.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro _ _ _; omega)]
        simp [blRegionVal, blVal2, show R - 1 - (R - 3) = 2 by omega]
      have f4 : ent (glueRect R C 2 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 3) 0 = xBL.1.2.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro _ _ _; omega)]
        simp [blRegionVal, blVal2, show R - 1 - (R - 3) = 2 by omega]
      have f5 : ent (glueRect R C 2 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 2) 1 = xBL.1.2.2.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro _ _ _; omega)]
        simp [blRegionVal, blVal2, show R - 1 - (R - 2) = 1 by omega]
      have f6 : ent (glueRect R C 2 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 2) 0 = xBL.1.2.2.2.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro _ _ _; omega)]
        simp [blRegionVal, blVal2, show R - 1 - (R - 2) = 1 by omega]
      have f7 : ent (glueRect R C 2 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 1) 3 = xBL.1.2.2.2.2.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro _ _ _; omega)]
        simp [blRegionVal, blVal2, show R - 1 - (R - 1) = 0 by omega]
      have f8 : ent (glueRect R C 2 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 1) 2 = xBL.1.2.2.2.2.2.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro _ _ _; omega)]
        simp [blRegionVal, blVal2, show R - 1 - (R - 1) = 0 by omega]
      have f9 : ent (glueRect R C 2 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 1) 1 = xBL.1.2.2.2.2.2.2.2.2.1.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro _ _ _; omega)]
        simp [blRegionVal, blVal2, show R - 1 - (R - 1) = 0 by omega]
      have f10 : ent (glueRect R C 2 ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) (R - 1) 0 = xBL.1.2.2.2.2.2.2.2.2.2.val := by
        rw [hgl_bl (by omega) (by omega) (by simp [LStart]; try omega) (by omega) (by simp; omega) (by intro _ _ _; omega)]
        simp [blRegionVal, blVal2, show R - 1 - (R - 1) = 0 by omega]
      dsimp only [leftBeltKey, leftA2Free]
      simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10]
      try (congr 1; ext <;> (dsimp only; first | rfl | omega))
  · have hx_tr_aux : ∀ (tR : Fin 3) (ht : tROf R C tL = tR)
        (xTR' : RightBeltSet tR (rOff R C tL) bc.1)
        (h_eq : ∀ {i j}, i < R → j < C → i + j ≤ R + C - 2 - dROf R tR → C - R + i ≤ j + 1 →
          (if tR = 0 then i ≤ 4 ∧ C - 5 ≤ j else if tR = 1 then i ≤ 6 ∧ C - 6 ≤ j else i ≤ 5 ∧ C - 7 ≤ j) →
          (R = 7 → tR = 1 → i = 6 → C - 2 ≤ j) →
          ent (glueRect R C tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) i j = trRegionVal C tR (rOff R C tL) bc.1 xTR' i j),
        rightBeltKey tR (rect_rightBelt_of hR hRC (glueRect_good_AD hR hRC tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩)
          tL (glueRect_hasPhase hR hRC tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) tR ht) = rightBeltKey tR xTR' := by
      intro tR ht xTR' h_eq
      let v := glueRect R C tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩
      have erot : ∀ i j, i < R → j < C → ent (rot180 v) (R - 1 - i) (C - 1 - j) = ent v i j :=
        fun i j hi hj => by rw [ent_rot180 v (by omega) (by omega)]; congr 1 <;> omega
      rcases fin3_cases tR with rfl | rfl | rfl
      · have hkey : rightBeltKey 0 (rect_rightBelt_of hR hRC (glueRect_good_AD hR hRC tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩)
            tL (glueRect_hasPhase hR hRC tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) 0 ht) = Sum.inl (rightB0Free v) := rfl
        rw [hkey]
        have f1 : ent (rot180 v) (R - 2) 2 = 3 - xTR'.1.1.val := by
          have h1 := erot 1 (C - 3) (by omega) (by omega)
          rw [show R - 1 - 1 = R - 2 by omega, show C - 1 - (C - 3) = 2 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal0, show C - 1 - (C - 3) = 2 by omega] <;> try omega
        have f2 : ent (rot180 v) (R - 1) 2 = 3 - xTR'.1.2.1.val := by
          have h1 := erot 0 (C - 3) (by omega) (by omega)
          rw [show R - 1 - 0 = R - 1 by omega, show C - 1 - (C - 3) = 2 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal0, show C - 1 - (C - 3) = 2 by omega] <;> try omega
        have f3 : ent (rot180 v) (R - 3) 1 = 3 - xTR'.1.2.2.1.val := by
          have h1 := erot 2 (C - 2) (by omega) (by omega)
          rw [show R - 1 - 2 = R - 3 by omega, show C - 1 - (C - 2) = 1 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal0, show C - 1 - (C - 2) = 1 by omega] <;> try omega
        have f4 : ent (rot180 v) (R - 2) 1 = 3 - xTR'.1.2.2.2.1.val := by
          have h1 := erot 1 (C - 2) (by omega) (by omega)
          rw [show R - 1 - 1 = R - 2 by omega, show C - 1 - (C - 2) = 1 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal0, show C - 1 - (C - 2) = 1 by omega] <;> try omega
        have f5 : ent (rot180 v) (R - 1) 1 = 3 - xTR'.1.2.2.2.2.1.val := by
          have h1 := erot 0 (C - 2) (by omega) (by omega)
          rw [show R - 1 - 0 = R - 1 by omega, show C - 1 - (C - 2) = 1 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal0, show C - 1 - (C - 2) = 1 by omega] <;> try omega
        have f6 : ent (rot180 v) (R - 3) 0 = 3 - xTR'.1.2.2.2.2.2.1.val := by
          have h1 := erot 2 (C - 1) (by omega) (by omega)
          rw [show R - 1 - 2 = R - 3 by omega, show C - 1 - (C - 1) = 0 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal0, show C - 1 - (C - 1) = 0 by omega] <;> try omega
        have f7 : ent (rot180 v) (R - 2) 0 = 3 - xTR'.1.2.2.2.2.2.2.1.val := by
          have h1 := erot 1 (C - 1) (by omega) (by omega)
          rw [show R - 1 - 1 = R - 2 by omega, show C - 1 - (C - 1) = 0 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal0, show C - 1 - (C - 1) = 0 by omega] <;> try omega
        have f8 : ent (rot180 v) (R - 1) 0 = 3 - xTR'.1.2.2.2.2.2.2.2.val := by
          have h1 := erot 0 (C - 1) (by omega) (by omega)
          rw [show R - 1 - 0 = R - 1 by omega, show C - 1 - (C - 1) = 0 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal0, show C - 1 - (C - 1) = 0 by omega] <;> try omega
        dsimp only [rightBeltKey, rightB0Free, leftB0Free]
        simp only [f1, f2, f3, f4, f5, f6, f7, f8]
        try (congr 1; ext <;> (dsimp only; first | rfl | omega))
      · have hkey : rightBeltKey 1 (rect_rightBelt_of hR hRC (glueRect_good_AD hR hRC tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩)
            tL (glueRect_hasPhase hR hRC tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) 1 ht) = Sum.inr (rightA2Free v) := rfl
        rw [hkey]
        have f1 : ent (rot180 v) (R - 5) 0 = xTR'.1.1.val := by
          have h1 := erot 4 (C - 1) (by omega) (by omega)
          rw [show R - 1 - 4 = R - 5 by omega, show C - 1 - (C - 1) = 0 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ _ e; omega)]
          simp [trRegionVal, blVal2, show C - 1 - (C - 1) = 0 by omega]
        have f2 : ent (rot180 v) (R - 4) 0 = xTR'.1.2.1.val := by
          have h1 := erot 3 (C - 1) (by omega) (by omega)
          rw [show R - 1 - 3 = R - 4 by omega, show C - 1 - (C - 1) = 0 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ _ e; omega)]
          simp [trRegionVal, blVal2, show C - 1 - (C - 1) = 0 by omega]
        have f3 : ent (rot180 v) (R - 3) 1 = xTR'.1.2.2.1.val := by
          have h1 := erot 2 (C - 2) (by omega) (by omega)
          rw [show R - 1 - 2 = R - 3 by omega, show C - 1 - (C - 2) = 1 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ _ e; omega)]
          simp [trRegionVal, blVal2, show C - 1 - (C - 2) = 1 by omega]
        have f4 : ent (rot180 v) (R - 3) 0 = xTR'.1.2.2.2.1.val := by
          have h1 := erot 2 (C - 1) (by omega) (by omega)
          rw [show R - 1 - 2 = R - 3 by omega, show C - 1 - (C - 1) = 0 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ _ e; omega)]
          simp [trRegionVal, blVal2, show C - 1 - (C - 1) = 0 by omega]
        have f5 : ent (rot180 v) (R - 2) 1 = xTR'.1.2.2.2.2.1.val := by
          have h1 := erot 1 (C - 2) (by omega) (by omega)
          rw [show R - 1 - 1 = R - 2 by omega, show C - 1 - (C - 2) = 1 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ _ e; omega)]
          simp [trRegionVal, blVal2, show C - 1 - (C - 2) = 1 by omega]
        have f6 : ent (rot180 v) (R - 2) 0 = xTR'.1.2.2.2.2.2.1.val := by
          have h1 := erot 1 (C - 1) (by omega) (by omega)
          rw [show R - 1 - 1 = R - 2 by omega, show C - 1 - (C - 1) = 0 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ _ e; omega)]
          simp [trRegionVal, blVal2, show C - 1 - (C - 1) = 0 by omega]
        have f7 : ent (rot180 v) (R - 1) 3 = xTR'.1.2.2.2.2.2.2.1.val := by
          have h1 := erot 0 (C - 4) (by omega) (by omega)
          rw [show R - 1 - 0 = R - 1 by omega, show C - 1 - (C - 4) = 3 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ _ e; omega)]
          simp [trRegionVal, blVal2, show C - 1 - (C - 4) = 3 by omega]
        have f8 : ent (rot180 v) (R - 1) 2 = xTR'.1.2.2.2.2.2.2.2.1.val := by
          have h1 := erot 0 (C - 3) (by omega) (by omega)
          rw [show R - 1 - 0 = R - 1 by omega, show C - 1 - (C - 3) = 2 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ _ e; omega)]
          simp [trRegionVal, blVal2, show C - 1 - (C - 3) = 2 by omega]
        have f9 : ent (rot180 v) (R - 1) 1 = xTR'.1.2.2.2.2.2.2.2.2.1.val := by
          have h1 := erot 0 (C - 2) (by omega) (by omega)
          rw [show R - 1 - 0 = R - 1 by omega, show C - 1 - (C - 2) = 1 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ _ e; omega)]
          simp [trRegionVal, blVal2, show C - 1 - (C - 2) = 1 by omega]
        have f10 : ent (rot180 v) (R - 1) 0 = xTR'.1.2.2.2.2.2.2.2.2.2.val := by
          have h1 := erot 0 (C - 1) (by omega) (by omega)
          rw [show R - 1 - 0 = R - 1 by omega, show C - 1 - (C - 1) = 0 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ _ e; omega)]
          simp [trRegionVal, blVal2, show C - 1 - (C - 1) = 0 by omega]
        dsimp only [rightBeltKey, rightA2Free, leftA2Free]
        simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10]
        try (congr 1; ext <;> (dsimp only; first | rfl | omega))
      · have hkey : rightBeltKey 2 (rect_rightBelt_of hR hRC (glueRect_good_AD hR hRC tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩)
            tL (glueRect_hasPhase hR hRC tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩) 2 ht) = Sum.inr (rightA1Free v) := rfl
        rw [hkey]
        have f1 : ent (rot180 v) (R - 1) 4 = 3 - xTR'.1.1.val := by
          have h1 := erot 0 (C - 5) (by omega) (by omega)
          rw [show R - 1 - 0 = R - 1 by omega, show C - 1 - (C - 5) = 4 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal1, show C - 1 - (C - 5) = 4 by omega] <;> try omega
        have f2 : ent (rot180 v) (R - 1) 3 = 3 - xTR'.1.2.1.val := by
          have h1 := erot 0 (C - 4) (by omega) (by omega)
          rw [show R - 1 - 0 = R - 1 by omega, show C - 1 - (C - 4) = 3 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal1, show C - 1 - (C - 4) = 3 by omega] <;> try omega
        have f3 : ent (rot180 v) (R - 2) 2 = 3 - xTR'.1.2.2.1.val := by
          have h1 := erot 1 (C - 3) (by omega) (by omega)
          rw [show R - 1 - 1 = R - 2 by omega, show C - 1 - (C - 3) = 2 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal1, show C - 1 - (C - 3) = 2 by omega] <;> try omega
        have f4 : ent (rot180 v) (R - 1) 2 = 3 - xTR'.1.2.2.2.1.val := by
          have h1 := erot 0 (C - 3) (by omega) (by omega)
          rw [show R - 1 - 0 = R - 1 by omega, show C - 1 - (C - 3) = 2 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal1, show C - 1 - (C - 3) = 2 by omega] <;> try omega
        have f5 : ent (rot180 v) (R - 2) 1 = 3 - xTR'.1.2.2.2.2.1.val := by
          have h1 := erot 1 (C - 2) (by omega) (by omega)
          rw [show R - 1 - 1 = R - 2 by omega, show C - 1 - (C - 2) = 1 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal1, show C - 1 - (C - 2) = 1 by omega] <;> try omega
        have f6 : ent (rot180 v) (R - 1) 1 = 3 - xTR'.1.2.2.2.2.2.1.val := by
          have h1 := erot 0 (C - 2) (by omega) (by omega)
          rw [show R - 1 - 0 = R - 1 by omega, show C - 1 - (C - 2) = 1 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal1, show C - 1 - (C - 2) = 1 by omega] <;> try omega
        have f7 : ent (rot180 v) (R - 4) 0 = 3 - xTR'.1.2.2.2.2.2.2.1.val := by
          have h1 := erot 3 (C - 1) (by omega) (by omega)
          rw [show R - 1 - 3 = R - 4 by omega, show C - 1 - (C - 1) = 0 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal1, show C - 1 - (C - 1) = 0 by omega] <;> try omega
        have f8 : ent (rot180 v) (R - 3) 0 = 3 - xTR'.1.2.2.2.2.2.2.2.1.val := by
          have h1 := erot 2 (C - 1) (by omega) (by omega)
          rw [show R - 1 - 2 = R - 3 by omega, show C - 1 - (C - 1) = 0 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal1, show C - 1 - (C - 1) = 0 by omega] <;> try omega
        have f9 : ent (rot180 v) (R - 2) 0 = 3 - xTR'.1.2.2.2.2.2.2.2.2.1.val := by
          have h1 := erot 1 (C - 1) (by omega) (by omega)
          rw [show R - 1 - 1 = R - 2 by omega, show C - 1 - (C - 1) = 0 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal1, show C - 1 - (C - 1) = 0 by omega] <;> try omega
        have f10 : ent (rot180 v) (R - 1) 0 = 3 - xTR'.1.2.2.2.2.2.2.2.2.2.val := by
          have h1 := erot 0 (C - 1) (by omega) (by omega)
          rw [show R - 1 - 0 = R - 1 by omega, show C - 1 - (C - 1) = 0 by omega] at h1
          rw [h1, h_eq (by omega) (by omega) (by simp [dROf]; omega) (by omega) (by simp; omega) (by intro _ h; cases h)]
          simp [trRegionVal, blVal1, show C - 1 - (C - 1) = 0 by omega] <;> try omega
        dsimp only [rightBeltKey, rightA1Free, leftA1Free]
        simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10]
        try (congr 1; ext <;> (dsimp only; first | rfl | omega))
    exact hx_tr_aux (tROf R C tL) rfl xTR fun {i j} hi hj hk2 hwi hbox h7R => by
      rw [ent_glueRect R C tL _ hi hj]
      exact glueEntry_trRegion hR hRC tL ⟨bc, dL, dR, xBL, xTR, xTop, xBot⟩ hi hj hk2 hwi hbox h7R
  · intro m
    dsimp only [Rect_to_ADData]
    have hRS_le : RStart C (tROf R C tL) ≤ C - 5 := by
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] <;> simp [RStart] <;> omega
    have hj : LStart R tL + 3 * m.val + 2 < C := by
      have := m.isLt; omega
    have hk2 : 0 + (LStart R tL + 3 * m.val + 2) ≤ R + C - 2 - dROf R (tROf R C tL) := by
      have := h10; omega
    rw [ent_glueRect R C tL _ (by omega : 0 < R) hj,
        glueEntry_row0 hR hRC tL _ (by omega) hj (by omega) (by omega) hk2 (by omega),
        topRowEntry_arc tL _ (LStart R tL + 3 * m.val + 2) m.val (by omega) (by omega) m.isLt]
  · intro m
    dsimp only [Rect_to_ADData]
    have hLLg : 3 ≤ LLen tL := hba.2.2.2.1
    have hj : LStart R tL + 3 * (LLen tL + m.val) - (R - 1) < C := by
      have := m.isLt; omega
    have hk1 : R - 1 + (LStart R tL + 3 * (LLen tL + m.val) - (R - 1)) = LStart R tL + 3 * (LLen tL + m.val) := by
      rcases fin3_cases tL with rfl | rfl | rfl <;> simp [LStart, LLen_0, LLen_1, LLen_2] <;> omega
    have hcut : BL_cut tL ≤ LStart R tL + 3 * (LLen tL + m.val) - (R - 1) := by
      rcases fin3_cases tL with rfl | rfl | rfl <;>
        simp only [BL_cut_0, BL_cut_1, BL_cut_2, LStart, LLen_0, LLen_1, LLen_2, fin3_val_0, fin3_val_1, fin3_val_2] <;>
        omega
    have hk2_bot : R - 1 + (LStart R tL + 3 * (LLen tL + m.val) - (R - 1)) ≤ R + C - 2 - dROf R (tROf R C tL) := by
      have := m.isLt; omega
    rw [ent_glueRect R C tL _ (by omega : R - 1 < R) hj,
        glueEntry_rowR1 hR hRC tL _ (by omega) (by omega) hj (Or.inl (by omega)) hcut hk2_bot,
        botRowEntry_arc tL _ (LStart R tL + 3 * (LLen tL + m.val) - (R - 1)) (LLen tL + m.val)
          (by omega) (by omega) (by have := m.isLt; omega)]
    dsimp only
    exact congrArg (fun k : Fin (nBlks R C tL - LLen tL) => (xBot k).1.val) (Fin.ext (by dsimp only; omega))

noncomputable def Rect_AD_equiv {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) :
    { v : Rect R C // Good_AD R C v ∧ HasPhase v (pLOfType R tL) } ≃ ADData R C tL where
  toFun := Rect_to_ADData hR hRC tL
  invFun d := ⟨glueRect R C tL d, glueRect_good_AD hR hRC tL d, glueRect_hasPhase hR hRC tL d⟩
  left_inv v := Subtype.ext (glueRect_to_ADData hR hRC tL v)
  right_inv d := toADData_glueRect hR hRC tL d

/-! ### Part 4A.2: Exact `ADData` counting, `T = 2 * F_AD_rect`, and `C ≥ R + 8` vs `R ≤ C ≤ R + 7` -/

section
open Classical

noncomputable def F_AD_rect (R C : ℕ) : ℕ :=
  Fintype.card { v : Rect R C // Good_AD R C v }

lemma T_eq_two_F_AD {R C : ℕ} (hR : 6 ≤ R) (hC : 7 ≤ C) :
    T R C = 2 * F_AD_rect R C := by
  have hT : T R C = Fintype.card { v : Rect R C // GoodR R C v } := by
    rw [T, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.filter_congr fun v _ => by simp [good_iff_goodR])
  let eSplit : { v : Rect R C // GoodR R C v } ≃
      { v : Rect R C // Good_AD R C v } ⊕ { v : Rect R C // Good_MD R C v } :=
    { toFun := fun v =>
        if h : Good_AD R C v.1 then Sum.inl ⟨v.1, h⟩
        else Sum.inr ⟨v.1, (goodR_dichotomy hR hC v.2).resolve_left h⟩
      invFun := Sum.elim (fun v => ⟨v.1, v.2.1⟩) (fun v => ⟨v.1, v.2.1⟩)
      left_inv := fun v => by
        by_cases h : Good_AD R C v.1 <;> simp [h]
      right_inv := by
        rintro (⟨v, h⟩ | ⟨v, h⟩)
        · simp [h]
        · have hn : ¬ Good_AD R C v := fun had => good_AD_MD_disjoint hR hC ⟨had, h⟩
          simp [hn] }
  let eMD : { v : Rect R C // Good_MD R C v } ≃ { v : Rect R C // Good_AD R C v } :=
    { toFun := fun v => ⟨mirrorH_neg v.1, (good_AD_iff_mirror_MD v.1).2 v.2⟩
      invFun := fun v => ⟨mirrorH_neg v.1, (good_AD_iff_mirror_MD (mirrorH_neg v.1)).1
        (by simpa [mirrorH_neg_invol] using v.2)⟩
      left_inv := fun v => Subtype.ext (mirrorH_neg_invol v.1)
      right_inv := fun v => Subtype.ext (mirrorH_neg_invol v.1) }
  rw [hT, Fintype.card_congr eSplit, Fintype.card_sum, Fintype.card_congr eMD]
  change F_AD_rect R C + F_AD_rect R C = 2 * F_AD_rect R C
  omega

lemma F_AD_rect_eq_sum {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) :
    F_AD_rect R C = ∑ tL : Fin 3, Fintype.card (ADData R C tL) := by
  have e : { v : Rect R C // Good_AD R C v } ≃ Σ tL : Fin 3, ADData R C tL :=
    (Good_AD_equiv_sum hR hRC).trans (Equiv.sigmaCongrRight fun tL => Rect_AD_equiv hR hRC tL)
  rw [F_AD_rect, Fintype.card_congr e, Fintype.card_sigma]

def chainBeltWeight (tL tR : Fin 3) (nB rO L_len : ℕ) (b : Fin nB → Fin 4) : ℕ :=
  (match tL with
    | 0 => NB4 (3 - bAt b 0) (3 - bAt b 1) (3 - bAt b 2)
    | 1 => NA4 (3 - bAt b 0) (3 - bAt b 1) (3 - bAt b 2) (3 - bAt b 3)
    | 2 => NA4 (bAt b 3) (bAt b 2) (bAt b 1) (bAt b 0)) *
  (match tR with
    | 0 => NB4 (bAt b rO) (bAt b (rO + 1)) (bAt b (rO + 2))
    | 1 => NA4 (bAt b rO) (bAt b (rO + 1)) (bAt b (rO + 2)) (bAt b (rO + 3))
    | 2 => NA4 (3 - bAt b (rO + 3)) (3 - bAt b (rO + 2)) (3 - bAt b (rO + 1)) (3 - bAt b rO)) *
  (∏ m : Fin rO, top_k (bAt b m.val) (bAt b (m.val + 1))) *
  (∏ m : Fin (nB - L_len), bot_k (bAt b (L_len + m.val - 1)) (bAt b (L_len + m.val)))

lemma ADData_card {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (tL : Fin 3) :
    Fintype.card (ADData R C tL) =
      w (LStart R tL) * w (dROf R (tROf R C tL)) *
        ∑ bc : ValidChain (nBlks R C tL),
          chainBeltWeight tL (tROf R C tL) (nBlks R C tL) (rOff R C tL) (LLen tL) bc.1 := by
  classical
  have hba := blk_arith hR hRC tL
  rw [Fintype.card_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun bc _ => ?_
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      TSet_card, TSet_card,
      LeftBeltSet_card tL hba.2.2.2.2.2.1 bc.1 bc.2,
      RightBeltSet_card (tROf R C tL) hba.2.2.2.2.2.2.1 bc.1 bc.2,
      card_AD_chain_pi_top hR hRC tL bc.1 bc.2,
      card_AD_chain_pi_bot hR hRC tL bc.1 bc.2]
  dsimp only [chainBeltWeight]
  ring

lemma w_eq_w' (d : ℕ) : w d = w' (d + 1) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | d + 3 =>
      rw [w_step, w'_step]
      congr 1
      exact ih d (by omega)

private lemma top_k_mul_bot_k_eq_M (a b : Fin 4) : top_k a b * bot_k a b = M_mat a b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma top_k_self (a : Fin 4) : top_k a a = 0 := by fin_cases a <;> decide
private lemma bot_k_self (a : Fin 4) : bot_k a a = 0 := by fin_cases a <;> decide

private lemma sum_M_chain (k : ℕ) :
    (∑ q : Fin (k + 1) → Fin 4, ∏ i : Fin k, M_mat (q i.castSucc) (q i.succ)) = 4 * 10 ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    let e : (Fin (k + 2) → Fin 4) ≃ (Fin (k + 1) → Fin 4) × Fin 4 :=
      { toFun := fun q => (fun i => q i.castSucc, q (Fin.last (k + 1)))
        invFun := fun (p, y) => Fin.snoc p y
        left_inv := fun q => funext fun i => by
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp [Fin.snoc_castSucc]
        right_inv := fun ⟨p, y⟩ => by
          ext1
          · funext i; simp [Fin.snoc_castSucc]
          · simp }
    rw [Fintype.sum_equiv e _ (fun ⟨p, y⟩ =>
        (∏ i : Fin k, M_mat (p i.castSucc) (p i.succ)) * M_mat (p (Fin.last k)) y) (fun q => by
      dsimp [e]
      rw [Fin.prod_univ_castSucc]
      rfl)]
    rw [Fintype.sum_prod_type]
    have hsum : ∀ p : Fin (k + 1) → Fin 4,
        (∑ y : Fin 4, (∏ i : Fin k, M_mat (p i.castSucc) (p i.succ)) * M_mat (p (Fin.last k)) y) =
          (∏ i : Fin k, M_mat (p i.castSucc) (p i.succ)) * 10 := fun p => by
      rw [← Finset.mul_sum, M_row_sum]
    simp_rw [hsum]
    rw [← Finset.sum_mul, ih]
    ring

private lemma chainBeltWeight_eq_zero_of_invalid {tL tR : Fin 3} {nB rO L_len : ℕ}
    (hle : L_len - 1 ≤ rO) (hLL : 1 ≤ L_len) (b : Fin nB → Fin 4)
    (hbad : ¬ ∀ m : ℕ, (hm : m + 1 < nB) → b ⟨m, by omega⟩ ≠ b ⟨m + 1, hm⟩) :
    chainBeltWeight tL tR nB rO L_len b = 0 := by
  push_neg at hbad
  rcases hbad with ⟨m, hm, heq⟩
  dsimp only [chainBeltWeight]
  by_cases hmr : m < rO
  · have hz : (∏ x : Fin rO, top_k (bAt b x.val) (bAt b (x.val + 1))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨m, hmr⟩) (by
        simp [bAt, hm, Nat.lt_trans (Nat.lt_succ_self m) hm, heq, top_k_self])
    simp [hz]
  · have hmL : m + 1 - L_len < nB - L_len := by omega
    have hz : (∏ x : Fin (nB - L_len), bot_k (bAt b (L_len + x.val - 1)) (bAt b (L_len + x.val))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨m + 1 - L_len, hmL⟩) (by
        have e1 : L_len + (m + 1 - L_len) - 1 = m := by omega
        have e2 : L_len + (m + 1 - L_len) = m + 1 := by omega
        rw [e1, e2]
        simp [bAt, hm, Nat.lt_trans (Nat.lt_succ_self m) hm, heq, bot_k_self])
    simp [hz]

private def splitFunEquiv (pL k sL : ℕ) :
    (Fin (pL + (k + 1) + sL) → Fin 4) ≃
      (Fin pL → Fin 4) × (Fin (k + 1) → Fin 4) × (Fin sL → Fin 4) where
  toFun b :=
    (fun i => b ⟨i.val, by omega⟩,
     fun i => b ⟨pL + i.val, by omega⟩,
     fun i => b ⟨pL + (k + 1) + i.val, by omega⟩)
  invFun := fun (p, q, r) i =>
    if h1 : i.val < pL then p ⟨i.val, h1⟩
    else if h2 : i.val < pL + (k + 1) then q ⟨i.val - pL, by omega⟩
    else r ⟨i.val - (pL + (k + 1)), by omega⟩
  left_inv b := by
    funext i
    dsimp only
    split_ifs with h1 h2 <;> congr 1 <;> exact Fin.ext (by dsimp; omega)
  right_inv := by
    rintro ⟨p, q, r⟩
    ext1
    · funext i; simp [i.isLt]
    · ext1
      · funext i
        have h1 : ¬ (pL + i.val < pL) := by omega
        have h2 : pL + i.val < pL + (k + 1) := by omega
        simp [h1, h2]
      · funext i
        have h1 : ¬ (pL + (k + 1) + i.val < pL) := by omega
        have h2 : ¬ (pL + (k + 1) + i.val < pL + (k + 1)) := by omega
        simp [h1, h2]

def ELeft (tL : Fin 3) : ℕ := if tL = 0 then 158 else 2582
def ERight (tR : Fin 3) : ℕ := if tR = 0 then 158 else 2582

private lemma splitFun_bAt_p {pL k sL : ℕ} (p : Fin pL → Fin 4) (q : Fin (k + 1) → Fin 4)
    (r : Fin sL → Fin 4) {m : ℕ} (hm : m < pL) :
    bAt (splitFunEquiv pL k sL |>.symm (p, q, r)) m = p ⟨m, hm⟩ := by
  simp [splitFunEquiv, bAt, hm, Nat.lt_trans hm (by omega : pL < pL + (k + 1) + sL)]

private lemma splitFun_bAt_q {pL k sL : ℕ} (p : Fin pL → Fin 4) (q : Fin (k + 1) → Fin 4)
    (r : Fin sL → Fin 4) {m : ℕ} (hm : m ≤ k) :
    bAt (splitFunEquiv pL k sL |>.symm (p, q, r)) (pL + m) = q ⟨m, by omega⟩ := by
  have h1 : ¬ (pL + m < pL) := by omega
  have h2 : pL + m < pL + (k + 1) := by omega
  have h3 : pL + m < pL + (k + 1) + sL := by omega
  simp [splitFunEquiv, bAt, h1, h2, h3]

private lemma splitFun_bAt_r {pL k sL : ℕ} (p : Fin pL → Fin 4) (q : Fin (k + 1) → Fin 4)
    (r : Fin sL → Fin 4) {m : ℕ} (hm : m < sL) :
    bAt (splitFunEquiv pL k sL |>.symm (p, q, r)) (pL + (k + 1) + m) = r ⟨m, hm⟩ := by
  have h1 : ¬ (pL + (k + 1) + m < pL) := by omega
  have h2 : ¬ (pL + (k + 1) + m < pL + (k + 1)) := by omega
  have h3 : pL + (k + 1) + m < pL + (k + 1) + sL := by omega
  simp [splitFunEquiv, bAt, h1, h2, h3]

private lemma sum_fin2_fun (f : Fin 4 → Fin 4 → ℕ) :
    (∑ p : Fin 2 → Fin 4, f (p 0) (p 1)) = ∑ b0 : Fin 4, ∑ b1 : Fin 4, f b0 b1 := by
  let e : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 :=
    { toFun := fun p => (p 0, p 1)
      invFun := fun (a, b) i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨_ + 2, h⟩ => absurd h (by omega)
      left_inv := fun p => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ => rfl }
  rw [Fintype.sum_equiv e (fun p => f (p 0) (p 1)) (fun ab => f ab.1 ab.2) (fun _ => rfl), Fintype.sum_prod_type]

private lemma sum_fin3_fun (f : Fin 4 → Fin 4 → Fin 4 → ℕ) :
    (∑ p : Fin 3 → Fin 4, f (p 0) (p 1) (p 2)) =
      ∑ b0 : Fin 4, ∑ b1 : Fin 4, ∑ b2 : Fin 4, f b0 b1 b2 := by
  let e : (Fin 3 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 :=
    { toFun := fun p => (p 0, p 1, p 2)
      invFun := fun (a, b, c) i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨_ + 3, h⟩ => absurd h (by omega)
      left_inv := fun p => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c⟩ => rfl }
  rw [Fintype.sum_equiv e (fun p => f (p 0) (p 1) (p 2)) (fun abc => f abc.1 abc.2.1 abc.2.2) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]

private def wLFn (tL : Fin 3) (p : Fin (LLen tL - 1) → Fin 4) (q0 : Fin 4) : ℕ :=
  match tL with
  | ⟨0, _⟩ => NB4 (3 - p ⟨0, by simp [LLen_0]⟩) (3 - p ⟨1, by simp [LLen_0]⟩) (3 - q0) *
      (top_k (p ⟨0, by simp [LLen_0]⟩) (p ⟨1, by simp [LLen_0]⟩) * top_k (p ⟨1, by simp [LLen_0]⟩) q0)
  | ⟨1, _⟩ => NA4 (3 - p ⟨0, by simp [LLen_1]⟩) (3 - p ⟨1, by simp [LLen_1]⟩) (3 - p ⟨2, by simp [LLen_1]⟩) (3 - q0) *
      (top_k (p ⟨0, by simp [LLen_1]⟩) (p ⟨1, by simp [LLen_1]⟩) * top_k (p ⟨1, by simp [LLen_1]⟩) (p ⟨2, by simp [LLen_1]⟩) * top_k (p ⟨2, by simp [LLen_1]⟩) q0)
  | ⟨2, _⟩ => NA4 q0 (p ⟨2, by simp [LLen_2]⟩) (p ⟨1, by simp [LLen_2]⟩) (p ⟨0, by simp [LLen_2]⟩) *
      (top_k (p ⟨0, by simp [LLen_2]⟩) (p ⟨1, by simp [LLen_2]⟩) * top_k (p ⟨1, by simp [LLen_2]⟩) (p ⟨2, by simp [LLen_2]⟩) * top_k (p ⟨2, by simp [LLen_2]⟩) q0)
  | ⟨_ + 3, h⟩ => absurd h (by omega)

private def wRFn (tR : Fin 3) (qk : Fin 4) (r : Fin (RLen tR - 1) → Fin 4) : ℕ :=
  match tR with
  | ⟨0, _⟩ => NB4 qk (r ⟨0, by simp [RLen_0]⟩) (r ⟨1, by simp [RLen_0]⟩) *
      (bot_k qk (r ⟨0, by simp [RLen_0]⟩) * bot_k (r ⟨0, by simp [RLen_0]⟩) (r ⟨1, by simp [RLen_0]⟩))
  | ⟨1, _⟩ => NA4 qk (r ⟨0, by simp [RLen_1]⟩) (r ⟨1, by simp [RLen_1]⟩) (r ⟨2, by simp [RLen_1]⟩) *
      (bot_k qk (r ⟨0, by simp [RLen_1]⟩) * bot_k (r ⟨0, by simp [RLen_1]⟩) (r ⟨1, by simp [RLen_1]⟩) * bot_k (r ⟨1, by simp [RLen_1]⟩) (r ⟨2, by simp [RLen_1]⟩))
  | ⟨2, _⟩ => NA4 (3 - r ⟨2, by simp [RLen_2]⟩) (3 - r ⟨1, by simp [RLen_2]⟩) (3 - r ⟨0, by simp [RLen_2]⟩) (3 - qk) *
      (bot_k qk (r ⟨0, by simp [RLen_2]⟩) * bot_k (r ⟨0, by simp [RLen_2]⟩) (r ⟨1, by simp [RLen_2]⟩) * bot_k (r ⟨1, by simp [RLen_2]⟩) (r ⟨2, by simp [RLen_2]⟩))
  | ⟨_ + 3, h⟩ => absurd h (by omega)

private lemma leftFactor_eq_0 (k sL : ℕ) (p : Fin (LLen 0 - 1) → Fin 4)
    (q : Fin (k + 1) → Fin 4) (r : Fin sL → Fin 4) :
    NB4 (3 - bAt ((splitFunEquiv (LLen 0 - 1) k sL).symm (p, q, r)) 0)
        (3 - bAt ((splitFunEquiv (LLen 0 - 1) k sL).symm (p, q, r)) 1)
        (3 - bAt ((splitFunEquiv (LLen 0 - 1) k sL).symm (p, q, r)) 2) *
    (∏ m : Fin (LLen 0 - 1), top_k (bAt ((splitFunEquiv (LLen 0 - 1) k sL).symm (p, q, r)) m.val)
        (bAt ((splitFunEquiv (LLen 0 - 1) k sL).symm (p, q, r)) (m.val + 1))) = wLFn 0 p (q 0) := by
  have ep : LLen 0 - 1 = 2 := by simp [LLen_0]
  have h0 := splitFun_bAt_p (pL := LLen 0 - 1) (k := k) (sL := sL) p q r (m := 0) (by omega)
  have h1 := splitFun_bAt_p (pL := LLen 0 - 1) (k := k) (sL := sL) p q r (m := 1) (by omega)
  have h2 := splitFun_bAt_q (pL := LLen 0 - 1) (k := k) (sL := sL) p q r (m := 0) (by omega)
  simp only [ep] at h2
  dsimp only [wLFn]
  have hprod : (∏ m : Fin (LLen 0 - 1), top_k (bAt ((splitFunEquiv (LLen 0 - 1) k sL).symm (p, q, r)) m.val)
        (bAt ((splitFunEquiv (LLen 0 - 1) k sL).symm (p, q, r)) (m.val + 1))) =
      top_k (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) * top_k (p ⟨1, by omega⟩) (q 0) := by
    rw [Fintype.prod_equiv (Fin.castOrderIso ep).toEquiv
        (fun m : Fin (LLen 0 - 1) => top_k (bAt ((splitFunEquiv (LLen 0 - 1) k sL).symm (p, q, r)) m.val)
          (bAt ((splitFunEquiv (LLen 0 - 1) k sL).symm (p, q, r)) (m.val + 1)))
        (fun m : Fin 2 => top_k (bAt ((splitFunEquiv (LLen 0 - 1) k sL).symm (p, q, r)) m.val)
          (bAt ((splitFunEquiv (LLen 0 - 1) k sL).symm (p, q, r)) (m.val + 1)))
        (fun _ => rfl)]
    rw [Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    rw [h0, h1, h2]; rfl
  rw [h0, h1, h2, hprod]; rfl

private lemma leftFactor_eq_1 (k sL : ℕ) (p : Fin (LLen 1 - 1) → Fin 4)
    (q : Fin (k + 1) → Fin 4) (r : Fin sL → Fin 4) :
    NA4 (3 - bAt ((splitFunEquiv (LLen 1 - 1) k sL).symm (p, q, r)) 0)
        (3 - bAt ((splitFunEquiv (LLen 1 - 1) k sL).symm (p, q, r)) 1)
        (3 - bAt ((splitFunEquiv (LLen 1 - 1) k sL).symm (p, q, r)) 2)
        (3 - bAt ((splitFunEquiv (LLen 1 - 1) k sL).symm (p, q, r)) 3) *
    (∏ m : Fin (LLen 1 - 1), top_k (bAt ((splitFunEquiv (LLen 1 - 1) k sL).symm (p, q, r)) m.val)
        (bAt ((splitFunEquiv (LLen 1 - 1) k sL).symm (p, q, r)) (m.val + 1))) = wLFn 1 p (q 0) := by
  have ep : LLen 1 - 1 = 3 := by simp [LLen_1]
  have h0 := splitFun_bAt_p (pL := LLen 1 - 1) (k := k) (sL := sL) p q r (m := 0) (by omega)
  have h1 := splitFun_bAt_p (pL := LLen 1 - 1) (k := k) (sL := sL) p q r (m := 1) (by omega)
  have h2 := splitFun_bAt_p (pL := LLen 1 - 1) (k := k) (sL := sL) p q r (m := 2) (by omega)
  have h3 := splitFun_bAt_q (pL := LLen 1 - 1) (k := k) (sL := sL) p q r (m := 0) (by omega)
  simp only [ep] at h3
  dsimp only [wLFn]
  have hprod : (∏ m : Fin (LLen 1 - 1), top_k (bAt ((splitFunEquiv (LLen 1 - 1) k sL).symm (p, q, r)) m.val)
        (bAt ((splitFunEquiv (LLen 1 - 1) k sL).symm (p, q, r)) (m.val + 1))) =
      top_k (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) * top_k (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) *
        top_k (p ⟨2, by omega⟩) (q 0) := by
    rw [Fintype.prod_equiv (Fin.castOrderIso ep).toEquiv
        (fun m : Fin (LLen 1 - 1) => top_k (bAt ((splitFunEquiv (LLen 1 - 1) k sL).symm (p, q, r)) m.val)
          (bAt ((splitFunEquiv (LLen 1 - 1) k sL).symm (p, q, r)) (m.val + 1)))
        (fun m : Fin 3 => top_k (bAt ((splitFunEquiv (LLen 1 - 1) k sL).symm (p, q, r)) m.val)
          (bAt ((splitFunEquiv (LLen 1 - 1) k sL).symm (p, q, r)) (m.val + 1)))
        (fun _ => rfl)]
    rw [Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [h0, h1, h2, h3]; simp [mul_assoc]
  rw [h0, h1, h2, h3, hprod]; rfl

private lemma leftFactor_eq_2 (k sL : ℕ) (p : Fin (LLen 2 - 1) → Fin 4)
    (q : Fin (k + 1) → Fin 4) (r : Fin sL → Fin 4) :
    NA4 (bAt ((splitFunEquiv (LLen 2 - 1) k sL).symm (p, q, r)) 3)
        (bAt ((splitFunEquiv (LLen 2 - 1) k sL).symm (p, q, r)) 2)
        (bAt ((splitFunEquiv (LLen 2 - 1) k sL).symm (p, q, r)) 1)
        (bAt ((splitFunEquiv (LLen 2 - 1) k sL).symm (p, q, r)) 0) *
    (∏ m : Fin (LLen 2 - 1), top_k (bAt ((splitFunEquiv (LLen 2 - 1) k sL).symm (p, q, r)) m.val)
        (bAt ((splitFunEquiv (LLen 2 - 1) k sL).symm (p, q, r)) (m.val + 1))) = wLFn 2 p (q 0) := by
  have ep : LLen 2 - 1 = 3 := by simp [LLen_2]
  have h0 := splitFun_bAt_p (pL := LLen 2 - 1) (k := k) (sL := sL) p q r (m := 0) (by omega)
  have h1 := splitFun_bAt_p (pL := LLen 2 - 1) (k := k) (sL := sL) p q r (m := 1) (by omega)
  have h2 := splitFun_bAt_p (pL := LLen 2 - 1) (k := k) (sL := sL) p q r (m := 2) (by omega)
  have h3 := splitFun_bAt_q (pL := LLen 2 - 1) (k := k) (sL := sL) p q r (m := 0) (by omega)
  simp only [ep] at h3
  dsimp only [wLFn]
  have hprod : (∏ m : Fin (LLen 2 - 1), top_k (bAt ((splitFunEquiv (LLen 2 - 1) k sL).symm (p, q, r)) m.val)
        (bAt ((splitFunEquiv (LLen 2 - 1) k sL).symm (p, q, r)) (m.val + 1))) =
      top_k (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) * top_k (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) *
        top_k (p ⟨2, by omega⟩) (q 0) := by
    rw [Fintype.prod_equiv (Fin.castOrderIso ep).toEquiv
        (fun m : Fin (LLen 2 - 1) => top_k (bAt ((splitFunEquiv (LLen 2 - 1) k sL).symm (p, q, r)) m.val)
          (bAt ((splitFunEquiv (LLen 2 - 1) k sL).symm (p, q, r)) (m.val + 1)))
        (fun m : Fin 3 => top_k (bAt ((splitFunEquiv (LLen 2 - 1) k sL).symm (p, q, r)) m.val)
          (bAt ((splitFunEquiv (LLen 2 - 1) k sL).symm (p, q, r)) (m.val + 1)))
        (fun _ => rfl)]
    rw [Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [h0, h1, h2, h3]; simp [mul_assoc]
  rw [h0, h1, h2, h3, hprod]; rfl

private lemma rightFactor_eq_0 (pL k : ℕ) (p : Fin pL → Fin 4)
    (q : Fin (k + 1) → Fin 4) (r : Fin (RLen 0 - 1) → Fin 4) :
    NB4 (bAt ((splitFunEquiv pL k (RLen 0 - 1)).symm (p, q, r)) (pL + k))
        (bAt ((splitFunEquiv pL k (RLen 0 - 1)).symm (p, q, r)) (pL + k + 1))
        (bAt ((splitFunEquiv pL k (RLen 0 - 1)).symm (p, q, r)) (pL + k + 2)) *
    (∏ m : Fin (RLen 0 - 1), bot_k (bAt ((splitFunEquiv pL k (RLen 0 - 1)).symm (p, q, r)) (pL + k + m.val))
        (bAt ((splitFunEquiv pL k (RLen 0 - 1)).symm (p, q, r)) (pL + k + m.val + 1))) =
      wRFn 0 (q (Fin.last k)) r := by
  have es : RLen 0 - 1 = 2 := by simp [RLen_0]
  have hk := splitFun_bAt_q (pL := pL) (k := k) (sL := RLen 0 - 1) p q r (m := k) (le_refl _)
  have hr0 := splitFun_bAt_r (pL := pL) (k := k) (sL := RLen 0 - 1) p q r (m := 0) (by omega)
  have hr1 := splitFun_bAt_r (pL := pL) (k := k) (sL := RLen 0 - 1) p q r (m := 1) (by omega)
  rw [show pL + (k + 1) + 0 = pL + k + 1 by omega] at hr0
  rw [show pL + (k + 1) + 1 = pL + k + 2 by omega] at hr1
  dsimp only [wRFn]
  have hprod : (∏ m : Fin (RLen 0 - 1), bot_k (bAt ((splitFunEquiv pL k (RLen 0 - 1)).symm (p, q, r)) (pL + k + m.val))
        (bAt ((splitFunEquiv pL k (RLen 0 - 1)).symm (p, q, r)) (pL + k + m.val + 1))) =
      bot_k (q (Fin.last k)) (r ⟨0, by omega⟩) * bot_k (r ⟨0, by omega⟩) (r ⟨1, by omega⟩) := by
    rw [Fintype.prod_equiv (Fin.castOrderIso es).toEquiv
        (fun m : Fin (RLen 0 - 1) => bot_k (bAt ((splitFunEquiv pL k (RLen 0 - 1)).symm (p, q, r)) (pL + k + m.val))
          (bAt ((splitFunEquiv pL k (RLen 0 - 1)).symm (p, q, r)) (pL + k + m.val + 1)))
        (fun m : Fin 2 => bot_k (bAt ((splitFunEquiv pL k (RLen 0 - 1)).symm (p, q, r)) (pL + k + m.val))
          (bAt ((splitFunEquiv pL k (RLen 0 - 1)).symm (p, q, r)) (pL + k + m.val + 1)))
        (fun _ => rfl)]
    rw [Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.add_zero]
    rw [hk, hr0, hr1]; rfl
  rw [hk, hr0, hr1, hprod]; rfl

private lemma rightFactor_eq_1 (pL k : ℕ) (p : Fin pL → Fin 4)
    (q : Fin (k + 1) → Fin 4) (r : Fin (RLen 1 - 1) → Fin 4) :
    NA4 (bAt ((splitFunEquiv pL k (RLen 1 - 1)).symm (p, q, r)) (pL + k))
        (bAt ((splitFunEquiv pL k (RLen 1 - 1)).symm (p, q, r)) (pL + k + 1))
        (bAt ((splitFunEquiv pL k (RLen 1 - 1)).symm (p, q, r)) (pL + k + 2))
        (bAt ((splitFunEquiv pL k (RLen 1 - 1)).symm (p, q, r)) (pL + k + 3)) *
    (∏ m : Fin (RLen 1 - 1), bot_k (bAt ((splitFunEquiv pL k (RLen 1 - 1)).symm (p, q, r)) (pL + k + m.val))
        (bAt ((splitFunEquiv pL k (RLen 1 - 1)).symm (p, q, r)) (pL + k + m.val + 1))) =
      wRFn 1 (q (Fin.last k)) r := by
  have es : RLen 1 - 1 = 3 := by simp [RLen_1]
  have hk := splitFun_bAt_q (pL := pL) (k := k) (sL := RLen 1 - 1) p q r (m := k) (le_refl _)
  have hr0 := splitFun_bAt_r (pL := pL) (k := k) (sL := RLen 1 - 1) p q r (m := 0) (by omega)
  have hr1 := splitFun_bAt_r (pL := pL) (k := k) (sL := RLen 1 - 1) p q r (m := 1) (by omega)
  have hr2 := splitFun_bAt_r (pL := pL) (k := k) (sL := RLen 1 - 1) p q r (m := 2) (by omega)
  rw [show pL + (k + 1) + 0 = pL + k + 1 by omega] at hr0
  rw [show pL + (k + 1) + 1 = pL + k + 2 by omega] at hr1
  rw [show pL + (k + 1) + 2 = pL + k + 3 by omega] at hr2
  dsimp only [wRFn]
  have hprod : (∏ m : Fin (RLen 1 - 1), bot_k (bAt ((splitFunEquiv pL k (RLen 1 - 1)).symm (p, q, r)) (pL + k + m.val))
        (bAt ((splitFunEquiv pL k (RLen 1 - 1)).symm (p, q, r)) (pL + k + m.val + 1))) =
      bot_k (q (Fin.last k)) (r ⟨0, by omega⟩) * bot_k (r ⟨0, by omega⟩) (r ⟨1, by omega⟩) *
        bot_k (r ⟨1, by omega⟩) (r ⟨2, by omega⟩) := by
    rw [Fintype.prod_equiv (Fin.castOrderIso es).toEquiv
        (fun m : Fin (RLen 1 - 1) => bot_k (bAt ((splitFunEquiv pL k (RLen 1 - 1)).symm (p, q, r)) (pL + k + m.val))
          (bAt ((splitFunEquiv pL k (RLen 1 - 1)).symm (p, q, r)) (pL + k + m.val + 1)))
        (fun m : Fin 3 => bot_k (bAt ((splitFunEquiv pL k (RLen 1 - 1)).symm (p, q, r)) (pL + k + m.val))
          (bAt ((splitFunEquiv pL k (RLen 1 - 1)).symm (p, q, r)) (pL + k + m.val + 1)))
        (fun _ => rfl)]
    rw [Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
    rw [hk, hr0, hr1, hr2]; simp only [mul_assoc]; rfl
  rw [hk, hr0, hr1, hr2, hprod]; rfl

private lemma rightFactor_eq_2 (pL k : ℕ) (p : Fin pL → Fin 4)
    (q : Fin (k + 1) → Fin 4) (r : Fin (RLen 2 - 1) → Fin 4) :
    NA4 (3 - bAt ((splitFunEquiv pL k (RLen 2 - 1)).symm (p, q, r)) (pL + k + 3))
        (3 - bAt ((splitFunEquiv pL k (RLen 2 - 1)).symm (p, q, r)) (pL + k + 2))
        (3 - bAt ((splitFunEquiv pL k (RLen 2 - 1)).symm (p, q, r)) (pL + k + 1))
        (3 - bAt ((splitFunEquiv pL k (RLen 2 - 1)).symm (p, q, r)) (pL + k)) *
    (∏ m : Fin (RLen 2 - 1), bot_k (bAt ((splitFunEquiv pL k (RLen 2 - 1)).symm (p, q, r)) (pL + k + m.val))
        (bAt ((splitFunEquiv pL k (RLen 2 - 1)).symm (p, q, r)) (pL + k + m.val + 1))) =
      wRFn 2 (q (Fin.last k)) r := by
  have es : RLen 2 - 1 = 3 := by simp [RLen_2]
  have hk := splitFun_bAt_q (pL := pL) (k := k) (sL := RLen 2 - 1) p q r (m := k) (le_refl _)
  have hr0 := splitFun_bAt_r (pL := pL) (k := k) (sL := RLen 2 - 1) p q r (m := 0) (by omega)
  have hr1 := splitFun_bAt_r (pL := pL) (k := k) (sL := RLen 2 - 1) p q r (m := 1) (by omega)
  have hr2 := splitFun_bAt_r (pL := pL) (k := k) (sL := RLen 2 - 1) p q r (m := 2) (by omega)
  rw [show pL + (k + 1) + 0 = pL + k + 1 by omega] at hr0
  rw [show pL + (k + 1) + 1 = pL + k + 2 by omega] at hr1
  rw [show pL + (k + 1) + 2 = pL + k + 3 by omega] at hr2
  dsimp only [wRFn]
  have hprod : (∏ m : Fin (RLen 2 - 1), bot_k (bAt ((splitFunEquiv pL k (RLen 2 - 1)).symm (p, q, r)) (pL + k + m.val))
        (bAt ((splitFunEquiv pL k (RLen 2 - 1)).symm (p, q, r)) (pL + k + m.val + 1))) =
      bot_k (q (Fin.last k)) (r ⟨0, by omega⟩) * bot_k (r ⟨0, by omega⟩) (r ⟨1, by omega⟩) *
        bot_k (r ⟨1, by omega⟩) (r ⟨2, by omega⟩) := by
    rw [Fintype.prod_equiv (Fin.castOrderIso es).toEquiv
        (fun m : Fin (RLen 2 - 1) => bot_k (bAt ((splitFunEquiv pL k (RLen 2 - 1)).symm (p, q, r)) (pL + k + m.val))
          (bAt ((splitFunEquiv pL k (RLen 2 - 1)).symm (p, q, r)) (pL + k + m.val + 1)))
        (fun m : Fin 3 => bot_k (bAt ((splitFunEquiv pL k (RLen 2 - 1)).symm (p, q, r)) (pL + k + m.val))
          (bAt ((splitFunEquiv pL k (RLen 2 - 1)).symm (p, q, r)) (pL + k + m.val + 1)))
        (fun _ => rfl)]
    rw [Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
    rw [hk, hr0, hr1, hr2]; simp only [mul_assoc]; rfl
  rw [hk, hr0, hr1, hr2, hprod]; rfl

set_option maxHeartbeats 800000 in
private lemma sum_chainBeltWeight_ge8 (tL tR : Fin 3) (k : ℕ) :
    (∑ b : Fin (LLen tL - 1 + (k + 1) + (RLen tR - 1)) → Fin 4,
      chainBeltWeight tL tR (LLen tL - 1 + (k + 1) + (RLen tR - 1)) (LLen tL - 1 + k) (LLen tL) b) =
      4 * ELeft tL * ERight tR * 10 ^ k := by
  let pL := LLen tL - 1
  let sL := RLen tR - 1
  have hLL_val : LLen tL = pL + 1 := by
    rcases fin3_cases tL with rfl | rfl | rfl <;> simp [pL, LLen_0, LLen_1, LLen_2]
  have hRL_val : RLen tR = sL + 1 := by
    rcases fin3_cases tR with rfl | rfl | rfl <;> simp [sL, RLen_0, RLen_1, RLen_2]
  have hnB_eq : pL + (k + 1) + sL - LLen tL = k + sL := by omega
  change (∑ b : Fin (pL + (k + 1) + sL) → Fin 4,
      chainBeltWeight tL tR (pL + (k + 1) + sL) (pL + k) (LLen tL) b) = _
  rw [Fintype.sum_equiv (splitFunEquiv pL k sL)
      (fun b => chainBeltWeight tL tR (pL + (k + 1) + sL) (pL + k) (LLen tL) b)
      (fun pqr => chainBeltWeight tL tR (pL + (k + 1) + sL) (pL + k) (LLen tL) ((splitFunEquiv pL k sL).symm pqr))
      (fun b => by simp)]
  simp only [Fintype.sum_prod_type]
  have hmid : ∀ (p : Fin pL → Fin 4) (q : Fin (k + 1) → Fin 4) (r : Fin sL → Fin 4),
      (∏ m : Fin (pL + k), top_k (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) m.val)
          (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (m.val + 1))) *
      (∏ m : Fin (pL + (k + 1) + sL - LLen tL),
          bot_k (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (LLen tL + m.val - 1))
            (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (LLen tL + m.val))) =
        (∏ m : Fin pL, top_k (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) m.val)
            (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (m.val + 1))) *
        (∏ i : Fin k, M_mat (q i.castSucc) (q i.succ)) *
        (∏ m : Fin sL, bot_k (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (pL + k + m.val))
            (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (pL + k + m.val + 1))) := by
    intro p q r
    rw [Fin.prod_univ_add]
    have hbot : (∏ m : Fin (pL + (k + 1) + sL - LLen tL),
          bot_k (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (LLen tL + m.val - 1))
            (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (LLen tL + m.val))) =
        (∏ m : Fin k, bot_k (q m.castSucc) (q m.succ)) *
        (∏ m : Fin sL, bot_k (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (pL + k + m.val))
            (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (pL + k + m.val + 1))) := by
      let e : Fin (pL + (k + 1) + sL - LLen tL) ≃ Fin (k + sL) :=
        (Fin.castOrderIso hnB_eq).toEquiv
      rw [Fintype.prod_equiv e
          (fun m => bot_k (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (LLen tL + m.val - 1))
            (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (LLen tL + m.val)))
          (fun m => bot_k (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (pL + m.val))
            (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (pL + m.val + 1)))
          (fun m => by
            have hev : (e m).val = m.val := rfl
            have e1 : LLen tL + m.val - 1 = pL + (e m).val := by omega
            have e2 : LLen tL + m.val = pL + (e m).val + 1 := by omega
            rw [e1, e2])]
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun m _ => ?_
        have hm_le : m.val ≤ k := by have := m.isLt; omega
        have hm1_le : m.val + 1 ≤ k := by have := m.isLt; omega
        simp only [Fin.val_castAdd]
        rw [splitFun_bAt_q p q r hm_le,
            show pL + m.val + 1 = pL + (m.val + 1) by omega,
            splitFun_bAt_q p q r hm1_le]
        rfl
      · refine Finset.prod_congr rfl fun m _ => ?_
        simp only [Fin.val_natAdd, add_assoc]
    have htop_mid : (∏ m : Fin k, top_k (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (Fin.natAdd pL m).val)
          (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) ((Fin.natAdd pL m).val + 1))) =
        ∏ m : Fin k, top_k (q m.castSucc) (q m.succ) := by
      refine Finset.prod_congr rfl fun m _ => ?_
      have hm_le : m.val ≤ k := by have := m.isLt; omega
      have hm1_le : m.val + 1 ≤ k := by have := m.isLt; omega
      simp only [Fin.val_natAdd]
      rw [splitFun_bAt_q p q r hm_le,
          show pL + m.val + 1 = pL + (m.val + 1) by omega,
          splitFun_bAt_q p q r hm1_le]
      rfl
    have htop_pre : (∏ m : Fin pL, top_k (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (Fin.castAdd k m).val)
          (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) ((Fin.castAdd k m).val + 1))) =
        ∏ m : Fin pL, top_k (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) m.val)
          (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (m.val + 1)) := by
      refine Finset.prod_congr rfl fun m _ => by simp
    rw [hbot, htop_mid, htop_pre]
    have hM : (∏ m : Fin k, top_k (q m.castSucc) (q m.succ)) *
        (∏ m : Fin k, bot_k (q m.castSucc) (q m.succ)) =
        ∏ i : Fin k, M_mat (q i.castSucc) (q i.succ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => top_k_mul_bot_k_eq_M _ _
    calc _ = (∏ m : Fin pL, top_k (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) m.val)
                (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (m.val + 1))) *
             ((∏ m : Fin k, top_k (q m.castSucc) (q m.succ)) *
              (∏ m : Fin k, bot_k (q m.castSucc) (q m.succ))) *
             (∏ m : Fin sL, bot_k (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (pL + k + m.val))
                (bAt ((splitFunEquiv pL k sL).symm (p, q, r)) (pL + k + m.val + 1))) := by ring
      _ = _ := by rw [hM]

  have hwt : ∀ p q r,
      chainBeltWeight tL tR (pL + (k + 1) + sL) (pL + k) (LLen tL) ((splitFunEquiv pL k sL).symm (p, q, r)) =
        wLFn tL p (q 0) * (∏ i : Fin k, M_mat (q i.castSucc) (q i.succ)) * wRFn tR (q (Fin.last k)) r := by
    intro p q r
    dsimp only [chainBeltWeight]
    rw [mul_assoc _ (∏ m : Fin (pL + k), _) _, hmid p q r]
    have hassoc : ∀ a b c d e : ℕ, (a * b) * ((c * d) * e) = (a * c) * d * (b * e) :=
      fun _ _ _ _ _ => by ring
    rw [hassoc]
    congr 1
    · congr 1
      rcases fin3_cases tL with h_tL | h_tL | h_tL <;> subst h_tL
      · exact leftFactor_eq_0 k sL p q r
      · exact leftFactor_eq_1 k sL p q r
      · exact leftFactor_eq_2 k sL p q r
    · rcases fin3_cases tR with h_tR | h_tR | h_tR <;> subst h_tR
      · exact rightFactor_eq_0 pL k p q r
      · exact rightFactor_eq_1 pL k p q r
      · exact rightFactor_eq_2 pL k p q r
  have hEL : ∀ q0 : Fin 4, (∑ p : Fin pL → Fin 4, wLFn tL p q0) = ELeft tL := fun q0 => by
    rcases fin3_cases tL with rfl | rfl | rfl
    · have e : pL = 2 := by simp [pL, LLen_0]
      rw [Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => Fin 4) (Fin.castOrderIso e).toEquiv)
          (fun p => wLFn 0 p q0)
          (fun p => NB4 (3 - p 0) (3 - p 1) (3 - q0) * (top_k (p 0) (p 1) * top_k (p 1) q0)) (fun p => by
        dsimp [wLFn]; rfl)]
      rw [sum_fin2_fun (fun b0 b1 => NB4 (3 - b0) (3 - b1) (3 - q0) * (top_k b0 b1 * top_k b1 q0))]
      rw [show ELeft 0 = 158 by decide]
      simp only [← mul_assoc]
      exact EB_left_eq q0
    · have e : pL = 3 := by simp [pL, LLen_1]
      rw [Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => Fin 4) (Fin.castOrderIso e).toEquiv)
          (fun p => wLFn 1 p q0)
          (fun p => NA4 (3 - p 0) (3 - p 1) (3 - p 2) (3 - q0) *
            (top_k (p 0) (p 1) * top_k (p 1) (p 2) * top_k (p 2) q0)) (fun p => by
        dsimp [wLFn]; rfl)]
      rw [sum_fin3_fun (fun b0 b1 b2 => NA4 (3 - b0) (3 - b1) (3 - b2) (3 - q0) *
        (top_k b0 b1 * top_k b1 b2 * top_k b2 q0))]
      rw [show ELeft 1 = 2582 by decide]
      simp only [← mul_assoc]
      exact EA1_left_eq q0
    · have e : pL = 3 := by simp [pL, LLen_2]
      rw [Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => Fin 4) (Fin.castOrderIso e).toEquiv)
          (fun p => wLFn 2 p q0)
          (fun p => NA4 q0 (p 2) (p 1) (p 0) *
            (top_k (p 0) (p 1) * top_k (p 1) (p 2) * top_k (p 2) q0)) (fun p => by
        dsimp [wLFn]; rfl)]
      rw [sum_fin3_fun (fun b0 b1 b2 => NA4 q0 b2 b1 b0 *
        (top_k b0 b1 * top_k b1 b2 * top_k b2 q0))]
      rw [show ELeft 2 = 2582 by decide]
      simp only [← mul_assoc]
      exact EA2_left_eq q0
  have hER : ∀ qk : Fin 4, (∑ r : Fin sL → Fin 4, wRFn tR qk r) = ERight tR := fun qk => by
    rcases fin3_cases tR with rfl | rfl | rfl
    · have e : sL = 2 := by simp [sL, RLen_0]
      rw [Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => Fin 4) (Fin.castOrderIso e).toEquiv)
          (fun r => wRFn 0 qk r)
          (fun r => NB4 qk (r 0) (r 1) * (bot_k qk (r 0) * bot_k (r 0) (r 1))) (fun r => by
        dsimp [wRFn]; rfl)]
      rw [sum_fin2_fun (fun b0 b1 => NB4 qk b0 b1 * (bot_k qk b0 * bot_k b0 b1))]
      rw [show ERight 0 = 158 by decide]
      simp only [← mul_assoc]
      exact EB_right_eq qk
    · have e : sL = 3 := by simp [sL, RLen_1]
      rw [Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => Fin 4) (Fin.castOrderIso e).toEquiv)
          (fun r => wRFn 1 qk r)
          (fun r => NA4 qk (r 0) (r 1) (r 2) *
            (bot_k qk (r 0) * bot_k (r 0) (r 1) * bot_k (r 1) (r 2))) (fun r => by
        dsimp [wRFn]; rfl)]
      rw [sum_fin3_fun (fun b0 b1 b2 => NA4 qk b0 b1 b2 *
        (bot_k qk b0 * bot_k b0 b1 * bot_k b1 b2))]
      rw [show ERight 1 = 2582 by decide]
      simp only [← mul_assoc]
      exact EA1_right_eq qk
    · have e : sL = 3 := by simp [sL, RLen_2]
      rw [Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => Fin 4) (Fin.castOrderIso e).toEquiv)
          (fun r => wRFn 2 qk r)
          (fun r => NA4 (3 - r 2) (3 - r 1) (3 - r 0) (3 - qk) *
            (bot_k qk (r 0) * bot_k (r 0) (r 1) * bot_k (r 1) (r 2))) (fun r => by
        dsimp [wRFn]; rfl)]
      rw [sum_fin3_fun (fun b0 b1 b2 => NA4 (3 - b2) (3 - b1) (3 - b0) (3 - qk) *
        (bot_k qk b0 * bot_k b0 b1 * bot_k b1 b2))]
      rw [show ERight 2 = 2582 by decide]
      simp only [← mul_assoc]
      exact EA2_right_eq qk
  simp_rw [hwt]
  have hreord :
      (∑ p : Fin pL → Fin 4, ∑ q : Fin (k + 1) → Fin 4, ∑ r : Fin sL → Fin 4,
        wLFn tL p (q 0) * (∏ i : Fin k, M_mat (q i.castSucc) (q i.succ)) * wRFn tR (q (Fin.last k)) r) =
      ∑ q : Fin (k + 1) → Fin 4,
        (∑ p : Fin pL → Fin 4, wLFn tL p (q 0)) * (∏ i : Fin k, M_mat (q i.castSucc) (q i.succ)) *
        (∑ r : Fin sL → Fin 4, wRFn tR (q (Fin.last k)) r) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hreord]
  simp_rw [hEL, hER]
  have hfactor :
      (∑ q : Fin (k + 1) → Fin 4, ELeft tL * (∏ i : Fin k, M_mat (q i.castSucc) (q i.succ)) * ERight tR) =
      (ELeft tL * ERight tR) * ∑ q : Fin (k + 1) → Fin 4, ∏ i : Fin k, M_mat (q i.castSucc) (q i.succ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hfactor, sum_M_chain]
  ring

private lemma chainBeltWeight_congr {tL tR : Fin 3} {nB1 nB2 rO1 rO2 L : ℕ}
    (hn : nB1 = nB2) (hr : rO1 = rO2) (b : Fin nB2 → Fin 4) :
    chainBeltWeight tL tR nB1 rO1 L (fun i => b ⟨i.val, by omega⟩) =
      chainBeltWeight tL tR nB2 rO2 L b := by
  subst hn; subst hr; rfl

lemma ADData_card_ge8 {R C : ℕ} (hR : 7 ≤ R) (hC : R + 8 ≤ C) (tL : Fin 3) :
    Fintype.card (ADData R C tL) =
      w (LStart R tL) * w (dROf R (tROf R C tL)) *
        (4 * ELeft tL * ERight (tROf R C tL) * 10 ^ (rOff R C tL - (LLen tL - 1))) := by
  have hRC : R ≤ C := by omega
  have hba := blk_arith hR hRC tL
  have hLL_le : LLen tL - 1 ≤ rOff R C tL := by
    have hRS := hba.2.2.2.2.2.2.2.1
    generalize ht : tROf R C tL = tR at hRS
    rcases fin3_cases tL with rfl | rfl | rfl <;> rcases fin3_cases tR with rfl | rfl | rfl <;>
      simp only [LStart, RStart, LLen_0, LLen_1, LLen_2, fin3_val_0, fin3_val_1, fin3_val_2] at hRS ⊢ <;>
      omega
  have hLL1 : 1 ≤ LLen tL := by
    rcases fin3_cases tL with rfl | rfl | rfl <;> simp [LLen_0, LLen_1, LLen_2]
  rw [ADData_card hR hRC tL]
  congr 1
  have hsub_eq :
      (∑ bc : ValidChain (nBlks R C tL),
        chainBeltWeight tL (tROf R C tL) (nBlks R C tL) (rOff R C tL) (LLen tL) bc.1) =
      ∑ b : Fin (nBlks R C tL) → Fin 4,
        chainBeltWeight tL (tROf R C tL) (nBlks R C tL) (rOff R C tL) (LLen tL) b := by
    rw [sum_subtype_ite]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hgood
    · rfl
    · exact (chainBeltWeight_eq_zero_of_invalid hLL_le hLL1 b hgood).symm
  rw [hsub_eq]
  let k := rOff R C tL - (LLen tL - 1)
  have hrO_eq : rOff R C tL = LLen tL - 1 + k := by omega
  have hnB_eq : nBlks R C tL = LLen tL - 1 + (k + 1) + (RLen (tROf R C tL) - 1) := by
    have hrn := hba.2.2.2.2.2.2.1
    have hRLg : 1 ≤ RLen (tROf R C tL) := by
      rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] <;> simp [RLen_0, RLen_1, RLen_2]
    omega
  let e : (Fin (nBlks R C tL) → Fin 4) ≃
      (Fin (LLen tL - 1 + (k + 1) + (RLen (tROf R C tL) - 1)) → Fin 4) :=
    { toFun := fun b i => b ⟨i.val, by omega⟩
      invFun := fun b i => b ⟨i.val, by omega⟩
      left_inv := fun _ => funext fun _ => rfl
      right_inv := fun _ => funext fun _ => rfl }
  rw [Fintype.sum_equiv e
      (fun b => chainBeltWeight tL (tROf R C tL) (nBlks R C tL) (rOff R C tL) (LLen tL) b)
      (fun b => chainBeltWeight tL (tROf R C tL) (LLen tL - 1 + (k + 1) + (RLen (tROf R C tL) - 1))
        (LLen tL - 1 + k) (LLen tL) b)
      (fun b => chainBeltWeight_congr hnB_eq hrO_eq (e b))]
  exact sum_chainBeltWeight_ge8 tL (tROf R C tL) k

private lemma allValidChains_one :
    allValidChains 1 = [0, 1, 2, 3].map (fun c => [c]) := rfl

private lemma allValidChains_succ_succ (n : ℕ) :
    allValidChains (n + 2) = (allValidChains (n + 1)).flatMap fun seq =>
      match seq.getLast? with
      | none => []
      | some last => ([0, 1, 2, 3].filter (· ≠ last)).map (fun c => seq ++ [c]) := rfl

private lemma mem_fin4_list (x : Fin 4) : x ∈ ([0, 1, 2, 3] : List (Fin 4)) := by
  fin_cases x <;> decide

private lemma mem_allValidChains_iff (n : ℕ) (l : List (Fin 4)) :
    l ∈ allValidChains n ↔ l.length = n ∧ ∀ i, (hi : i + 1 < l.length) → l[i] ≠ l[i + 1] := by
  induction n generalizing l with
  | zero =>
    simp only [allValidChains, List.mem_singleton]
    exact ⟨by rintro rfl; simp, fun ⟨hl, _⟩ => List.eq_nil_of_length_eq_zero hl⟩
  | succ n ih =>
    cases n with
    | zero =>
      rw [allValidChains_one]
      simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨c, _, rfl⟩
        exact ⟨rfl, fun i hi => by simp at hi⟩
      · rintro ⟨hl, _⟩
        rcases List.length_eq_one_iff.mp hl with ⟨c, rfl⟩
        refine ⟨c, ?_, rfl⟩
        fin_cases c <;> simp
    | succ n =>
      rw [allValidChains_succ_succ]
      simp only [List.mem_flatMap]
      constructor
      · rintro ⟨s, hs, hl⟩
        obtain ⟨hsl, hsn⟩ := (ih s).mp hs
        cases hlast : s.getLast? with
        | none => simp [hlast] at hl
        | some last =>
          simp only [hlast, List.mem_map, List.mem_filter, decide_eq_true_eq] at hl
          rcases hl with ⟨c, ⟨_, hne⟩, rfl⟩
          obtain ⟨hnn, heq⟩ := List.getLast?_eq_some_iff.mp hlast
          have hlast_eq : s[s.length - 1]'(by omega) = last := by
            subst heq; simp
          refine ⟨by simp [hsl], fun i hi => ?_⟩
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hi1 : i + 1 < s.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
            exact hsn i hi1
          · have hi_eq : i = s.length - 1 := by omega
            subst hi_eq
            have he1 : (s ++ [c])[s.length - 1]'(by simp [hsl]) = s[s.length - 1]'(by omega) :=
              List.getElem_append_left (by omega)
            have he2 : (s ++ [c])[s.length - 1 + 1]'(by simp [hsl]) = c := by
              have hlen : s.length - 1 + 1 = s.length := by omega
              simp [hlen]
            rw [he1, he2, hlast_eq]
            exact hne.symm
      · rintro ⟨hl, hln⟩
        let s := l.take (n + 1)
        have hsl : s.length = n + 1 := by simp [s, hl]
        have hs_mem : s ∈ allValidChains (n + 1) := (ih s).mpr ⟨hsl, fun i hi => by
          have hi' : i + 1 < l.length := by omega
          simpa [s, List.getElem_take] using hln i hi'⟩
        refine ⟨s, hs_mem, ?_⟩
        let c := l[n + 1]'(by omega)
        have htake : l = s ++ [c] := by
          apply List.ext_getElem (by simp [s, hl])
          intro i hi1 hi2
          by_cases hlt : i < n + 1
          · dsimp only [s]
            rw [List.getElem_append_left (by simp [hl]; omega), List.getElem_take]
          · have hi_eq : i = n + 1 := by omega
            subst hi_eq
            simp [s, c, hsl]
        have hlast_eq : s.getLast? = some (l[n]'(by omega)) := by
          rw [List.getLast?_eq_some_iff]
          refine ⟨l.take n, ?_⟩
          apply List.ext_getElem (by simp [hsl, hl])
          intro i hi1 hi2
          by_cases hlt : i < n
          · rw [List.getElem_append_left (by simp [hl]; omega)]
            simp only [s, List.getElem_take]
          · have hi_eq : i = n := by omega
            subst hi_eq
            simp [s, List.getElem_take, hl]
        rw [hlast_eq]
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
        refine ⟨c, ⟨mem_fin4_list c, (hln n (by omega)).symm⟩, htake.symm⟩

private lemma allValidChains_nodup (n : ℕ) : (allValidChains n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      rw [allValidChains_succ_succ]
      rw [List.nodup_flatMap]
      constructor
      · intro s _
        cases hlast : s.getLast? with
        | none => simp
        | some last =>
          refine List.Nodup.map (fun a b h => by simpa using h) ?_
          exact List.Nodup.filter _ (by decide)
      · refine ih.pairwise_of_forall_ne fun s1 hs1 s2 hs2 hne => ?_
        change List.Disjoint _ _
        rw [List.disjoint_iff_ne]
        intro l1 hl1 l2 hl2 heq
        subst heq
        have hsl1 : s1.length = n + 1 := ((mem_allValidChains_iff (n + 1) s1).mp hs1).1
        have hsl2 : s2.length = n + 1 := ((mem_allValidChains_iff (n + 1) s2).mp hs2).1
        cases h1 : s1.getLast? <;> simp [h1] at hl1
        cases h2 : s2.getLast? <;> simp [h2] at hl2
        rcases hl1 with ⟨c1, _, rfl⟩
        rcases hl2 with ⟨c2, _, heq'⟩
        apply hne
        have htake := congrArg (List.take (n + 1)) heq'
        simpa [hsl1, hsl2] using htake.symm

private lemma foldl_add_eq {α : Type*} (xs : List α) (f : α → ℕ) (acc : ℕ) :
    xs.foldl (fun a x => a + f x) acc = acc + (xs.map f).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, Nat.add_assoc]

private lemma foldl_mul_range (n : ℕ) (f : ℕ → ℕ) (acc : ℕ) :
    (List.range n).foldl (fun a t => a * f t) acc = acc * ∏ i : Fin n, f i.val := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        Fin.prod_univ_castSucc]
    simp [Nat.mul_assoc]

private lemma sum_toFinset_of_nodup {α : Type*} [DecidableEq α] (xs : List α)
    (h : xs.Nodup) (f : α → ℕ) :
    (∑ x ∈ xs.toFinset, f x) = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp h with ⟨hx, hxs⟩
    simp only [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hx),
      List.map_cons, List.sum_cons, ih hxs]

set_option maxHeartbeats 800000 in
lemma ADData_card_le7 {R C : ℕ} (hR : 7 ≤ R) (hRC : R ≤ C) (hC7 : C ≤ R + 7) (tL : Fin 3) :
    Fintype.card (ADData R C tL) =
      w (LStart R tL) * w (dROf R (tROf R C tL)) * beltSumExact tL (C - R) := by
  classical
  have hba := blk_arith hR hRC tL
  rw [ADData_card hR hRC tL]
  congr 1
  let s := C - R
  have hs7 : s ≤ 7 := by omega
  have hsub :
      (∑ bc : ValidChain (nBlks R C tL),
        chainBeltWeight tL (tROf R C tL) (nBlks R C tL) (rOff R C tL) (LLen tL) bc.1) =
      beltSumExact tL s := by
    let eList : ValidChain (nBlks R C tL) ≃ { l : List (Fin 4) // l ∈ allValidChains (nBlks R C tL) } :=
      { toFun := fun bc => ⟨List.ofFn bc.1, (mem_allValidChains_iff _ _).mpr
          ⟨by simp, fun i hi => by
            simp only [List.length_ofFn] at hi
            simpa [List.getElem_ofFn] using bc.2 i hi⟩⟩
        invFun := fun l =>
          let hl := ((mem_allValidChains_iff _ _).mp l.2).1
          ⟨fun i => l.1[i.val]'(by omega), fun m hm => by
            have := ((mem_allValidChains_iff _ _).mp l.2).2 m (by omega)
            exact this⟩
        left_inv := fun bc => Subtype.ext (funext fun i => by simp)
        right_inv := fun l => Subtype.ext (List.ext_getElem (by
          simp [((mem_allValidChains_iff _ _).mp l.2).1]) (fun i h1 h2 => by simp)) }
    have hwt : ∀ l : { l : List (Fin 4) // l ∈ allValidChains (nBlks R C tL) },
        chainBeltWeight tL (tROf R C tL) (nBlks R C tL) (rOff R C tL) (LLen tL) (eList.symm l).1 =
          chainWeight tL (tROf R C tL) (rOff R C tL) (LLen tL) l.1 := by
      intro ⟨l, hl⟩
      obtain ⟨hll, _⟩ := (mem_allValidChains_iff _ _).mp hl
      have hn3 : 3 ≤ nBlks R C tL := nBlks_ge3 hR hRC tL
      have hLL_le : LLen tL ≤ nBlks R C tL := hba.2.2.2.2.2.1
      have hrO_eq : rOff R C tL + RLen (tROf R C tL) = nBlks R C tL := hba.2.2.2.2.2.2.1
      have hfun : (eList.symm ⟨l, hl⟩).1 = fun i : Fin (nBlks R C tL) => l[i.val]'(by omega) := rfl
      rw [hfun]
      dsimp only [chainBeltWeight, chainWeight, leftWeight, rightWeight]
      have hget : ∀ m (hm : m < nBlks R C tL), bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) m = l[m]'(by omega) :=
        fun m hm => by simp [bAt, hm]
      have hL :
          (match tL with
            | 0 => NB4 (3 - bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) 0)
                       (3 - bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) 1)
                       (3 - bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) 2)
            | 1 => NA4 (3 - bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) 0)
                       (3 - bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) 1)
                       (3 - bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) 2)
                       (3 - bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) 3)
            | 2 => NA4 (bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) 3)
                       (bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) 2)
                       (bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) 1)
                       (bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) 0)) =
          leftWeight tL l := by
        rcases fin3_cases tL with rfl | rfl | rfl
        · rw [LLen_0] at hLL_le
          rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, xs⟩⟩⟩ <;> (try (simp at hll; omega))
          simp only [leftWeight, hget 0 (by omega), hget 1 (by omega), hget 2 (by omega)]; rfl
        · rw [LLen_1] at hLL_le
          rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, xs⟩⟩⟩⟩ <;> (try (simp at hll; omega))
          simp only [leftWeight, hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]; rfl
        · rw [LLen_2] at hLL_le
          rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, xs⟩⟩⟩⟩ <;> (try (simp at hll; omega))
          simp only [leftWeight, hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]; rfl
      have hR_side :
          (match tROf R C tL with
            | 0 => NB4 (bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) (rOff R C tL))
                       (bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) (rOff R C tL + 1))
                       (bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) (rOff R C tL + 2))
            | 1 => NA4 (bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) (rOff R C tL))
                       (bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) (rOff R C tL + 1))
                       (bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) (rOff R C tL + 2))
                       (bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) (rOff R C tL + 3))
            | 2 => NA4 (3 - bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) (rOff R C tL + 3))
                       (3 - bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) (rOff R C tL + 2))
                       (3 - bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) (rOff R C tL + 1))
                       (3 - bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) (rOff R C tL))) =
          rightWeight (tROf R C tL) (l.drop (rOff R C tL)) := by
        rcases fin3_cases (tROf R C tL) with ht | ht | ht
        · rw [ht, RLen_0] at hrO_eq
          have hdl : (l.drop (rOff R C tL)).length = 3 := by simp [hll]; omega
          rcases hm : l.drop (rOff R C tL) with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, xs⟩⟩⟩⟩
          · simp [hm] at hdl
          · simp [hm] at hdl
          · simp [hm] at hdl
          · have e0 : l[rOff R C tL]'(by omega) = a0 := by
              have hd : l[rOff R C tL]'(by omega) = (l.drop (rOff R C tL))[0]'(by omega) := by
                rw [List.getElem_drop]; simp
              rw [hd]; simp only [hm]; rfl
            have e1 : l[rOff R C tL + 1]'(by omega) = a1 := by
              have hd : l[rOff R C tL + 1]'(by omega) = (l.drop (rOff R C tL))[1]'(by omega) := by
                rw [List.getElem_drop]
              rw [hd]; simp only [hm]; rfl
            have e2 : l[rOff R C tL + 2]'(by omega) = a2 := by
              have hd : l[rOff R C tL + 2]'(by omega) = (l.drop (rOff R C tL))[2]'(by omega) := by
                rw [List.getElem_drop]
              rw [hd]; simp only [hm]; rfl
            simp [ht, rightWeight, bAt, (by omega : rOff R C tL < nBlks R C tL),
              (by omega : rOff R C tL + 1 < nBlks R C tL), (by omega : rOff R C tL + 2 < nBlks R C tL), e0, e1, e2]
          · simp [hm] at hdl
        · rw [ht, RLen_1] at hrO_eq
          have hdl : (l.drop (rOff R C tL)).length = 4 := by simp [hll]; omega
          rcases hm : l.drop (rOff R C tL) with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, xs⟩⟩⟩⟩⟩
          · simp [hm] at hdl
          · simp [hm] at hdl
          · simp [hm] at hdl
          · simp [hm] at hdl
          · have e0 : l[rOff R C tL]'(by omega) = a0 := by
              have hd : l[rOff R C tL]'(by omega) = (l.drop (rOff R C tL))[0]'(by omega) := by
                rw [List.getElem_drop]; simp
              rw [hd]; simp only [hm]; rfl
            have e1 : l[rOff R C tL + 1]'(by omega) = a1 := by
              have hd : l[rOff R C tL + 1]'(by omega) = (l.drop (rOff R C tL))[1]'(by omega) := by
                rw [List.getElem_drop]
              rw [hd]; simp only [hm]; rfl
            have e2 : l[rOff R C tL + 2]'(by omega) = a2 := by
              have hd : l[rOff R C tL + 2]'(by omega) = (l.drop (rOff R C tL))[2]'(by omega) := by
                rw [List.getElem_drop]
              rw [hd]; simp only [hm]; rfl
            have e3 : l[rOff R C tL + 3]'(by omega) = a3 := by
              have hd : l[rOff R C tL + 3]'(by omega) = (l.drop (rOff R C tL))[3]'(by omega) := by
                rw [List.getElem_drop]
              rw [hd]; simp only [hm]; rfl
            simp [ht, rightWeight, bAt, (by omega : rOff R C tL < nBlks R C tL),
              (by omega : rOff R C tL + 1 < nBlks R C tL), (by omega : rOff R C tL + 2 < nBlks R C tL),
              (by omega : rOff R C tL + 3 < nBlks R C tL), e0, e1, e2, e3]
          · simp [hm] at hdl
        · rw [ht, RLen_2] at hrO_eq
          have hdl : (l.drop (rOff R C tL)).length = 4 := by simp [hll]; omega
          rcases hm : l.drop (rOff R C tL) with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, xs⟩⟩⟩⟩⟩
          · simp [hm] at hdl
          · simp [hm] at hdl
          · simp [hm] at hdl
          · simp [hm] at hdl
          · have e0 : l[rOff R C tL]'(by omega) = a0 := by
              have hd : l[rOff R C tL]'(by omega) = (l.drop (rOff R C tL))[0]'(by omega) := by
                rw [List.getElem_drop]; simp
              rw [hd]; simp only [hm]; rfl
            have e1 : l[rOff R C tL + 1]'(by omega) = a1 := by
              have hd : l[rOff R C tL + 1]'(by omega) = (l.drop (rOff R C tL))[1]'(by omega) := by
                rw [List.getElem_drop]
              rw [hd]; simp only [hm]; rfl
            have e2 : l[rOff R C tL + 2]'(by omega) = a2 := by
              have hd : l[rOff R C tL + 2]'(by omega) = (l.drop (rOff R C tL))[2]'(by omega) := by
                rw [List.getElem_drop]
              rw [hd]; simp only [hm]; rfl
            have e3 : l[rOff R C tL + 3]'(by omega) = a3 := by
              have hd : l[rOff R C tL + 3]'(by omega) = (l.drop (rOff R C tL))[3]'(by omega) := by
                rw [List.getElem_drop]
              rw [hd]; simp only [hm]; rfl
            simp [ht, rightWeight, bAt, (by omega : rOff R C tL < nBlks R C tL),
              (by omega : rOff R C tL + 1 < nBlks R C tL), (by omega : rOff R C tL + 2 < nBlks R C tL),
              (by omega : rOff R C tL + 3 < nBlks R C tL), e0, e1, e2, e3]
          · simp [hm] at hdl
      have htop : (∏ m : Fin (rOff R C tL), top_k (bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) m.val)
            (bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) (m.val + 1))) =
          (List.range (rOff R C tL)).foldl (fun acc t => acc * match l[t]?, l[t + 1]? with
            | some a, some b => top_k a b
            | _, _ => 0) 1 := by
        rw [foldl_mul_range, one_mul]
        refine Finset.prod_congr rfl fun m _ => ?_
        have hm0 : m.val < nBlks R C tL := by have := m.isLt; omega
        have hm1 : m.val + 1 < nBlks R C tL := by
          have := m.isLt
          have hRLg : 1 ≤ RLen (tROf R C tL) := by
            rcases fin3_cases (tROf R C tL) with ht | ht | ht <;> rw [ht] <;> simp [RLen_0, RLen_1, RLen_2]
          omega
        simp [bAt, hm0, hm1, hll]
      have hbot : (∏ m : Fin (nBlks R C tL - LLen tL),
            bot_k (bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) (LLen tL + m.val - 1))
              (bAt (fun i : Fin (nBlks R C tL) => l[i.val]'(by omega)) (LLen tL + m.val))) =
          (List.range (l.length - LLen tL)).foldl (fun acc dt => acc * match l[LLen tL - 1 + dt]?, l[LLen tL + dt]? with
            | some a, some b => bot_k a b
            | _, _ => 0) 1 := by
        have hrng : l.length - LLen tL = nBlks R C tL - LLen tL := by omega
        rw [hrng, foldl_mul_range, one_mul]
        refine Finset.prod_congr rfl fun m _ => ?_
        have hm1 : LLen tL + m.val < nBlks R C tL := by have := m.isLt; omega
        have hLLg : 1 ≤ LLen tL := by
          rcases fin3_cases tL with h_t | h_t | h_t <;> simp [h_t, LLen_0, LLen_1, LLen_2]
        have e1 : LLen tL - 1 + m.val = LLen tL + m.val - 1 := by omega
        have hm0' : LLen tL + m.val - 1 < nBlks R C tL := by omega
        have hl0' : LLen tL + m.val - 1 < l.length := by omega
        have hl1 : LLen tL + m.val < l.length := by omega
        simp only [bAt, hm1, hm0', dif_pos, e1, List.getElem?_eq_getElem hl0', List.getElem?_eq_getElem hl1]
      dsimp only [leftWeight] at hL
      dsimp only [rightWeight] at hR_side
      rw [hL, hR_side, htop, hbot]
    rw [Fintype.sum_equiv eList
        (fun bc => chainBeltWeight tL (tROf R C tL) (nBlks R C tL) (rOff R C tL) (LLen tL) bc.1)
        (fun l => chainWeight tL (tROf R C tL) (rOff R C tL) (LLen tL) l.1)
        (fun bc => by
          have h := hwt (eList bc)
          rwa [Equiv.symm_apply_apply] at h)]
    have hfold :
        (∑ l : { l : List (Fin 4) // l ∈ allValidChains (nBlks R C tL) },
          chainWeight tL (tROf R C tL) (rOff R C tL) (LLen tL) l.1) =
        (allValidChains (nBlks R C tL)).foldl (fun acc seq => acc + chainWeight tL (tROf R C tL) (rOff R C tL) (LLen tL) seq) 0 := by
      rw [foldl_add_eq, zero_add, ← sum_toFinset_of_nodup _ (allValidChains_nodup (nBlks R C tL))]
      rw [← Finset.sum_attach (allValidChains (nBlks R C tL)).toFinset
        (chainWeight tL (tROf R C tL) (rOff R C tL) (LLen tL))]
      refine Finset.sum_bij (fun x _ => ⟨x.1, List.mem_toFinset.mpr x.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun y _ => ⟨⟨y.1, List.mem_toFinset.mp y.2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hfold]
    have hparams :
        (⟨(tL.val + s) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = tROf R C tL ∧
        ((max ((-5 - tL.val : ℤ) + 3 * (((if tL.val = 0 then 3 else 4) : ℕ) - 1))
              (((s : ℤ) - 5 - ((tL.val + s) % 3 : ℕ)) + 3 * (((if (tL.val + s) % 3 = 0 then 3 else 4) : ℕ) - 1)) -
            (-5 - tL.val)) / 3).toNat + 1 = nBlks R C tL ∧
        (((s : ℤ) - 5 - ((tL.val + s) % 3 : ℕ) - (-5 - tL.val)) / 3).toNat = rOff R C tL := by
      have htR_eq : tROf R C tL = ⟨(tL.val + s) % 3, Nat.mod_lt _ (by decide)⟩ := rfl
      have hrOff_eq : rOff R C tL = (s + tL.val - (tROf R C tL).val) / 3 := by
        dsimp only [rOff]; congr 1
        simp only [RStart, LStart, s]; have := (tROf R C tL).isLt; have := tL.isLt; omega
      have hnBlks_eq : nBlks R C tL = (s + tL.val + 3 * (RLen (tROf R C tL) - 1) - (tROf R C tL).val) / 3 + 1 := by
        dsimp only [nBlks]; congr 2
        simp only [RStart, LStart, s]; have := (tROf R C tL).isLt; have := tL.isLt; omega
      rw [hrOff_eq, hnBlks_eq, htR_eq]
      rcases fin3_cases tL with rfl | rfl | rfl <;>
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
          hs | hs | hs | hs | hs | hs | hs | hs
      all_goals rw [hs]; decide
    dsimp only [beltSumExact]
    rcases hparams with ⟨hp1, hp2, hp3⟩
    have hLL_if : (if tL.val = 0 then 3 else 4 : ℕ) = LLen tL := by
      rcases fin3_cases tL with rfl | rfl | rfl <;> decide
    rw [hLL_if] at hp2
    rw [hLL_if, hp2, hp3, hp1]
  exact hsub

/-! ### Part 4B.1: Closed Forms & Sharpness (`R ≥ 7`) -/

def K2 (rR rC : ℕ) : ℕ :=
  match rR, rC with
  | 0, 0 => 124641664
  | 0, 1 => 249152672
  | 0, 2 => 729156800
  | 1, 0 => 249152672
  | 1, 1 => 519714752
  | 1, 2 => 1132733728
  | 2, 0 => 729156800
  | 2, 1 => 1132733728
  | 2, 2 => 3399739520
  | _, _ => 0

lemma w'_div3 (d : ℕ) : w' d = 10 ^ (d / 3) * w' (d % 3) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hlt : d < 3
    · have h1 : d / 3 = 0 := Nat.div_eq_of_lt hlt
      have h2 : d % 3 = d := Nat.mod_eq_of_lt hlt
      simp [h1, h2]
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 3 := ⟨d - 3, by omega⟩
      have hdiv : (d' + 3) / 3 = d' / 3 + 1 := by omega
      have hmod : (d' + 3) % 3 = d' % 3 := by omega
      rw [w'_step, ih d' (by omega), hdiv, hmod, pow_succ]
      ring

private def excessExp (rR rC : ℕ) (tL : Fin 3) : ℕ :=
  let tR : Fin 3 := ⟨(tL.val + (21 + rC - (9 + rR))) % 3, Nat.mod_lt _ (by decide)⟩
  (LStart (9 + rR) tL + 1) / 3 + (dROf (9 + rR) tR + 1) / 3 +
    (rOff (9 + rR) (21 + rC) tL - (LLen tL - 1)) - 3

private def dSub (tR : Fin 3) : ℕ := match tR with | 0 => 4 | 1 => 6 | 2 => 5

private lemma excessExp_id (rR rC : ℕ) (hrR : rR < 3) (hrC : rC < 3) (tL : Fin 3) :
    let tR : Fin 3 := ⟨(tL.val + (21 + rC - (9 + rR))) % 3, Nat.mod_lt _ (by decide)⟩
    3 * excessExp rR rC tL + dSub tR + 5 + tR.val + (LStart (9 + rR) tL + 1) % 3 +
        (dROf (9 + rR) tR + 1) % 3 + 3 * (LLen tL - 1) =
      rR + rC + 22 := by
  interval_cases rR <;> interval_cases rC <;> fin_cases tL <;> decide

private def termK2 (rR rC : ℕ) (tL : Fin 3) : ℕ :=
  let tR : Fin 3 := ⟨(tL.val + (21 + rC - (9 + rR))) % 3, Nat.mod_lt _ (by decide)⟩
  10 ^ excessExp rR rC tL *
    (w' ((LStart (9 + rR) tL + 1) % 3) * w' ((dROf (9 + rR) tR + 1) % 3) *
      (4 * ELeft tL * ERight tR))

private lemma K2_eq_two_sum (rR rC : ℕ) (hrR : rR < 3) (hrC : rC < 3) :
    K2 rR rC = 2 * ∑ tL : Fin 3, termK2 rR rC tL := by
  interval_cases rR <;> interval_cases rC <;> decide

private lemma fin3_mod_cases (n : ℕ) : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega

private lemma hexp_eq {R C : ℕ} (hR : 7 ≤ R) (hC : R + 8 ≤ C) (tL : Fin 3) :
    let tR : Fin 3 := ⟨(tL.val + (21 + C % 3 - (9 + R % 3))) % 3, Nat.mod_lt _ (by decide)⟩
    (LStart R tL + 1) / 3 + (dROf R tR + 1) / 3 + (rOff R C tL - (LLen tL - 1)) =
      (R / 3 + C / 3 - 7) + excessExp (R % 3) (C % 3) tL := by
  intro tR
  have htR_eq : tROf R C tL = tR := Fin.ext (by dsimp [tROf, tR]; omega)
  have hmod3 : (RStart C tR - LStart R tL) % 3 = 0 := by
    dsimp [RStart, LStart, tR]; omega
  have hdiv3 : 3 * rOff R C tL = RStart C tR - LStart R tL := by
    dsimp [rOff]; rw [htR_eq]; omega
  have hL_le : LStart R tL ≤ RStart C tR := by
    dsimp [LStart, RStart]; omega
  have hLL_le : LLen tL - 1 ≤ rOff R C tL := by
    have : 3 * (LLen tL - 1) ≤ 3 * rOff R C tL := by
      rw [hdiv3]; dsimp [LStart, RStart, LLen, tR]; split_ifs <;> omega
    omega
  have hid := excessExp_id (R % 3) (C % 3) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) tL
  dsimp only at hid
  rw [show (⟨(tL.val + (21 + C % 3 - (9 + R % 3))) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = tR from rfl] at hid
  have hmodL : (LStart R tL + 1) % 3 = (LStart (9 + R % 3) tL + 1) % 3 := by
    rcases fin3_cases tL with rfl | rfl | rfl <;> simp [LStart] <;> omega
  have hmodR : (dROf R tR + 1) % 3 = (dROf (9 + R % 3) tR + 1) % 3 := by
    rcases fin3_cases tR with h | h | h <;> rw [h] <;> simp [dROf] <;> omega
  have h3L : 3 * ((LStart R tL + 1) / 3) = (LStart R tL + 1) - (LStart (9 + R % 3) tL + 1) % 3 := by
    rw [← hmodL]; omega
  have h3D : 3 * ((dROf R tR + 1) / 3) = (dROf R tR + 1) - (dROf (9 + R % 3) tR + 1) % 3 := by
    rw [← hmodR]; omega
  have h3ro : 3 * (rOff R C tL - (LLen tL - 1)) = RStart C tR - LStart R tL - 3 * (LLen tL - 1) := by
    omega
  have hdR_sub : dROf R tR + 1 = R - dSub tR := by
    rcases fin3_cases tR with h | h | h <;> rw [h] <;> simp [dROf, dSub] <;> omega
  have hdR_le : dSub tR ≤ R := by
    rcases fin3_cases tR with h | h | h <;> rw [h] <;> simp [dSub] <;> omega
  have hmodL_le : (LStart (9 + R % 3) tL + 1) % 3 ≤ LStart R tL + 1 := by
    rw [← hmodL]; exact Nat.mod_le _ _
  have hmodR_le : (dROf (9 + R % 3) tR + 1) % 3 ≤ dROf R tR + 1 := by
    rw [← hmodR]; exact Nat.mod_le _ _
  have hRS_eq : RStart C tR = C - 5 - tR.val := rfl
  have hmul3 : ∀ x y : ℕ, 3 * x = 3 * y → x = y := fun x y h => by omega
  apply hmul3
  rw [mul_add, mul_add, h3L, h3D, h3ro, mul_add,
      show 3 * (R / 3 + C / 3 - 7) = (R - R % 3) + (C - C % 3) - 21 by omega,
      hRS_eq]
  omega

private lemma adCard_ge7_ge_R8 {R C : ℕ} (hR : 7 ≤ R) (hC : R + 8 ≤ C) (tL : Fin 3) :
    Fintype.card (ADData R C tL) = 10 ^ (R / 3 + C / 3 - 7) * termK2 (R % 3) (C % 3) tL := by
  rw [ADData_card_ge8 hR hC tL]
  have hrR : R % 3 < 3 := Nat.mod_lt _ (by decide)
  have hrC : C % 3 < 3 := Nat.mod_lt _ (by decide)
  have htR_eq : tROf R C tL = ⟨(tL.val + (21 + C % 3 - (9 + R % 3))) % 3, Nat.mod_lt _ (by decide)⟩ := by
    apply Fin.ext
    dsimp [tROf]
    omega
  rw [htR_eq, w_eq_w', w_eq_w', w'_div3 (LStart R tL + 1), w'_div3 (dROf R _ + 1)]
  set tR : Fin 3 := ⟨(tL.val + (21 + C % 3 - (9 + R % 3))) % 3, Nat.mod_lt _ (by decide)⟩
  have hmodL : (LStart R tL + 1) % 3 = (LStart (9 + R % 3) tL + 1) % 3 := by
    rcases fin3_cases tL with rfl | rfl | rfl <;> simp [LStart] <;> omega
  have hmodR : (dROf R tR + 1) % 3 = (dROf (9 + R % 3) tR + 1) % 3 := by
    rcases fin3_cases tR with h | h | h <;> rw [h] <;> simp [dROf] <;> omega
  have hexp := hexp_eq hR hC tL
  dsimp only at hexp
  rw [hmodL, hmodR]
  have hreord :
      10 ^ ((LStart R tL + 1) / 3) * w' ((LStart (9 + R % 3) tL + 1) % 3) *
        (10 ^ ((dROf R tR + 1) / 3) * w' ((dROf (9 + R % 3) tR + 1) % 3)) *
        (4 * ELeft tL * ERight tR * 10 ^ (rOff R C tL - (LLen tL - 1))) =
      10 ^ ((LStart R tL + 1) / 3 + (dROf R tR + 1) / 3 + (rOff R C tL - (LLen tL - 1))) *
        (w' ((LStart (9 + R % 3) tL + 1) % 3) * w' ((dROf (9 + R % 3) tR + 1) % 3) *
          (4 * ELeft tL * ERight tR)) := by
    rw [pow_add, pow_add]; ring
  rw [hreord, hexp, pow_add]
  dsimp [termK2]
  have htR' : (⟨(tL.val + (21 + C % 3 - (9 + R % 3))) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = tR := rfl
  rw [htR']
  ring

lemma T_ge7_ge_R8 {R C : ℕ} (hR : 7 ≤ R) (hC : R + 8 ≤ C) :
    T R C = 10 ^ (R / 3 + C / 3 - 7) * K2 (R % 3) (C % 3) := by
  rw [T_eq_two_F_AD (by omega) (by omega), F_AD_rect_eq_sum hR (by omega)]
  simp_rw [adCard_ge7_ge_R8 hR hC]
  rw [← Finset.mul_sum, K2_eq_two_sum (R % 3) (C % 3) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  ring

lemma T_ge7_ge_R8_mul10 {R C : ℕ} (hR : 7 ≤ R) (hC : R + 8 ≤ C) :
    10 * T R C = 10 ^ (R / 3 + C / 3 - 6) * K2 (R % 3) (C % 3) := by
  rw [T_ge7_ge_R8 hR hC]
  have h7 : 7 ≤ R / 3 + C / 3 := by omega
  have hex : R / 3 + C / 3 - 6 = (R / 3 + C / 3 - 7) + 1 := by omega
  rw [hex, pow_succ]
  ring

def A_coeff : ℕ → ℕ
  | 0 => 876
  | 1 => 25796
  | 2 => 263920
  | 3 => 9208
  | 4 => 266576
  | 5 => 2664400
  | 6 => 99856
  | 7 => 2666688
  | _ => 0

def B_coeff : ℕ → ℕ
  | 0 => 51584
  | 1 => 30816
  | 2 => 30928
  | 3 => 530320
  | 4 => 323696
  | 5 => 326288
  | 6 => 5333248
  | 7 => 3263648
  | _ => 0

def alpha_val (R s : ℕ) : ℕ :=
  match s % 3 with
  | 0 => w' (R - 4) ^ 2
  | 1 => w' (R - 5) ^ 2
  | _ => w' (R - 6) ^ 2

def beta_val (R s : ℕ) : ℕ :=
  match s % 3 with
  | 0 => w' (R - 5) * w' (R - 6)
  | 1 => w' (R - 4) * w' (R - 6)
  | _ => w' (R - 4) * w' (R - 5)

private def beltExp0 : ℕ → ℕ
  | 0 => 876 | 1 => 15408 | 2 => 15464 | 3 => 9208 | 4 => 161848 | 5 => 163144 | 6 => 99856 | 7 => 1631824 | _ => 0

private def beltExp1 : ℕ → ℕ
  | 0 => 25792 | 1 => 25796 | 2 => 15464 | 3 => 265160 | 4 => 266576 | 5 => 163144 | 6 => 2666624 | 7 => 2666688 | _ => 0

private def beltExp2 : ℕ → ℕ
  | 0 => 25792 | 1 => 15408 | 2 => 263920 | 3 => 265160 | 4 => 161848 | 5 => 2664400 | 6 => 2666624 | 7 => 1631824 | _ => 0

set_option maxRecDepth 262144 in
set_option maxHeartbeats 2000000 in
private lemma beltSumExact_0_eq (s : ℕ) (hs : s ≤ 7) :
    beltSumExact 0 s = beltExp0 s := by
  interval_cases s <;> decide

set_option maxRecDepth 262144 in
set_option maxHeartbeats 2000000 in
private lemma beltSumExact_1_eq (s : ℕ) (hs : s ≤ 7) :
    beltSumExact 1 s = beltExp1 s := by
  interval_cases s <;> decide

set_option maxRecDepth 262144 in
set_option maxHeartbeats 2000000 in
private lemma beltSumExact_2_eq (s : ℕ) (hs : s ≤ 7) :
    beltSumExact 2 s = beltExp2 s := by
  interval_cases s <;> decide

lemma T_ge7_le7 {R s : ℕ} (hR : 7 ≤ R) (hs : s ≤ 7) :
    T R (R + s) = 2 * (A_coeff s * alpha_val R s + B_coeff s * beta_val R s) := by
  rw [T_eq_two_F_AD (by omega) (by omega), F_AD_rect_eq_sum hR (by omega), Fin.sum_univ_three]
  simp_rw [ADData_card_le7 (R := R) (C := R + s) hR (by omega) (by omega), Nat.add_sub_cancel_left, w_eq_w']
  have htR_eq : ∀ tL : Fin 3, tROf R (R + s) tL = ⟨(tL.val + s) % 3, Nat.mod_lt _ (by decide)⟩ := fun tL => by
    apply Fin.ext; dsimp [tROf]; rw [Nat.add_sub_cancel_left]
  simp_rw [htR_eq]
  have hLS0 : LStart R 0 + 1 = R - 4 := by simp [LStart]; omega
  have hLS1 : LStart R 1 + 1 = R - 5 := by simp [LStart]; omega
  have hLS2 : LStart R 2 + 1 = R - 6 := by simp [LStart]; omega
  have hdR0 : dROf R 0 + 1 = R - 4 := by simp [dROf]; omega
  have hdR1 : dROf R 1 + 1 = R - 6 := by simp [dROf]; omega
  have hdR2 : dROf R 2 + 1 = R - 5 := by simp [dROf]; omega
  have hbelt0 := beltSumExact_0_eq s hs
  have hbelt1 := beltSumExact_1_eq s hs
  have hbelt2 := beltSumExact_2_eq s hs
  interval_cases s <;>
    simp [A_coeff, B_coeff, alpha_val, beta_val, beltExp0, beltExp1, beltExp2,
      hLS0, hLS1, hLS2, hdR0, hdR1, hdR2, hbelt0, hbelt1, hbelt2] <;>
    ring

lemma diff10_ge7 {R : ℕ} (hR : 7 ≤ R) :
    (T R (R + 10) : ℤ) - 10 * T R (R + 7) = 32 * (w' (R - 5) : ℤ) ^ 2 := by
  rw [T_ge7_ge_R8 hR (by omega), T_ge7_le7 hR (by omega)]
  simp only [A_coeff, B_coeff, alpha_val, beta_val, Nat.reduceMod]
  rw [w'_div3 (R - 5), w'_div3 (R - 4), w'_div3 (R - 6)]
  rcases fin3_mod_cases R with h0 | h1 | h2
  · have hq : 3 ≤ R / 3 := by omega
    have h4 : (R - 4) / 3 = R / 3 - 2 := by omega
    have h5 : (R - 5) / 3 = R / 3 - 2 := by omega
    have h6 : (R - 6) / 3 = R / 3 - 2 := by omega
    have hm4 : (R - 4) % 3 = 2 := by omega
    have hm5 : (R - 5) % 3 = 1 := by omega
    have hm6 : (R - 6) % 3 = 0 := by omega
    have hC10 : (R + 10) / 3 = R / 3 + 3 := by omega
    have hmC10 : (R + 10) % 3 = 1 := by omega
    have hpow : R / 3 + (R + 10) / 3 - 7 = 2 * (R / 3 - 2) := by omega
    rw [h0, hmC10, h4, h5, h6, hm4, hm5, hm6, hpow]
    push_cast
    have hw0 : (w' 0 : ℤ) = 1 := rfl
    have hw1 : (w' 1 : ℤ) = 1 := rfl
    have hw2 : (w' 2 : ℤ) = 3 := rfl
    have hK : (K2 0 1 : ℤ) = 249152672 := rfl
    rw [hw0, hw1, hw2, hK, two_mul, pow_add]
    ring
  · have hq : 2 ≤ R / 3 := by omega
    have h4 : (R - 4) / 3 = R / 3 - 1 := by omega
    have h5 : (R - 5) / 3 = R / 3 - 2 := by omega
    have h6 : (R - 6) / 3 = R / 3 - 2 := by omega
    have hm4 : (R - 4) % 3 = 0 := by omega
    have hm5 : (R - 5) % 3 = 2 := by omega
    have hm6 : (R - 6) % 3 = 1 := by omega
    have hC10 : (R + 10) / 3 = R / 3 + 3 := by omega
    have hmC10 : (R + 10) % 3 = 2 := by omega
    have hpow : R / 3 + (R + 10) / 3 - 7 = 2 * (R / 3 - 2) := by omega
    have h46 : R / 3 - 1 + (R / 3 - 2) = 2 * (R / 3 - 2) + 1 := by omega
    rw [h1, hmC10, h4, h5, h6, hm4, hm5, hm6, hpow]
    push_cast
    have hw0 : (w' 0 : ℤ) = 1 := rfl
    have hw1 : (w' 1 : ℤ) = 1 := rfl
    have hw2 : (w' 2 : ℤ) = 3 := rfl
    have hK : (K2 1 2 : ℤ) = 1132733728 := rfl
    rw [hw0, hw1, hw2, hK]
    have hmul : (10 : ℤ) ^ (R / 3 - 1) * 1 * ((10 : ℤ) ^ (R / 3 - 2) * 1) = (10 : ℤ) ^ (2 * (R / 3 - 2)) * 10 := by
      calc (10 : ℤ) ^ (R / 3 - 1) * 1 * ((10 : ℤ) ^ (R / 3 - 2) * 1)
          = (10 : ℤ) ^ (R / 3 - 1 + (R / 3 - 2)) := by rw [mul_one, mul_one, ← pow_add]
        _ = (10 : ℤ) ^ (2 * (R / 3 - 2)) * 10 := by rw [h46, pow_succ]
    have hsq : ((10 : ℤ) ^ (R / 3 - 2) * 3) ^ 2 = (10 : ℤ) ^ (2 * (R / 3 - 2)) * 9 := by
      rw [mul_pow, ← pow_mul, mul_comm (R / 3 - 2) 2]; norm_num
    rw [hmul, hsq]
    ring
  · have hq : 2 ≤ R / 3 := by omega
    have h4 : (R - 4) / 3 = R / 3 - 1 := by omega
    have h5 : (R - 5) / 3 = R / 3 - 1 := by omega
    have h6 : (R - 6) / 3 = R / 3 - 2 := by omega
    have hm4 : (R - 4) % 3 = 1 := by omega
    have hm5 : (R - 5) % 3 = 0 := by omega
    have hm6 : (R - 6) % 3 = 2 := by omega
    have hC10 : (R + 10) / 3 = R / 3 + 4 := by omega
    have hmC10 : (R + 10) % 3 = 0 := by omega
    have hpow : R / 3 + (R + 10) / 3 - 7 = 2 * (R / 3 - 2) + 1 := by omega
    have h55 : 2 * (R / 3 - 1) = 2 * (R / 3 - 2) + 2 := by omega
    have h46 : R / 3 - 1 + (R / 3 - 2) = 2 * (R / 3 - 2) + 1 := by omega
    rw [h2, hmC10, h4, h5, h6, hm4, hm5, hm6, hpow, pow_succ]
    push_cast
    have hw0 : (w' 0 : ℤ) = 1 := rfl
    have hw1 : (w' 1 : ℤ) = 1 := rfl
    have hw2 : (w' 2 : ℤ) = 3 := rfl
    have hK : (K2 2 0 : ℤ) = 729156800 := rfl
    rw [hw0, hw1, hw2, hK]
    have hsq : ((10 : ℤ) ^ (R / 3 - 1) * 1) ^ 2 = (10 : ℤ) ^ (2 * (R / 3 - 2)) * 100 := by
      rw [mul_one, ← pow_mul, mul_comm (R / 3 - 1) 2, h55, pow_add]; norm_num
    have hmul : (10 : ℤ) ^ (R / 3 - 1) * 1 * ((10 : ℤ) ^ (R / 3 - 2) * 3) = (10 : ℤ) ^ (2 * (R / 3 - 2)) * 30 := by
      calc (10 : ℤ) ^ (R / 3 - 1) * 1 * ((10 : ℤ) ^ (R / 3 - 2) * 3)
          = (10 : ℤ) ^ (R / 3 - 1 + (R / 3 - 2)) * 3 := by rw [mul_one, ← mul_assoc, ← pow_add]
        _ = (10 : ℤ) ^ (2 * (R / 3 - 2)) * 30 := by rw [h46, pow_succ]; ring
    rw [hsq, hmul]
    ring

lemma diff_pos_6_to_10_ge7 {R s : ℕ} (hR : 7 ≤ R) (hs1 : 6 ≤ s) (hs2 : s ≤ 10) :
    0 < (T R (R + s) : ℤ) - 10 * T R (R + s - 3) := by
  have hs3 : R + s - 3 = R + (s - 3) := by omega
  rw [hs3]
  interval_cases s
  · rw [T_ge7_le7 hR (by omega), T_ge7_le7 hR (by omega)]
    simp only [A_coeff, B_coeff, alpha_val, beta_val]
    have ha : (0 : ℤ) < (w' (R - 4) : ℤ) := Int.natCast_pos.mpr (w'_pos _)
    have hb : (0 : ℤ) < (w' (R - 5) : ℤ) := Int.natCast_pos.mpr (w'_pos _)
    have hc : (0 : ℤ) < (w' (R - 6) : ℤ) := Int.natCast_pos.mpr (w'_pos _)
    push_cast
    nlinarith
  · rw [T_ge7_le7 hR (by omega), T_ge7_le7 hR (by omega)]
    simp only [A_coeff, B_coeff, alpha_val, beta_val]
    have ha : (0 : ℤ) < (w' (R - 4) : ℤ) := Int.natCast_pos.mpr (w'_pos _)
    have hb : (0 : ℤ) < (w' (R - 5) : ℤ) := Int.natCast_pos.mpr (w'_pos _)
    have hc : (0 : ℤ) < (w' (R - 6) : ℤ) := Int.natCast_pos.mpr (w'_pos _)
    push_cast
    nlinarith
  · rw [T_ge7_ge_R8 hR (by omega), T_ge7_le7 hR (by omega)]
    simp only [A_coeff, B_coeff, alpha_val, beta_val]
    rw [w'_div3 (R - 4), w'_div3 (R - 5), w'_div3 (R - 6)]
    rcases fin3_mod_cases R with h0 | h1 | h2
    · have hq : 3 ≤ R / 3 := by omega
      have hC8 : (R + 8) / 3 = R / 3 + 2 := by omega
      have hpow : R / 3 + (R + 8) / 3 - 7 = 2 * (R / 3 - 3) + 1 := by omega
      have h4 : (R - 4) / 3 = (R / 3 - 3) + 1 := by omega
      have h5 : (R - 5) / 3 = (R / 3 - 3) + 1 := by omega
      have h6 : (R - 6) / 3 = (R / 3 - 3) + 1 := by omega
      have hm4 : (R - 4) % 3 = 2 := by omega
      have hm5 : (R - 5) % 3 = 1 := by omega
      have hm6 : (R - 6) % 3 = 0 := by omega
      have hmC : (R + 8) % 3 = 2 := by omega
      rw [h0, hmC, h4, h5, h6, hm4, hm5, hm6, hpow, pow_succ, pow_succ]
      push_cast
      have hw0 : (w' 0 : ℤ) = 1 := rfl
      have hw1 : (w' 1 : ℤ) = 1 := rfl
      have hw2 : (w' 2 : ℤ) = 3 := rfl
      have hK : (K2 0 2 : ℤ) = 729156800 := rfl
      rw [hw0, hw1, hw2, hK, two_mul, pow_add]
      have hp : (0 : ℤ) < 10 ^ (R / 3 - 3) := by positivity
      ring_nf; positivity
    · have hq : 2 ≤ R / 3 := by omega
      have hC8 : (R + 8) / 3 = R / 3 + 3 := by omega
      have hpow : R / 3 + (R + 8) / 3 - 7 = 2 * (R / 3 - 2) := by omega
      have h4 : (R - 4) / 3 = R / 3 - 1 := by omega
      have h5 : (R - 5) / 3 = R / 3 - 2 := by omega
      have h6 : (R - 6) / 3 = R / 3 - 2 := by omega
      have hm4 : (R - 4) % 3 = 0 := by omega
      have hm5 : (R - 5) % 3 = 2 := by omega
      have hm6 : (R - 6) % 3 = 1 := by omega
      have hmC : (R + 8) % 3 = 0 := by omega
      rw [h1, hmC, h4, h5, h6, hm4, hm5, hm6, hpow]
      push_cast
      have hw0 : (w' 0 : ℤ) = 1 := rfl
      have hw1 : (w' 1 : ℤ) = 1 := rfl
      have hw2 : (w' 2 : ℤ) = 3 := rfl
      have hK : (K2 1 0 : ℤ) = 249152672 := rfl
      rw [hw0, hw1, hw2, hK]
      have h45 : R / 3 - 1 + (R / 3 - 2) = 2 * (R / 3 - 2) + 1 := by omega
      have hsq : ((10 : ℤ) ^ (R / 3 - 2) * 1) ^ 2 = (10 : ℤ) ^ (2 * (R / 3 - 2)) := by
        rw [mul_one, ← pow_mul, mul_comm (R / 3 - 2) 2]
      have hmul : (10 : ℤ) ^ (R / 3 - 1) * 1 * ((10 : ℤ) ^ (R / 3 - 2) * 3) = (10 : ℤ) ^ (2 * (R / 3 - 2)) * 30 := by
        calc (10 : ℤ) ^ (R / 3 - 1) * 1 * ((10 : ℤ) ^ (R / 3 - 2) * 3)
            = (10 : ℤ) ^ (R / 3 - 1 + (R / 3 - 2)) * 3 := by rw [mul_one, ← mul_assoc, ← pow_add]
          _ = (10 : ℤ) ^ (2 * (R / 3 - 2)) * 30 := by rw [h45, pow_succ]; ring
      rw [hsq, hmul]
      have hp : (0 : ℤ) < 10 ^ (2 * (R / 3 - 2)) := by positivity
      ring_nf; positivity
    · have hq : 2 ≤ R / 3 := by omega
      have hC8 : (R + 8) / 3 = R / 3 + 3 := by omega
      have hpow : R / 3 + (R + 8) / 3 - 7 = 2 * (R / 3 - 2) := by omega
      have h4 : (R - 4) / 3 = R / 3 - 1 := by omega
      have h5 : (R - 5) / 3 = R / 3 - 1 := by omega
      have h6 : (R - 6) / 3 = R / 3 - 2 := by omega
      have hm4 : (R - 4) % 3 = 1 := by omega
      have hm5 : (R - 5) % 3 = 0 := by omega
      have hm6 : (R - 6) % 3 = 2 := by omega
      have hmC : (R + 8) % 3 = 1 := by omega
      rw [h2, hmC, h4, h5, h6, hm4, hm5, hm6, hpow]
      push_cast
      have hw0 : (w' 0 : ℤ) = 1 := rfl
      have hw1 : (w' 1 : ℤ) = 1 := rfl
      have hw2 : (w' 2 : ℤ) = 3 := rfl
      have hK : (K2 2 1 : ℤ) = 1132733728 := rfl
      rw [hw0, hw1, hw2, hK]
      have h45 : R / 3 - 1 + (R / 3 - 1) = 2 * (R / 3 - 2) + 2 := by omega
      have hsq : ((10 : ℤ) ^ (R / 3 - 2) * 3) ^ 2 = (10 : ℤ) ^ (2 * (R / 3 - 2)) * 9 := by
        rw [mul_pow, ← pow_mul, mul_comm (R / 3 - 2) 2]; norm_num
      have hmul : (10 : ℤ) ^ (R / 3 - 1) * 1 * ((10 : ℤ) ^ (R / 3 - 1) * 1) = (10 : ℤ) ^ (2 * (R / 3 - 2)) * 100 := by
        rw [mul_one, ← pow_add, h45, pow_add]; norm_num
      rw [hsq, hmul]
      have hp : (0 : ℤ) < 10 ^ (2 * (R / 3 - 2)) := by positivity
      ring_nf; positivity
  · rw [T_ge7_ge_R8 hR (by omega), T_ge7_le7 hR (by omega)]
    simp only [A_coeff, B_coeff, alpha_val, beta_val]
    rw [w'_div3 (R - 4), w'_div3 (R - 5), w'_div3 (R - 6)]
    rcases fin3_mod_cases R with h0 | h1 | h2
    · have hq : 3 ≤ R / 3 := by omega
      have hC9 : (R + 9) / 3 = R / 3 + 3 := by omega
      have hpow : R / 3 + (R + 9) / 3 - 7 = 2 * (R / 3 - 2) := by omega
      have h4 : (R - 4) / 3 = R / 3 - 2 := by omega
      have h5 : (R - 5) / 3 = R / 3 - 2 := by omega
      have h6 : (R - 6) / 3 = R / 3 - 2 := by omega
      have hm4 : (R - 4) % 3 = 2 := by omega
      have hm5 : (R - 5) % 3 = 1 := by omega
      have hm6 : (R - 6) % 3 = 0 := by omega
      have hmC : (R + 9) % 3 = 0 := by omega
      rw [h0, hmC, h4, h5, h6, hm4, hm5, hm6, hpow]
      push_cast
      have hw0 : (w' 0 : ℤ) = 1 := rfl
      have hw1 : (w' 1 : ℤ) = 1 := rfl
      have hw2 : (w' 2 : ℤ) = 3 := rfl
      have hK : (K2 0 0 : ℤ) = 124641664 := rfl
      rw [hw0, hw1, hw2, hK, two_mul, pow_add]
      have hp : (0 : ℤ) < 10 ^ (R / 3 - 2) := by positivity
      ring_nf; positivity
    · have hq : 2 ≤ R / 3 := by omega
      have hC9 : (R + 9) / 3 = R / 3 + 3 := by omega
      have hpow : R / 3 + (R + 9) / 3 - 7 = 2 * (R / 3 - 2) := by omega
      have h4 : (R - 4) / 3 = R / 3 - 1 := by omega
      have h5 : (R - 5) / 3 = R / 3 - 2 := by omega
      have h6 : (R - 6) / 3 = R / 3 - 2 := by omega
      have hm4 : (R - 4) % 3 = 0 := by omega
      have hm5 : (R - 5) % 3 = 2 := by omega
      have hm6 : (R - 6) % 3 = 1 := by omega
      have hmC : (R + 9) % 3 = 1 := by omega
      rw [h1, hmC, h4, h5, h6, hm4, hm5, hm6, hpow]
      push_cast
      have hw0 : (w' 0 : ℤ) = 1 := rfl
      have hw1 : (w' 1 : ℤ) = 1 := rfl
      have hw2 : (w' 2 : ℤ) = 3 := rfl
      have hK : (K2 1 1 : ℤ) = 519714752 := rfl
      rw [hw0, hw1, hw2, hK]
      have h44 : 2 * (R / 3 - 1) = 2 * (R / 3 - 2) + 2 := by omega
      have h56 : R / 3 - 2 + (R / 3 - 2) = 2 * (R / 3 - 2) := by omega
      have hsq : ((10 : ℤ) ^ (R / 3 - 1) * 1) ^ 2 = (10 : ℤ) ^ (2 * (R / 3 - 2)) * 100 := by
        rw [mul_one, ← pow_mul, mul_comm (R / 3 - 1) 2, h44, pow_add]; norm_num
      have hmul : (10 : ℤ) ^ (R / 3 - 2) * 3 * ((10 : ℤ) ^ (R / 3 - 2) * 1) = (10 : ℤ) ^ (2 * (R / 3 - 2)) * 3 := by
        rw [show (10 : ℤ) ^ (R / 3 - 2) * 3 * ((10 : ℤ) ^ (R / 3 - 2) * 1) =
          ((10 : ℤ) ^ (R / 3 - 2) * (10 : ℤ) ^ (R / 3 - 2)) * 3 by ring, ← pow_add, h56]
      rw [hsq, hmul]
      have hp : (0 : ℤ) < 10 ^ (2 * (R / 3 - 2)) := by positivity
      ring_nf; positivity
    · have hq : 2 ≤ R / 3 := by omega
      have hC9 : (R + 9) / 3 = R / 3 + 3 := by omega
      have hpow : R / 3 + (R + 9) / 3 - 7 = 2 * (R / 3 - 2) := by omega
      have h4 : (R - 4) / 3 = R / 3 - 1 := by omega
      have h5 : (R - 5) / 3 = R / 3 - 1 := by omega
      have h6 : (R - 6) / 3 = R / 3 - 2 := by omega
      have hm4 : (R - 4) % 3 = 1 := by omega
      have hm5 : (R - 5) % 3 = 0 := by omega
      have hm6 : (R - 6) % 3 = 2 := by omega
      have hmC : (R + 9) % 3 = 2 := by omega
      rw [h2, hmC, h4, h5, h6, hm4, hm5, hm6, hpow]
      push_cast
      have hw0 : (w' 0 : ℤ) = 1 := rfl
      have hw1 : (w' 1 : ℤ) = 1 := rfl
      have hw2 : (w' 2 : ℤ) = 3 := rfl
      have hK : (K2 2 2 : ℤ) = 3399739520 := rfl
      rw [hw0, hw1, hw2, hK]
      have h44 : 2 * (R / 3 - 1) = 2 * (R / 3 - 2) + 2 := by omega
      have h56 : R / 3 - 1 + (R / 3 - 2) = 2 * (R / 3 - 2) + 1 := by omega
      have hsq : ((10 : ℤ) ^ (R / 3 - 1) * 1) ^ 2 = (10 : ℤ) ^ (2 * (R / 3 - 2)) * 100 := by
        rw [mul_one, ← pow_mul, mul_comm (R / 3 - 1) 2, h44, pow_add]; norm_num
      have hmul : (10 : ℤ) ^ (R / 3 - 1) * 1 * ((10 : ℤ) ^ (R / 3 - 2) * 3) = (10 : ℤ) ^ (2 * (R / 3 - 2)) * 30 := by
        calc (10 : ℤ) ^ (R / 3 - 1) * 1 * ((10 : ℤ) ^ (R / 3 - 2) * 3)
            = (10 : ℤ) ^ (R / 3 - 1 + (R / 3 - 2)) * 3 := by rw [mul_one, ← mul_assoc, ← pow_add]
          _ = (10 : ℤ) ^ (2 * (R / 3 - 2)) * 30 := by rw [h56, pow_succ]; ring
      rw [hsq, hmul]
      have hp : (0 : ℤ) < 10 ^ (2 * (R / 3 - 2)) := by positivity
      ring_nf; positivity
  · rw [diff10_ge7 hR]
    have hp : (0 : ℤ) < w' (R - 5) := Int.natCast_pos.mpr (w'_pos _)
    positivity

end


/-! ### Part 4B.2: Exact `R = 6` DP + Phase Bijection, Unified `R ≥ 6`, and `C < R` Symmetry -/

namespace R6DP


inductive D4 | d0 | d1 | d2 | d3
  deriving DecidableEq, Repr

def D4.toNat : D4 → ℕ
  | .d0 => 0 | .d1 => 1 | .d2 => 2 | .d3 => 3

def D4.toFin4 : D4 → Fin 4
  | .d0 => 0 | .d1 => 1 | .d2 => 2 | .d3 => 3

def D4.ofFin4 : Fin 4 → D4
  | 0 => .d0 | 1 => .d1 | 2 => .d2 | 3 => .d3

lemma D4.toFin4_ofFin4 (x : Fin 4) : (D4.ofFin4 x).toFin4 = x := by
  fin_cases x <;> rfl

lemma D4.ofFin4_toFin4 (x : D4) : D4.ofFin4 x.toFin4 = x := by
  cases x <;> rfl

def d4EquivFin4 : D4 ≃ Fin 4 where
  toFun := D4.toFin4
  invFun := D4.ofFin4
  left_inv := D4.ofFin4_toFin4
  right_inv := D4.toFin4_ofFin4

instance : Fintype D4 := Fintype.ofEquiv (Fin 4) d4EquivFin4.symm

def D4.sub4 (b x : D4) : D4 :=
  match b, x with
  | .d0, x => x
  | .d1, .d0 => .d3 | .d1, .d1 => .d0 | .d1, .d2 => .d1 | .d1, .d3 => .d2
  | .d2, .d0 => .d2 | .d2, .d1 => .d3 | .d2, .d2 => .d0 | .d2, .d3 => .d1
  | .d3, .d0 => .d1 | .d3, .d1 => .d2 | .d3, .d2 => .d3 | .d3, .d3 => .d0

lemma D4.sub4_toFin4 (b x : D4) : (b.sub4 x).toFin4 = x.toFin4 - b.toFin4 := by
  cases b <;> cases x <;> rfl


def ups6d (a b c d e f : D4) : Bool :=
  ups6 a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat

inductive Trie4 (α : Type)
  | empty
  | leaf (v : α)
  | node (c0 c1 c2 c3 : Trie4 α)

def Trie4.get1 {α : Type} (d : D4) : Trie4 α → Trie4 α
  | .node c0 c1 c2 c3 => match d with | .d0 => c0 | .d1 => c1 | .d2 => c2 | .d3 => c3
  | _ => .empty

def Trie4.getLeaf {α : Type} (defv : α) : Trie4 α → α
  | .leaf v => v | _ => defv

def Trie4.s1 {α : Type} (d : D4) (sub : Trie4 α) : Trie4 α :=
  match d with
  | .d0 => .node sub .empty .empty .empty
  | .d1 => .node .empty sub .empty .empty
  | .d2 => .node .empty .empty sub .empty
  | .d3 => .node .empty .empty .empty sub

def Trie4.mkNode {α : Type} (c0 c1 c2 c3 : Trie4 α) : Trie4 α :=
  match c0, c1, c2, c3 with
  | .empty, .empty, .empty, .empty => .empty
  | _, _, _, _ => .node c0 c1 c2 c3

def Trie4.merge {α : Type} (f : α → α → α) : Trie4 α → Trie4 α → Trie4 α
  | .empty, t => t
  | t, .empty => t
  | .leaf a, .leaf b => .leaf (f a b)
  | .node a0 a1 a2 a3, .node b0 b1 b2 b3 =>
    .node (Trie4.merge f a0 b0) (Trie4.merge f a1 b1) (Trie4.merge f a2 b2) (Trie4.merge f a3 b3)
  | a, _ => a

def mk1S {α : Type} (f : D4 → Trie4 α) : Trie4 α := Trie4.mkNode (f .d0) (f .d1) (f .d2) (f .d3)

def singleton12 (b0 c0 b1 c1 b2 c2 b3 c3 b4 c4 b5 c5 : D4) (v : Nat) : Trie4 Nat :=
  .s1 b0 (.s1 c0 (.s1 b1 (.s1 c1 (.s1 b2 (.s1 c2 (.s1 b3 (.s1 c3 (.s1 b4 (.s1 c4 (.s1 b5 (.s1 c5 (.leaf v))))))))))))

def sumTrieWithPath : Nat → List D4 → (List D4 → Nat → Nat) → Trie4 Nat → Nat
  | 0, path, f, .leaf v => f path.reverse v
  | k + 1, path, f, .node s0 s1 s2 s3 =>
    sumTrieWithPath k (.d0 :: path) f s0 +
    sumTrieWithPath k (.d1 :: path) f s1 +
    sumTrieWithPath k (.d2 :: path) f s2 +
    sumTrieWithPath k (.d3 :: path) f s3
  | _, _, _, _ => 0

def mapMergePath : Nat → List D4 → (List D4 → Nat → Trie4 Nat) → Trie4 Nat → Trie4 Nat
  | 0, path, f, .leaf v => f path.reverse v
  | k + 1, path, f, .node s0 s1 s2 s3 =>
    let t0 := mapMergePath k (.d0 :: path) f s0
    let t1 := mapMergePath k (.d1 :: path) f s1
    let t2 := mapMergePath k (.d2 :: path) f s2
    let t3 := mapMergePath k (.d3 :: path) f s3
    Trie4.merge Nat.add (Trie4.merge Nat.add t0 t1) (Trie4.merge Nat.add t2 t3)
  | _, _, _, _ => .empty

def foldD4 {α : Type} (f : D4 → α → α) (acc : α) : α :=
  f .d3 (f .d2 (f .d1 (f .d0 acc)))

inductive DepthOk : ℕ → Trie4 ℕ → Prop
  | empty (k : ℕ) : DepthOk k .empty
  | leaf (v : ℕ) : DepthOk 0 (.leaf v)
  | node {k : ℕ} {c0 c1 c2 c3 : Trie4 ℕ} :
      DepthOk k c0 → DepthOk k c1 → DepthOk k c2 → DepthOk k c3 →
      DepthOk (k + 1) (.node c0 c1 c2 c3)

def getPath : List D4 → Trie4 ℕ → ℕ
  | [], t => t.getLeaf 0
  | d :: ds, t => getPath ds (t.get1 d)

lemma DepthOk.get1 {k : ℕ} {t : Trie4 ℕ} (ht : DepthOk (k + 1) t) (d : D4) :
    DepthOk k (t.get1 d) := by
  cases ht with
  | empty => exact DepthOk.empty k
  | node h0 h1 h2 h3 => cases d <;> assumption

lemma DepthOk.merge {k : ℕ} {t1 t2 : Trie4 ℕ} (h1 : DepthOk k t1) (h2 : DepthOk k t2) :
    DepthOk k (Trie4.merge Nat.add t1 t2) := by
  induction k generalizing t1 t2 with
  | zero =>
    cases h1 <;> cases h2 <;> simp only [Trie4.merge]
    · exact DepthOk.empty 0
    · exact DepthOk.leaf _
    · exact DepthOk.leaf _
    · exact DepthOk.leaf _
  | succ k ih =>
    cases h1 with
    | empty => simpa [Trie4.merge] using h2
    | node a0 a1 a2 a3 =>
      cases h2 with
      | empty => exact DepthOk.node a0 a1 a2 a3
      | node b0 b1 b2 b3 =>
        exact DepthOk.node (ih a0 b0) (ih a1 b1) (ih a2 b2) (ih a3 b3)

lemma DepthOk.s1 {k : ℕ} (d : D4) {t : Trie4 ℕ} (ht : DepthOk k t) :
    DepthOk (k + 1) (Trie4.s1 d t) := by
  cases d <;> exact DepthOk.node (by first | exact ht | exact DepthOk.empty k)
    (by first | exact ht | exact DepthOk.empty k)
    (by first | exact ht | exact DepthOk.empty k)
    (by first | exact ht | exact DepthOk.empty k)

lemma DepthOk.mkNode {k : ℕ} {c0 c1 c2 c3 : Trie4 ℕ}
    (h0 : DepthOk k c0) (h1 : DepthOk k c1) (h2 : DepthOk k c2) (h3 : DepthOk k c3) :
    DepthOk (k + 1) (Trie4.mkNode c0 c1 c2 c3) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;>
    first | exact DepthOk.empty _ | exact DepthOk.node h0 h1 h2 h3

lemma DepthOk.mk1S {k : ℕ} {f : D4 → Trie4 ℕ} (hf : ∀ d, DepthOk k (f d)) :
    DepthOk (k + 1) (mk1S f) :=
  DepthOk.mkNode (hf .d0) (hf .d1) (hf .d2) (hf .d3)

lemma DepthOk.singleton12 (b0 c0 b1 c1 b2 c2 b3 c3 b4 c4 b5 c5 : D4) (v : ℕ) :
    DepthOk 12 (singleton12 b0 c0 b1 c1 b2 c2 b3 c3 b4 c4 b5 c5 v) := by
  repeat apply DepthOk.s1
  exact DepthOk.leaf v

lemma getPath_empty (ps : List D4) : getPath ps .empty = 0 := by
  induction ps with
  | nil => rfl
  | cons d ds ih => simpa [getPath, Trie4.get1] using ih

lemma getPath_merge (ps : List D4) {t1 t2 : Trie4 ℕ}
    (h1 : DepthOk ps.length t1) (h2 : DepthOk ps.length t2) :
    getPath ps (Trie4.merge Nat.add t1 t2) = getPath ps t1 + getPath ps t2 := by
  induction ps generalizing t1 t2 with
  | nil =>
    cases h1 <;> cases h2 <;> simp [getPath, Trie4.merge, Trie4.getLeaf]
  | cons d ds ih =>
    cases h1 with
    | empty => simp [Trie4.merge, getPath_empty, getPath, Trie4.get1]
    | node a0 a1 a2 a3 =>
      cases h2 with
      | empty => simp [Trie4.merge, getPath_empty, getPath, Trie4.get1]
      | node b0 b1 b2 b3 =>
        cases d <;> simp only [getPath, Trie4.merge, Trie4.get1] <;> apply ih <;> assumption

lemma getPath_s1 (d d' : D4) (ds : List D4) (t : Trie4 ℕ) :
    getPath (d :: ds) (Trie4.s1 d' t) = if d = d' then getPath ds t else 0 := by
  cases d <;> cases d' <;> simp [getPath, Trie4.s1, Trie4.get1, getPath_empty]

lemma getPath_mkNode (d : D4) (ds : List D4) (c0 c1 c2 c3 : Trie4 ℕ) :
    getPath (d :: ds) (Trie4.mkNode c0 c1 c2 c3) =
      getPath ds (match d with | .d0 => c0 | .d1 => c1 | .d2 => c2 | .d3 => c3) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;>
    cases d <;> simp [getPath, Trie4.mkNode, Trie4.get1, getPath_empty]

lemma getPath_mk1S (d : D4) (ds : List D4) (f : D4 → Trie4 ℕ) :
    getPath (d :: ds) (mk1S f) = getPath ds (f d) := by
  rw [mk1S, getPath_mkNode]; cases d <;> rfl

def singletonPath : List D4 → ℕ → Trie4 ℕ
  | [], v => .leaf v
  | d :: ds, v => .s1 d (singletonPath ds v)

lemma DepthOk.singletonPath (ps : List D4) (v : ℕ) :
    DepthOk ps.length (singletonPath ps v) := by
  induction ps with
  | nil => exact DepthOk.leaf v
  | cons d ds ih => exact DepthOk.s1 d ih

lemma getPath_singletonPath (qs ps : List D4) (h : qs.length = ps.length) (v : ℕ) :
    getPath qs (singletonPath ps v) = if qs = ps then v else 0 := by
  induction qs generalizing ps with
  | nil =>
    cases ps with
    | nil => simp [singletonPath, getPath, Trie4.getLeaf]
    | cons _ _ => simp at h
  | cons q qs ih =>
    cases ps with
    | nil => simp at h
    | cons p ps =>
      simp only [singletonPath, getPath_s1]
      by_cases hqp : q = p
      · subst hqp
        rw [if_pos rfl, ih ps (by simpa using h)]
        simp
      · rw [if_neg hqp]
        simp [hqp]

lemma getPath_singleton12 (qs : List D4) (hq : qs.length = 12)
    (c0 d0 c1 d1 c2 d2 c3 d3 c4 d4 c5 d5 : D4) (v : ℕ) :
    getPath qs (singleton12 c0 d0 c1 d1 c2 d2 c3 d3 c4 d4 c5 d5 v) =
      if qs = [c0, d0, c1, d1, c2, d2, c3, d3, c4, d4, c5, d5] then v else 0 :=
  getPath_singletonPath qs [c0, d0, c1, d1, c2, d2, c3, d3, c4, d4, c5, d5] hq v

lemma foldD4_sum {α : Type} [AddCommMonoid α] (f : D4 → α) :
    f .d0 + f .d1 + f .d2 + f .d3 = ∑ d : D4, f d := by
  have h : (Finset.univ : Finset D4) = {.d0, .d1, .d2, .d3} := by
    ext x; cases x <;> simp
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

private def consVecEquiv (k : ℕ) : (Fin (k + 1) → D4) ≃ D4 × (Fin k → D4) where
  toFun v := (v 0, fun i => v i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv v := funext fun i => Fin.cases rfl (fun _ => rfl) i
  right_inv p := Prod.ext rfl (funext fun _ => rfl)

lemma sumTrieWithPath_eq (k : ℕ) (path : List D4) (f : List D4 → ℕ → ℕ)
    (hf0 : ∀ p, f p 0 = 0) (t : Trie4 ℕ) (ht : DepthOk k t) :
    sumTrieWithPath k path f t =
      ∑ qs : Fin k → D4, f (path.reverse ++ List.ofFn qs) (getPath (List.ofFn qs) t) := by
  induction k generalizing path t with
  | zero =>
    have huniq : ∀ qs : Fin 0 → D4, qs = Fin.elim0 := fun qs => funext fun i => i.elim0
    rw [Fintype.sum_eq_single Fin.elim0 (fun x hx => absurd (huniq x) hx)]
    cases ht with
    | empty => simp [sumTrieWithPath, getPath, Trie4.getLeaf, hf0]
    | leaf v => simp [sumTrieWithPath, getPath, Trie4.getLeaf]
  | succ k ih =>
    rw [Fintype.sum_equiv (consVecEquiv k)
        (fun qs => f (path.reverse ++ List.ofFn qs) (getPath (List.ofFn qs) t))
        (fun ⟨d, qs⟩ => f (path.reverse ++ (d :: List.ofFn qs)) (getPath (d :: List.ofFn qs) t))
        (fun qs => by
          have hl : List.ofFn qs = qs 0 :: List.ofFn (fun i : Fin k => qs i.succ) := List.ofFn_succ
          rw [hl]; rfl)]
    rw [Fintype.sum_prod_type, ← foldD4_sum]
    have hrev : ∀ d qs, path.reverse ++ (d :: qs) = (d :: path).reverse ++ qs := fun d qs => by
      simp [List.reverse_cons, List.append_assoc]
    cases ht with
    | empty =>
      simp only [getPath_empty, hf0, Finset.sum_const_zero, add_zero, sumTrieWithPath]
    | node s0 s1 s2 s3 =>
      simp only [sumTrieWithPath]
      have i0 := ih (.d0 :: path) _ s0
      have i1 := ih (.d1 :: path) _ s1
      have i2 := ih (.d2 :: path) _ s2
      have i3 := ih (.d3 :: path) _ s3
      simp only [getPath, Trie4.get1]
      simp_rw [hrev]
      rw [← i0, ← i1, ← i2, ← i3]

lemma mapMergePath_spec (k D : ℕ) (path : List D4) (g : List D4 → ℕ → Trie4 ℕ)
    (hgD : ∀ p v, DepthOk D (g p v))
    (hgL : ∀ p v qs, qs.length = D → getPath qs (g p v) = v * getPath qs (g p 1))
    (t : Trie4 ℕ) (ht : DepthOk k t) :
    DepthOk D (mapMergePath k path g t) ∧
    ∀ qs, qs.length = D →
      getPath qs (mapMergePath k path g t) =
        ∑ ps : Fin k → D4, getPath (List.ofFn ps) t * getPath qs (g (path.reverse ++ List.ofFn ps) 1) := by
  induction k generalizing path t with
  | zero =>
    have huniq : ∀ ps : Fin 0 → D4, ps = Fin.elim0 := fun ps => funext fun i => i.elim0
    cases ht with
    | empty =>
      refine ⟨DepthOk.empty D, fun qs _ => ?_⟩
      simp [mapMergePath, getPath_empty]
    | leaf v =>
      refine ⟨hgD _ v, fun qs hqs => ?_⟩
      rw [Fintype.sum_eq_single Fin.elim0 (fun x hx => absurd (huniq x) hx)]
      simp [mapMergePath, getPath, Trie4.getLeaf, hgL _ v qs hqs]
  | succ k ih =>
    cases ht with
    | empty =>
      refine ⟨DepthOk.empty D, fun qs _ => ?_⟩
      simp [mapMergePath, getPath_empty]
    | node s0 s1 s2 s3 =>
      rename_i c0 c1 c2 c3
      obtain ⟨d0, e0⟩ := ih (.d0 :: path) c0 s0
      obtain ⟨d1, e1⟩ := ih (.d1 :: path) c1 s1
      obtain ⟨d2, e2⟩ := ih (.d2 :: path) c2 s2
      obtain ⟨d3, e3⟩ := ih (.d3 :: path) c3 s3
      refine ⟨DepthOk.merge (DepthOk.merge d0 d1) (DepthOk.merge d2 d3), fun qs hqs => ?_⟩
      simp only [mapMergePath]
      rw [getPath_merge qs (hqs ▸ DepthOk.merge d0 d1) (hqs ▸ DepthOk.merge d2 d3),
          getPath_merge qs (hqs ▸ d0) (hqs ▸ d1),
          getPath_merge qs (hqs ▸ d2) (hqs ▸ d3),
          e0 qs hqs, e1 qs hqs, e2 qs hqs, e3 qs hqs]
      rw [Fintype.sum_equiv (consVecEquiv k)
          (fun ps => getPath (List.ofFn ps) (Trie4.node c0 c1 c2 c3) *
            getPath qs (g (path.reverse ++ List.ofFn ps) 1))
          (fun ⟨d, ps⟩ => getPath (d :: List.ofFn ps) (Trie4.node c0 c1 c2 c3) *
            getPath qs (g (path.reverse ++ (d :: List.ofFn ps)) 1))
          (fun ps => by
            have hl : List.ofFn ps = ps 0 :: List.ofFn (fun i : Fin k => ps i.succ) := List.ofFn_succ
            rw [hl]; rfl)]
      rw [Fintype.sum_prod_type, ← foldD4_sum]
      simp [List.reverse_cons, List.append_assoc, getPath, Trie4.get1, add_assoc]

lemma foldD4_merge_spec (qs : List D4) (P : D4 → Bool)
    (g : D4 → Trie4 ℕ → Trie4 ℕ) (w : D4 → ℕ)
    (hg : ∀ x t, DepthOk 12 t → DepthOk 12 (g x t) ∧ getPath qs (g x t) = getPath qs t + w x)
    (t0 : Trie4 ℕ) (ht0 : DepthOk 12 t0) :
    DepthOk 12 (foldD4 (fun x acc => if !P x then acc else g x acc) t0) ∧
    getPath qs (foldD4 (fun x acc => if !P x then acc else g x acc) t0) =
      getPath qs t0 + ∑ x : D4, if P x then w x else 0 := by
  have hstep : ∀ x t, DepthOk 12 t →
      DepthOk 12 (if !P x then t else g x t) ∧
      getPath qs (if !P x then t else g x t) = getPath qs t + (if P x then w x else 0) := by
    intro x t ht
    cases hpx : P x
    · simp [ht]
    · simpa using hg x t ht
  obtain ⟨hd0, he0⟩ := hstep .d0 t0 ht0
  obtain ⟨hd1, he1⟩ := hstep .d1 _ hd0
  obtain ⟨hd2, he2⟩ := hstep .d2 _ hd1
  obtain ⟨hd3, he3⟩ := hstep .d3 _ hd2
  refine ⟨hd3, ?_⟩
  dsimp only [foldD4]
  rw [he3, he2, he1, he0, ← foldD4_sum]
  ring

def init6x2 : Trie4 ℕ :=
  Trie4.s1 .d0 (
    mk1S fun b0 => mk1S fun a1 => mk1S fun b1 =>
      mk1S fun a2 => mk1S fun b2 =>
        if !(ups6d .d0 b0 b1 b2 a2 a1) then .empty else
        mk1S fun a3 => mk1S fun b3 =>
          if !(ups6d a1 b1 b2 b3 a3 a2) then .empty else
          mk1S fun a4 => mk1S fun b4 =>
            if !(ups6d a2 b2 b3 b4 a4 a3) then .empty else
            mk1S fun a5 => mk1S fun b5 =>
              if !(ups6d a3 b3 b4 b5 a5 a4) then .empty else .leaf 1)

def okPair6 (a b : Fin 6 → D4) : Bool :=
  ups6d (a 0) (b 0) (b 1) (b 2) (a 2) (a 1) &&
  ups6d (a 1) (b 1) (b 2) (b 3) (a 3) (a 2) &&
  ups6d (a 2) (b 2) (b 3) (b 4) (a 4) (a 3) &&
  ups6d (a 3) (b 3) (b 4) (b 5) (a 5) (a 4)

def okTriple6 (a b c : Fin 6 → D4) : Bool :=
  ups6d (a 0) (b 0) (c 0) (c 1) (b 1) (a 1) &&
  ups6d (a 1) (b 1) (c 1) (c 2) (b 2) (a 2) &&
  ups6d (a 2) (b 2) (c 2) (c 3) (b 3) (a 3) &&
  ups6d (a 3) (b 3) (c 3) (c 4) (b 4) (a 4) &&
  ups6d (a 4) (b 4) (c 4) (c 5) (b 5) (a 5)

def pairList6 (a b : Fin 6 → D4) : List D4 :=
  [a 0, b 0, a 1, b 1, a 2, b 2, a 3, b 3, a 4, b 4, a 5, b 5]

lemma DepthOk.ite_empty {k : ℕ} (c : Bool) (t : Trie4 ℕ) (ht : DepthOk k t) :
    DepthOk k (if !c then .empty else t) := by
  split_ifs; exact DepthOk.empty k; exact ht

lemma DepthOk_init6x2 : DepthOk 12 init6x2 := by
  unfold init6x2
  apply DepthOk.s1; apply DepthOk.mk1S; intro b0; apply DepthOk.mk1S; intro a1
  apply DepthOk.mk1S; intro b1; apply DepthOk.mk1S; intro a2; apply DepthOk.mk1S; intro b2
  apply DepthOk.ite_empty; apply DepthOk.mk1S; intro a3; apply DepthOk.mk1S; intro b3
  apply DepthOk.ite_empty; apply DepthOk.mk1S; intro a4; apply DepthOk.mk1S; intro b4
  apply DepthOk.ite_empty; apply DepthOk.mk1S; intro a5; apply DepthOk.mk1S; intro b5
  apply DepthOk.ite_empty; exact DepthOk.leaf 1

lemma getPath_ite_empty (c : Bool) (ps : List D4) (t : Trie4 ℕ) :
    getPath ps (if !c then .empty else t) = if c then getPath ps t else 0 := by
  cases c <;> simp [getPath_empty]

lemma getPath_init6x2 (a b : Fin 6 → D4) :
    getPath (pairList6 a b) init6x2 =
      if a 0 = .d0 ∧ okPair6 a b = true then 1 else 0 := by
  unfold init6x2 pairList6 okPair6
  rw [getPath_s1]
  by_cases ha0 : a 0 = .d0
  · rw [if_pos ha0]
    simp only [getPath_mk1S, getPath_ite_empty]
    by_cases h0 : ups6d .d0 (b 0) (b 1) (b 2) (a 2) (a 1) = true
    · simp only [h0, ↓reduceIte, getPath_mk1S, getPath_ite_empty]
      by_cases h1 : ups6d (a 1) (b 1) (b 2) (b 3) (a 3) (a 2) = true
      · simp only [h1, ↓reduceIte, getPath_mk1S, getPath_ite_empty]
        by_cases h2 : ups6d (a 2) (b 2) (b 3) (b 4) (a 4) (a 3) = true
        · simp only [h2, ↓reduceIte, getPath_mk1S, getPath_ite_empty]
          by_cases h3 : ups6d (a 3) (b 3) (b 4) (b 5) (a 5) (a 4) = true
          · simp [ha0, h0, h1, h2, h3, getPath, Trie4.getLeaf]
          · simp [ha0, h0, h1, h2, h3]
        · simp [ha0, h0, h1, h2]
      · simp [ha0, h0, h1]
    · simp [ha0, h0]
  · simp [ha0]

def step6_noAD (p : List D4) (v : ℕ) : Trie4 ℕ :=
  match p with
  | [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5] =>
    foldD4 (fun c0 acc =>
      foldD4 (fun c1 acc =>
        if !(ups6d a0 b0 c0 c1 b1 a1) then acc else
        foldD4 (fun c2 acc =>
          if !(ups6d a1 b1 c1 c2 b2 a2) then acc else
          if !(ups6d b0 c0 c1 c2 b2 b1) then acc else
          foldD4 (fun c3 acc =>
            if !(ups6d a2 b2 c2 c3 b3 a3) then acc else
            if !(ups6d b1 c1 c2 c3 b3 b2) then acc else
            foldD4 (fun c4 acc =>
              if !(ups6d a3 b3 c3 c4 b4 a4) then acc else
              if !(ups6d b2 c2 c3 c4 b4 b3) then acc else
              foldD4 (fun c5 acc =>
                if !(ups6d a4 b4 c4 c5 b5 a5) then acc else
                if !(ups6d b3 c3 c4 c5 b5 b4) then acc else
                Trie4.merge Nat.add acc (singleton12 b0 c0 b1 c1 b2 c2 b3 c3 b4 c4 b5 c5 v)
              ) acc
            ) acc
          ) acc
        ) acc
      ) acc
    ) .empty
  | _ => .empty

def step6_c2 (p : List D4) (v : ℕ) : Trie4 ℕ :=
  match p with
  | [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5] =>
    let c1 := b2
    foldD4 (fun c0 acc =>
      if !(ups6d a0 b0 c0 c1 b1 a1) then acc else
      foldD4 (fun c2 acc =>
        if !(ups6d a1 b1 c1 c2 b2 a2) then acc else
        if !(ups6d b0 c0 c1 c2 b2 b1) then acc else
        foldD4 (fun c3 acc =>
          if !(ups6d a2 b2 c2 c3 b3 a3) then acc else
          if !(ups6d b1 c1 c2 c3 b3 b2) then acc else
          foldD4 (fun c4 acc =>
            if !(ups6d a3 b3 c3 c4 b4 a4) then acc else
            if !(ups6d b2 c2 c3 c4 b4 b3) then acc else
            foldD4 (fun c5 acc =>
              if !(ups6d a4 b4 c4 c5 b5 a5) then acc else
              if !(ups6d b3 c3 c4 c5 b5 b4) then acc else
              Trie4.merge Nat.add acc (singleton12 b0 c0 b1 c1 b2 c2 b3 c3 b4 c4 b5 c5 v)
            ) acc
          ) acc
        ) acc
      ) acc
    ) .empty
  | _ => .empty

def step6_c3 (p : List D4) (v : ℕ) : Trie4 ℕ :=
  match p with
  | [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5] =>
    let c1 := b2
    let c2 := b3
    if !(ups6d a1 b1 c1 c2 b2 a2) then .empty else
    foldD4 (fun c0 acc =>
      if !(ups6d a0 b0 c0 c1 b1 a1) then acc else
      if !(ups6d b0 c0 c1 c2 b2 b1) then acc else
      foldD4 (fun c3 acc =>
        if !(ups6d a2 b2 c2 c3 b3 a3) then acc else
        if !(ups6d b1 c1 c2 c3 b3 b2) then acc else
        foldD4 (fun c4 acc =>
          if !(ups6d a3 b3 c3 c4 b4 a4) then acc else
          if !(ups6d b2 c2 c3 c4 b4 b3) then acc else
          foldD4 (fun c5 acc =>
            if !(ups6d a4 b4 c4 c5 b5 a5) then acc else
            if !(ups6d b3 c3 c4 c5 b5 b4) then acc else
            Trie4.merge Nat.add acc (singleton12 b0 c0 b1 c1 b2 c2 b3 c3 b4 c4 b5 c5 v)
          ) acc
        ) acc
      ) acc
    ) .empty
  | _ => .empty

def step6_cj (p : List D4) (v : ℕ) : Trie4 ℕ :=
  match p with
  | [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5] =>
    let c2 := b3
    let c3 := b4
    if !(ups6d a2 b2 c2 c3 b3 a3) then .empty else
    foldD4 (fun c1 acc =>
      if !(ups6d a1 b1 c1 c2 b2 a2) then acc else
      if !(ups6d b1 c1 c2 c3 b3 b2) then acc else
      foldD4 (fun c0 acc =>
        if !(ups6d a0 b0 c0 c1 b1 a1) then acc else
        if !(ups6d b0 c0 c1 c2 b2 b1) then acc else
        foldD4 (fun c4 acc =>
          if !(ups6d a3 b3 c3 c4 b4 a4) then acc else
          if !(ups6d b2 c2 c3 c4 b4 b3) then acc else
          foldD4 (fun c5 acc =>
            if !(ups6d a4 b4 c4 c5 b5 a5) then acc else
            if !(ups6d b3 c3 c4 c5 b5 b4) then acc else
            Trie4.merge Nat.add acc (singleton12 b0 c0 b1 c1 b2 c2 b3 c3 b4 c4 b5 c5 v)
          ) acc
        ) acc
      ) acc
    ) .empty
  | _ => .empty

lemma pairList6_inj {a b c d : Fin 6 → D4} :
    pairList6 a b = pairList6 c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    simp only [pairList6, List.cons.injEq, and_true] at h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨funext fun i => by fin_cases i <;> assumption,
           funext fun i => by fin_cases i <;> assumption⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma pairList6_length (a b : Fin 6 → D4) : (pairList6 a b).length = 12 := rfl

lemma sum_d4_eq (x : D4) (P : D4 → Bool) (v : ℕ) :
    (∑ c : D4, if P c = true then (if x = c then v else 0) else 0) =
      if P x = true then v else 0 := by
  have h : (∑ c : D4, if P c = true then (if x = c then v else 0) else 0) =
      ∑ c : D4, if c = x then (if P c = true then v else 0) else 0 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hxc : x = c <;> by_cases hpc : P c = true <;> simp [hxc, eq_comm, hpc]
  rw [h, Finset.sum_ite_eq' Finset.univ x (fun c => if P c = true then v else 0)]
  simp

lemma DepthOk.foldD4 {f : D4 → Trie4 ℕ → Trie4 ℕ} (hf : ∀ x t, DepthOk 12 t → DepthOk 12 (f x t))
    {t0 : Trie4 ℕ} (ht0 : DepthOk 12 t0) : DepthOk 12 (foldD4 f t0) :=
  hf _ _ (hf _ _ (hf _ _ (hf _ _ ht0)))

lemma DepthOk.ite_keep {k : ℕ} (c : Bool) (t1 t2 : Trie4 ℕ)
    (h1 : DepthOk k t1) (h2 : DepthOk k t2) : DepthOk k (if !c then t1 else t2) := by
  split_ifs <;> assumption

lemma DepthOk_step6_noAD (p : List D4) (v : ℕ) : DepthOk 12 (step6_noAD p v) := by
  match p with
  | [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5] =>
    unfold step6_noAD
    apply DepthOk.foldD4; intro c0 acc0 h0
    apply DepthOk.foldD4; intro c1 acc1 h1
    apply DepthOk.ite_keep _ _ _ h1
    apply DepthOk.foldD4; intro c2 acc2 h2
    apply DepthOk.ite_keep _ _ _ h2; apply DepthOk.ite_keep _ _ _ h2
    apply DepthOk.foldD4; intro c3 acc3 h3
    apply DepthOk.ite_keep _ _ _ h3; apply DepthOk.ite_keep _ _ _ h3
    apply DepthOk.foldD4; intro c4 acc4 h4
    apply DepthOk.ite_keep _ _ _ h4; apply DepthOk.ite_keep _ _ _ h4
    apply DepthOk.foldD4; intro c5 acc5 h5
    apply DepthOk.ite_keep _ _ _ h5; apply DepthOk.ite_keep _ _ _ h5
    exact DepthOk.merge h5 (DepthOk.singleton12 _ _ _ _ _ _ _ _ _ _ _ _ v)
    all_goals first | exact DepthOk.empty 12 | assumption
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    exact DepthOk.empty 12

lemma DepthOk_step6_c2 (p : List D4) (v : ℕ) : DepthOk 12 (step6_c2 p v) := by
  match p with
  | [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5] =>
    unfold step6_c2
    apply DepthOk.foldD4; intro c0 acc0 h0
    apply DepthOk.ite_keep _ _ _ h0
    apply DepthOk.foldD4; intro c2 acc2 h2
    apply DepthOk.ite_keep _ _ _ h2; apply DepthOk.ite_keep _ _ _ h2
    apply DepthOk.foldD4; intro c3 acc3 h3
    apply DepthOk.ite_keep _ _ _ h3; apply DepthOk.ite_keep _ _ _ h3
    apply DepthOk.foldD4; intro c4 acc4 h4
    apply DepthOk.ite_keep _ _ _ h4; apply DepthOk.ite_keep _ _ _ h4
    apply DepthOk.foldD4; intro c5 acc5 h5
    apply DepthOk.ite_keep _ _ _ h5; apply DepthOk.ite_keep _ _ _ h5
    exact DepthOk.merge h5 (DepthOk.singleton12 _ _ _ _ _ _ _ _ _ _ _ _ v)
    all_goals first | exact DepthOk.empty 12 | assumption
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    exact DepthOk.empty 12

lemma DepthOk_step6_c3 (p : List D4) (v : ℕ) : DepthOk 12 (step6_c3 p v) := by
  match p with
  | [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5] =>
    unfold step6_c3
    apply DepthOk.ite_empty
    apply DepthOk.foldD4; intro c0 acc0 h0
    apply DepthOk.ite_keep _ _ _ h0; apply DepthOk.ite_keep _ _ _ h0
    apply DepthOk.foldD4; intro c3 acc3 h3
    apply DepthOk.ite_keep _ _ _ h3; apply DepthOk.ite_keep _ _ _ h3
    apply DepthOk.foldD4; intro c4 acc4 h4
    apply DepthOk.ite_keep _ _ _ h4; apply DepthOk.ite_keep _ _ _ h4
    apply DepthOk.foldD4; intro c5 acc5 h5
    apply DepthOk.ite_keep _ _ _ h5; apply DepthOk.ite_keep _ _ _ h5
    exact DepthOk.merge h5 (DepthOk.singleton12 _ _ _ _ _ _ _ _ _ _ _ _ v)
    all_goals first | exact DepthOk.empty 12 | assumption
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    exact DepthOk.empty 12

lemma DepthOk_step6_cj (p : List D4) (v : ℕ) : DepthOk 12 (step6_cj p v) := by
  match p with
  | [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5] =>
    unfold step6_cj
    apply DepthOk.ite_empty
    apply DepthOk.foldD4; intro c1 acc1 h1
    apply DepthOk.ite_keep _ _ _ h1; apply DepthOk.ite_keep _ _ _ h1
    apply DepthOk.foldD4; intro c0 acc0 h0
    apply DepthOk.ite_keep _ _ _ h0; apply DepthOk.ite_keep _ _ _ h0
    apply DepthOk.foldD4; intro c4 acc4 h4
    apply DepthOk.ite_keep _ _ _ h4; apply DepthOk.ite_keep _ _ _ h4
    apply DepthOk.foldD4; intro c5 acc5 h5
    apply DepthOk.ite_keep _ _ _ h5; apply DepthOk.ite_keep _ _ _ h5
    exact DepthOk.merge h5 (DepthOk.singleton12 _ _ _ _ _ _ _ _ _ _ _ _ v)
    all_goals first | exact DepthOk.empty 12 | assumption
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    exact DepthOk.empty 12

lemma getPath_foldD4 {qs : List D4} (f : D4 → Trie4 ℕ → Trie4 ℕ) (w : D4 → ℕ)
    (hf : ∀ x t, DepthOk 12 t → DepthOk 12 (f x t) ∧ getPath qs (f x t) = getPath qs t + w x)
    (t0 : Trie4 ℕ) (ht0 : DepthOk 12 t0) :
    DepthOk 12 (foldD4 f t0) ∧ getPath qs (foldD4 f t0) = getPath qs t0 + ∑ x : D4, w x := by
  obtain ⟨h0, e0⟩ := hf .d0 t0 ht0
  obtain ⟨h1, e1⟩ := hf .d1 _ h0
  obtain ⟨h2, e2⟩ := hf .d2 _ h1
  obtain ⟨h3, e3⟩ := hf .d3 _ h2
  refine ⟨h3, ?_⟩
  dsimp only [foldD4]
  rw [e3, e2, e1, e0, ← foldD4_sum]
  ring

lemma sum_d4_ite_prop (x : D4) (P : D4 → Prop) [DecidablePred P] (v : ℕ) :
    (∑ c : D4, if c = x ∧ P c then v else 0) = if P x then v else 0 := by
  have h : (∑ c : D4, if c = x ∧ P c then v else 0) =
      ∑ c : D4, if c = x then (if P c then v else 0) else 0 := by
    refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp_all
  rw [h, Finset.sum_ite_eq' Finset.univ x (fun c => if P c then v else 0)]
  simp

lemma peel_ite2 (qs : List D4) (x : D4) (P1 P2 : D4 → Bool) (Q : D4 → Prop) [DecidablePred Q]
    (body : D4 → Trie4 ℕ → Trie4 ℕ) (v : ℕ)
    (hb : ∀ d t, DepthOk 12 t → DepthOk 12 (body d t) ∧
      getPath qs (body d t) = getPath qs t + if d = x ∧ Q d then v else 0) :
    ∀ t0, DepthOk 12 t0 →
      DepthOk 12 (foldD4 (fun d acc => if !(P1 d) then acc else if !(P2 d) then acc else body d acc) t0) ∧
      getPath qs (foldD4 (fun d acc => if !(P1 d) then acc else if !(P2 d) then acc else body d acc) t0) =
        getPath qs t0 + if P1 x = true ∧ P2 x = true ∧ Q x then v else 0 := by
  intro t0 ht0
  have h := getPath_foldD4 (qs := qs)
    (fun d acc => if !(P1 d) then acc else if !(P2 d) then acc else body d acc)
    (fun d => if d = x ∧ P1 d = true ∧ P2 d = true ∧ Q d then v else 0)
    (fun d acc hacc => by
      cases h1 : P1 d <;> cases h2 : P2 d
      · simp [hacc]
      · simp [hacc]
      · simp [hacc]
      · simpa [h1, h2] using hb d acc hacc)
    t0 ht0
  refine ⟨h.1, h.2.trans ?_⟩
  rw [sum_d4_ite_prop x (fun d => P1 d = true ∧ P2 d = true ∧ Q d) v]

lemma peel_ite1 (qs : List D4) (x : D4) (P1 : D4 → Bool) (Q : D4 → Prop) [DecidablePred Q]
    (body : D4 → Trie4 ℕ → Trie4 ℕ) (v : ℕ)
    (hb : ∀ d t, DepthOk 12 t → DepthOk 12 (body d t) ∧
      getPath qs (body d t) = getPath qs t + if d = x ∧ Q d then v else 0) :
    ∀ t0, DepthOk 12 t0 →
      DepthOk 12 (foldD4 (fun d acc => if !(P1 d) then acc else body d acc) t0) ∧
      getPath qs (foldD4 (fun d acc => if !(P1 d) then acc else body d acc) t0) =
        getPath qs t0 + if P1 x = true ∧ Q x then v else 0 := by
  simpa using peel_ite2 qs x P1 (fun _ => true) Q body v hb

lemma peel_plain (qs : List D4) (x : D4) (Q : D4 → Prop) [DecidablePred Q]
    (body : D4 → Trie4 ℕ → Trie4 ℕ) (v : ℕ)
    (hb : ∀ d t, DepthOk 12 t → DepthOk 12 (body d t) ∧
      getPath qs (body d t) = getPath qs t + if d = x ∧ Q d then v else 0) :
    ∀ t0, DepthOk 12 t0 →
      DepthOk 12 (foldD4 body t0) ∧
      getPath qs (foldD4 body t0) = getPath qs t0 + if Q x then v else 0 := by
  simpa using peel_ite2 qs x (fun _ => true) (fun _ => true) Q body v hb

lemma ite_eq_of_iff {P Q : Prop} [Decidable P] [Decidable Q] (v : ℕ) (h : P ↔ Q) :
    (if P then v else 0) = (if Q then v else 0) :=
  ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)

lemma foldD4_preserve {qs : List D4} (f : D4 → Trie4 ℕ → Trie4 ℕ)
    (hf : ∀ d t, DepthOk 12 t → DepthOk 12 (f d t) ∧ getPath qs (f d t) = getPath qs t)
    (t0 : Trie4 ℕ) (ht0 : DepthOk 12 t0) :
    DepthOk 12 (foldD4 f t0) ∧ getPath qs (foldD4 f t0) = getPath qs t0 := by
  have h := getPath_foldD4 (qs := qs) f (fun _ => 0) (fun d t ht => by simpa using hf d t ht) t0 ht0
  simpa using h

lemma ite1_preserve {qs : List D4} (p : Bool) (body acc : Trie4 ℕ)
    (hb : DepthOk 12 acc → DepthOk 12 body ∧ getPath qs body = getPath qs acc)
    (hacc : DepthOk 12 acc) :
    DepthOk 12 (if !p then acc else body) ∧ getPath qs (if !p then acc else body) = getPath qs acc := by
  cases p <;> simp [hacc, hb]

lemma ite2_preserve {qs : List D4} (p1 p2 : Bool) (body acc : Trie4 ℕ)
    (hb : DepthOk 12 acc → DepthOk 12 body ∧ getPath qs body = getPath qs acc)
    (hacc : DepthOk 12 acc) :
    DepthOk 12 (if !p1 then acc else if !p2 then acc else body) ∧
      getPath qs (if !p1 then acc else if !p2 then acc else body) = getPath qs acc := by
  cases p1 <;> cases p2 <;> simp [hacc, hb]

lemma peel_leaf_merge_pos (b c : Fin 6 → D4) (c0 c1 c2 c3 c4 c5 : D4) (v : ℕ) :
    ∀ acc, DepthOk 12 acc →
      DepthOk 12 (Trie4.merge Nat.add acc (singleton12 (b 0) c0 (b 1) c1 (b 2) c2 (b 3) c3 (b 4) c4 (b 5) c5 v)) ∧
      getPath (pairList6 b c) (Trie4.merge Nat.add acc (singleton12 (b 0) c0 (b 1) c1 (b 2) c2 (b 3) c3 (b 4) c4 (b 5) c5 v)) =
        getPath (pairList6 b c) acc +
          if c5 = c 5 ∧ c4 = c 4 ∧ c3 = c 3 ∧ c2 = c 2 ∧ c1 = c 1 ∧ c0 = c 0 then v else 0 := by
  intro acc hacc
  refine ⟨DepthOk.merge hacc (DepthOk.singleton12 _ _ _ _ _ _ _ _ _ _ _ _ v), ?_⟩
  rw [getPath_merge (pairList6 b c) hacc (DepthOk.singleton12 _ _ _ _ _ _ _ _ _ _ _ _ v),
      getPath_singleton12 (pairList6 b c) rfl]
  congr 1
  simp only [pairList6, List.cons.injEq, and_true, true_and]
  by_cases h0 : c0 = c 0 <;> by_cases h1 : c1 = c 1 <;> by_cases h2 : c2 = c 2 <;>
    by_cases h3 : c3 = c 3 <;> by_cases h4 : c4 = c 4 <;> by_cases h5 : c5 = c 5 <;>
    simp [h0, h1, h2, h3, h4, h5, eq_comm]

lemma peel_leaf_merge_neg {b b' : Fin 6 → D4} (hbb' : b ≠ b') (c : Fin 6 → D4)
    (c0 c1 c2 c3 c4 c5 : D4) (v : ℕ) :
    ∀ acc, DepthOk 12 acc →
      DepthOk 12 (Trie4.merge Nat.add acc (singleton12 (b 0) c0 (b 1) c1 (b 2) c2 (b 3) c3 (b 4) c4 (b 5) c5 v)) ∧
      getPath (pairList6 b' c) (Trie4.merge Nat.add acc (singleton12 (b 0) c0 (b 1) c1 (b 2) c2 (b 3) c3 (b 4) c4 (b 5) c5 v)) =
        getPath (pairList6 b' c) acc := by
  intro acc hacc
  refine ⟨DepthOk.merge hacc (DepthOk.singleton12 _ _ _ _ _ _ _ _ _ _ _ _ v), ?_⟩
  rw [getPath_merge (pairList6 b' c) hacc (DepthOk.singleton12 _ _ _ _ _ _ _ _ _ _ _ _ v),
      getPath_singleton12 (pairList6 b' c) rfl]
  have hne : pairList6 b' c ≠ [b 0, c0, b 1, c1, b 2, c2, b 3, c3, b 4, c4, b 5, c5] := by
    intro h
    simp only [pairList6, List.cons.injEq, and_true] at h
    exact hbb' (funext fun i => by fin_cases i <;> tauto)
  simp [hne]

lemma getPath_step6_noAD (a b b' c : Fin 6 → D4) (v : ℕ) :
    getPath (pairList6 b' c) (step6_noAD (pairList6 a b) v) =
      if b = b' ∧ okPair6 b' c = true ∧ okTriple6 a b' c = true then v else 0 := by
  change getPath (pairList6 b' c) (step6_noAD [a 0, b 0, a 1, b 1, a 2, b 2, a 3, b 3, a 4, b 4, a 5, b 5] v) = _
  unfold step6_noAD
  dsimp only
  by_cases hbb' : b = b'
  · subst hbb'
    have h5 := fun c0 c1 c2 c3 c4 => peel_ite2 (pairList6 b c) (c 5)
      (fun c5 => ups6d (a 4) (b 4) c4 c5 (b 5) (a 5))
      (fun c5 => ups6d (b 3) c3 c4 c5 (b 5) (b 4))
      (fun _ => c4 = c 4 ∧ c3 = c 3 ∧ c2 = c 2 ∧ c1 = c 1 ∧ c0 = c 0)
      (fun c5 acc => Trie4.merge Nat.add acc (singleton12 (b 0) c0 (b 1) c1 (b 2) c2 (b 3) c3 (b 4) c4 (b 5) c5 v))
      v (fun c5 acc hacc => peel_leaf_merge_pos b c c0 c1 c2 c3 c4 c5 v acc hacc)
    have h4 := fun c0 c1 c2 c3 => peel_ite2 (pairList6 b c) (c 4)
      (fun c4 => ups6d (a 3) (b 3) c3 c4 (b 4) (a 4))
      (fun c4 => ups6d (b 2) c2 c3 c4 (b 4) (b 3))
      (fun _ => c3 = c 3 ∧ c2 = c 2 ∧ c1 = c 1 ∧ c0 = c 0 ∧
         ups6d (a 4) (b 4) (c 4) (c 5) (b 5) (a 5) = true ∧ ups6d (b 3) c3 (c 4) (c 5) (b 5) (b 4) = true)
      _ v (fun c4 acc hacc => by
        have r := h5 c0 c1 c2 c3 c4 acc hacc
        exact ⟨r.1, r.2.trans (congrArg _ (ite_eq_of_iff v ⟨fun ⟨p1, p2, h4e, h3e, h2e, h1e, h0e⟩ => by subst h4e; exact ⟨rfl, h3e, h2e, h1e, h0e, p1, p2⟩,
          fun ⟨h4e, h3e, h2e, h1e, h0e, p1, p2⟩ => by subst h4e; exact ⟨p1, p2, rfl, h3e, h2e, h1e, h0e⟩⟩))⟩)
    have h3 := fun c0 c1 c2 => peel_ite2 (pairList6 b c) (c 3)
      (fun c3 => ups6d (a 2) (b 2) c2 c3 (b 3) (a 3))
      (fun c3 => ups6d (b 1) c1 c2 c3 (b 3) (b 2))
      (fun _ => c2 = c 2 ∧ c1 = c 1 ∧ c0 = c 0 ∧
         ups6d (a 3) (b 3) (c 3) (c 4) (b 4) (a 4) = true ∧ ups6d (b 2) c2 (c 3) (c 4) (b 4) (b 3) = true ∧
         ups6d (a 4) (b 4) (c 4) (c 5) (b 5) (a 5) = true ∧ ups6d (b 3) (c 3) (c 4) (c 5) (b 5) (b 4) = true)
      _ v (fun c3 acc hacc => by
        have r := h4 c0 c1 c2 c3 acc hacc
        exact ⟨r.1, r.2.trans (congrArg _ (ite_eq_of_iff v ⟨fun ⟨p1, p2, h3e, h2e, h1e, h0e, q⟩ => by subst h3e; exact ⟨rfl, h2e, h1e, h0e, p1, p2, q⟩,
          fun ⟨h3e, h2e, h1e, h0e, p1, p2, q⟩ => by subst h3e; exact ⟨p1, p2, rfl, h2e, h1e, h0e, q⟩⟩))⟩)
    have h2 := fun c0 c1 => peel_ite2 (pairList6 b c) (c 2)
      (fun c2 => ups6d (a 1) (b 1) c1 c2 (b 2) (a 2))
      (fun c2 => ups6d (b 0) c0 c1 c2 (b 2) (b 1))
      (fun _ => c1 = c 1 ∧ c0 = c 0 ∧
         ups6d (a 2) (b 2) (c 2) (c 3) (b 3) (a 3) = true ∧ ups6d (b 1) c1 (c 2) (c 3) (b 3) (b 2) = true ∧
         ups6d (a 3) (b 3) (c 3) (c 4) (b 4) (a 4) = true ∧ ups6d (b 2) (c 2) (c 3) (c 4) (b 4) (b 3) = true ∧
         ups6d (a 4) (b 4) (c 4) (c 5) (b 5) (a 5) = true ∧ ups6d (b 3) (c 3) (c 4) (c 5) (b 5) (b 4) = true)
      _ v (fun c2 acc hacc => by
        have r := h3 c0 c1 c2 acc hacc
        exact ⟨r.1, r.2.trans (congrArg _ (ite_eq_of_iff v ⟨fun ⟨p1, p2, h2e, h1e, h0e, q⟩ => by subst h2e; exact ⟨rfl, h1e, h0e, p1, p2, q⟩,
          fun ⟨h2e, h1e, h0e, p1, p2, q⟩ => by subst h2e; exact ⟨p1, p2, rfl, h1e, h0e, q⟩⟩))⟩)
    have h1 := fun c0 => peel_ite1 (pairList6 b c) (c 1)
      (fun c1 => ups6d (a 0) (b 0) c0 c1 (b 1) (a 1))
      (fun _ => c0 = c 0 ∧
         ups6d (a 1) (b 1) (c 1) (c 2) (b 2) (a 2) = true ∧ ups6d (b 0) c0 (c 1) (c 2) (b 2) (b 1) = true ∧
         ups6d (a 2) (b 2) (c 2) (c 3) (b 3) (a 3) = true ∧ ups6d (b 1) (c 1) (c 2) (c 3) (b 3) (b 2) = true ∧
         ups6d (a 3) (b 3) (c 3) (c 4) (b 4) (a 4) = true ∧ ups6d (b 2) (c 2) (c 3) (c 4) (b 4) (b 3) = true ∧
         ups6d (a 4) (b 4) (c 4) (c 5) (b 5) (a 5) = true ∧ ups6d (b 3) (c 3) (c 4) (c 5) (b 5) (b 4) = true)
      _ v (fun c1 acc hacc => by
        have r := h2 c0 c1 acc hacc
        exact ⟨r.1, r.2.trans (congrArg _ (ite_eq_of_iff v ⟨fun ⟨p1, p2, h1e, h0e, q⟩ => by subst h1e; exact ⟨rfl, h0e, p1, p2, q⟩,
          fun ⟨h1e, h0e, p1, p2, q⟩ => by subst h1e; exact ⟨p1, p2, rfl, h0e, q⟩⟩))⟩)
    have h0 := peel_plain (pairList6 b c) (c 0)
      (fun _ => ups6d (a 0) (b 0) (c 0) (c 1) (b 1) (a 1) = true ∧
         ups6d (a 1) (b 1) (c 1) (c 2) (b 2) (a 2) = true ∧ ups6d (b 0) (c 0) (c 1) (c 2) (b 2) (b 1) = true ∧
         ups6d (a 2) (b 2) (c 2) (c 3) (b 3) (a 3) = true ∧ ups6d (b 1) (c 1) (c 2) (c 3) (b 3) (b 2) = true ∧
         ups6d (a 3) (b 3) (c 3) (c 4) (b 4) (a 4) = true ∧ ups6d (b 2) (c 2) (c 3) (c 4) (b 4) (b 3) = true ∧
         ups6d (a 4) (b 4) (c 4) (c 5) (b 5) (a 5) = true ∧ ups6d (b 3) (c 3) (c 4) (c 5) (b 5) (b 4) = true)
      _ v (fun c0 acc hacc => by
        have r := h1 c0 acc hacc
        exact ⟨r.1, r.2.trans (congrArg _ (ite_eq_of_iff v ⟨fun ⟨p1, h0e, q⟩ => by subst h0e; exact ⟨rfl, p1, q⟩,
          fun ⟨h0e, p1, q⟩ => by subst h0e; exact ⟨p1, rfl, q⟩⟩))⟩)
      .empty (DepthOk.empty 12)
    rw [h0.2, getPath_empty, zero_add]
    refine ite_eq_of_iff v ?_
    simp only [okPair6, okTriple6, Bool.and_eq_true]
    tauto
  · have h5 := fun c0 c1 c2 c3 c4 => foldD4_preserve
      (fun c5 acc => if !(ups6d (a 4) (b 4) c4 c5 (b 5) (a 5)) then acc else
        if !(ups6d (b 3) c3 c4 c5 (b 5) (b 4)) then acc else
        Trie4.merge Nat.add acc (singleton12 (b 0) c0 (b 1) c1 (b 2) c2 (b 3) c3 (b 4) c4 (b 5) c5 v))
      (fun c5 acc hacc => ite2_preserve _ _ _ acc (fun h => peel_leaf_merge_neg hbb' c c0 c1 c2 c3 c4 c5 v acc h) hacc)
    have h4 := fun c0 c1 c2 c3 => foldD4_preserve
      (fun c4 acc => if !(ups6d (a 3) (b 3) c3 c4 (b 4) (a 4)) then acc else
        if !(ups6d (b 2) c2 c3 c4 (b 4) (b 3)) then acc else _)
      (fun c4 acc hacc => ite2_preserve _ _ _ acc (h5 c0 c1 c2 c3 c4 acc) hacc)
    have h3 := fun c0 c1 c2 => foldD4_preserve
      (fun c3 acc => if !(ups6d (a 2) (b 2) c2 c3 (b 3) (a 3)) then acc else
        if !(ups6d (b 1) c1 c2 c3 (b 3) (b 2)) then acc else _)
      (fun c3 acc hacc => ite2_preserve _ _ _ acc (h4 c0 c1 c2 c3 acc) hacc)
    have h2 := fun c0 c1 => foldD4_preserve
      (fun c2 acc => if !(ups6d (a 1) (b 1) c1 c2 (b 2) (a 2)) then acc else
        if !(ups6d (b 0) c0 c1 c2 (b 2) (b 1)) then acc else _)
      (fun c2 acc hacc => ite2_preserve _ _ _ acc (h3 c0 c1 c2 acc) hacc)
    have h1 := fun c0 => foldD4_preserve
      (fun c1 acc => if !(ups6d (a 0) (b 0) c0 c1 (b 1) (a 1)) then acc else _)
      (fun c1 acc hacc => ite1_preserve _ _ acc (h2 c0 c1 acc) hacc)
    have h0 := foldD4_preserve
      (fun c0 acc => _)
      (fun c0 acc hacc => h1 c0 acc hacc)
      .empty (DepthOk.empty 12)
    rw [h0.2, getPath_empty, if_neg (fun h => hbb' h.1)]

lemma getPath_step6_c2 (a b b' c : Fin 6 → D4) (v : ℕ) :
    getPath (pairList6 b' c) (step6_c2 (pairList6 a b) v) =
      if b = b' ∧ c 1 = b 2 ∧ okPair6 b' c = true ∧ okTriple6 a b' c = true then v else 0 := by
  change getPath (pairList6 b' c) (step6_c2 [a 0, b 0, a 1, b 1, a 2, b 2, a 3, b 3, a 4, b 4, a 5, b 5] v) = _
  unfold step6_c2
  dsimp only
  by_cases hbb' : b = b'
  · subst hbb'
    have h5 := fun c0 c2 c3 c4 => peel_ite2 (pairList6 b c) (c 5)
      (fun c5 => ups6d (a 4) (b 4) c4 c5 (b 5) (a 5))
      (fun c5 => ups6d (b 3) c3 c4 c5 (b 5) (b 4))
      (fun _ => c4 = c 4 ∧ c3 = c 3 ∧ c2 = c 2 ∧ b 2 = c 1 ∧ c0 = c 0)
      (fun c5 acc => Trie4.merge Nat.add acc (singleton12 (b 0) c0 (b 1) (b 2) (b 2) c2 (b 3) c3 (b 4) c4 (b 5) c5 v))
      v (fun c5 acc hacc => peel_leaf_merge_pos b c c0 (b 2) c2 c3 c4 c5 v acc hacc)
    have h4 := fun c0 c2 c3 => peel_ite2 (pairList6 b c) (c 4)
      (fun c4 => ups6d (a 3) (b 3) c3 c4 (b 4) (a 4))
      (fun c4 => ups6d (b 2) c2 c3 c4 (b 4) (b 3))
      (fun _ => c3 = c 3 ∧ c2 = c 2 ∧ b 2 = c 1 ∧ c0 = c 0 ∧
         ups6d (a 4) (b 4) (c 4) (c 5) (b 5) (a 5) = true ∧ ups6d (b 3) c3 (c 4) (c 5) (b 5) (b 4) = true)
      _ v (fun c4 acc hacc => by
        have r := h5 c0 c2 c3 c4 acc hacc
        exact ⟨r.1, r.2.trans (congrArg _ (ite_eq_of_iff v ⟨fun ⟨p1, p2, h4e, h3e, h2e, h1e, h0e⟩ => by subst h4e; exact ⟨rfl, h3e, h2e, h1e, h0e, p1, p2⟩,
          fun ⟨h4e, h3e, h2e, h1e, h0e, p1, p2⟩ => by subst h4e; exact ⟨p1, p2, rfl, h3e, h2e, h1e, h0e⟩⟩))⟩)
    have h3 := fun c0 c2 => peel_ite2 (pairList6 b c) (c 3)
      (fun c3 => ups6d (a 2) (b 2) c2 c3 (b 3) (a 3))
      (fun c3 => ups6d (b 1) (b 2) c2 c3 (b 3) (b 2))
      (fun _ => c2 = c 2 ∧ b 2 = c 1 ∧ c0 = c 0 ∧
         ups6d (a 3) (b 3) (c 3) (c 4) (b 4) (a 4) = true ∧ ups6d (b 2) c2 (c 3) (c 4) (b 4) (b 3) = true ∧
         ups6d (a 4) (b 4) (c 4) (c 5) (b 5) (a 5) = true ∧ ups6d (b 3) (c 3) (c 4) (c 5) (b 5) (b 4) = true)
      _ v (fun c3 acc hacc => by
        have r := h4 c0 c2 c3 acc hacc
        exact ⟨r.1, r.2.trans (congrArg _ (ite_eq_of_iff v ⟨fun ⟨p1, p2, h3e, h2e, h1e, h0e, q⟩ => by subst h3e; exact ⟨rfl, h2e, h1e, h0e, p1, p2, q⟩,
          fun ⟨h3e, h2e, h1e, h0e, p1, p2, q⟩ => by subst h3e; exact ⟨p1, p2, rfl, h2e, h1e, h0e, q⟩⟩))⟩)
    have h2 := fun c0 => peel_ite2 (pairList6 b c) (c 2)
      (fun c2 => ups6d (a 1) (b 1) (b 2) c2 (b 2) (a 2))
      (fun c2 => ups6d (b 0) c0 (b 2) c2 (b 2) (b 1))
      (fun _ => b 2 = c 1 ∧ c0 = c 0 ∧
         ups6d (a 2) (b 2) (c 2) (c 3) (b 3) (a 3) = true ∧ ups6d (b 1) (b 2) (c 2) (c 3) (b 3) (b 2) = true ∧
         ups6d (a 3) (b 3) (c 3) (c 4) (b 4) (a 4) = true ∧ ups6d (b 2) (c 2) (c 3) (c 4) (b 4) (b 3) = true ∧
         ups6d (a 4) (b 4) (c 4) (c 5) (b 5) (a 5) = true ∧ ups6d (b 3) (c 3) (c 4) (c 5) (b 5) (b 4) = true)
      _ v (fun c2 acc hacc => by
        have r := h3 c0 c2 acc hacc
        exact ⟨r.1, r.2.trans (congrArg _ (ite_eq_of_iff v ⟨fun ⟨p1, p2, h2e, h1e, h0e, q⟩ => by subst h2e; exact ⟨rfl, h1e, h0e, p1, p2, q⟩,
          fun ⟨h2e, h1e, h0e, p1, p2, q⟩ => by subst h2e; exact ⟨p1, p2, rfl, h1e, h0e, q⟩⟩))⟩)
    have h0 := peel_ite1 (pairList6 b c) (c 0)
      (fun c0 => ups6d (a 0) (b 0) c0 (b 2) (b 1) (a 1))
      (fun _ => b 2 = c 1 ∧
         ups6d (a 1) (b 1) (b 2) (c 2) (b 2) (a 2) = true ∧ ups6d (b 0) (c 0) (b 2) (c 2) (b 2) (b 1) = true ∧
         ups6d (a 2) (b 2) (c 2) (c 3) (b 3) (a 3) = true ∧ ups6d (b 1) (b 2) (c 2) (c 3) (b 3) (b 2) = true ∧
         ups6d (a 3) (b 3) (c 3) (c 4) (b 4) (a 4) = true ∧ ups6d (b 2) (c 2) (c 3) (c 4) (b 4) (b 3) = true ∧
         ups6d (a 4) (b 4) (c 4) (c 5) (b 5) (a 5) = true ∧ ups6d (b 3) (c 3) (c 4) (c 5) (b 5) (b 4) = true)
      _ v (fun c0 acc hacc => by
        have r := h2 c0 acc hacc
        exact ⟨r.1, r.2.trans (congrArg _ (ite_eq_of_iff v ⟨fun ⟨p1, p2, h1e, h0e, q⟩ => by subst h0e; exact ⟨rfl, h1e, p1, p2, q⟩,
          fun ⟨h0e, h1e, p1, p2, q⟩ => by subst h0e; exact ⟨p1, p2, h1e, rfl, q⟩⟩))⟩)
      .empty (DepthOk.empty 12)
    rw [h0.2, getPath_empty, zero_add]
    refine ite_eq_of_iff v ?_
    simp only [okPair6, okTriple6, Bool.and_eq_true, and_assoc]
    constructor
    · rintro ⟨h_a0, hc1, h_a1, h_b0, h_a2, h_b1, h_a3, h_b2, h_a4, h_b3⟩
      have hc1' := hc1.symm
      exact ⟨by simp, hc1',
        by rw [hc1']; exact h_b0, by rw [hc1']; exact h_b1, h_b2, h_b3,
        by rw [hc1']; exact h_a0, by rw [hc1']; exact h_a1, h_a2, h_a3, h_a4⟩
    · rintro ⟨_, hc1, h_b0, h_b1, h_b2, h_b3, h_a0, h_a1, h_a2, h_a3, h_a4⟩
      exact ⟨by have h := h_a0; rw [hc1] at h; exact h, hc1.symm,
        by have h := h_a1; rw [hc1] at h; exact h,
        by have h := h_b0; rw [hc1] at h; exact h, h_a2,
        by have h := h_b1; rw [hc1] at h; exact h, h_a3, h_b2, h_a4, h_b3⟩
  · have h5 := fun c0 c2 c3 c4 => foldD4_preserve
      (fun c5 acc => if !(ups6d (a 4) (b 4) c4 c5 (b 5) (a 5)) then acc else
        if !(ups6d (b 3) c3 c4 c5 (b 5) (b 4)) then acc else
        Trie4.merge Nat.add acc (singleton12 (b 0) c0 (b 1) (b 2) (b 2) c2 (b 3) c3 (b 4) c4 (b 5) c5 v))
      (fun c5 acc hacc => ite2_preserve _ _ _ acc (fun h => peel_leaf_merge_neg hbb' c c0 (b 2) c2 c3 c4 c5 v acc h) hacc)
    have h4 := fun c0 c2 c3 => foldD4_preserve
      (fun c4 acc => if !(ups6d (a 3) (b 3) c3 c4 (b 4) (a 4)) then acc else
        if !(ups6d (b 2) c2 c3 c4 (b 4) (b 3)) then acc else _)
      (fun c4 acc hacc => ite2_preserve _ _ _ acc (h5 c0 c2 c3 c4 acc) hacc)
    have h3 := fun c0 c2 => foldD4_preserve
      (fun c3 acc => if !(ups6d (a 2) (b 2) c2 c3 (b 3) (a 3)) then acc else
        if !(ups6d (b 1) (b 2) c2 c3 (b 3) (b 2)) then acc else _)
      (fun c3 acc hacc => ite2_preserve _ _ _ acc (h4 c0 c2 c3 acc) hacc)
    have h2 := fun c0 => foldD4_preserve
      (fun c2 acc => if !(ups6d (a 1) (b 1) (b 2) c2 (b 2) (a 2)) then acc else
        if !(ups6d (b 0) c0 (b 2) c2 (b 2) (b 1)) then acc else _)
      (fun c2 acc hacc => ite2_preserve _ _ _ acc (h3 c0 c2 acc) hacc)
    have h0 := foldD4_preserve
      (fun c0 acc => if !(ups6d (a 0) (b 0) c0 (b 2) (b 1) (a 1)) then acc else _)
      (fun c0 acc hacc => ite1_preserve _ _ acc (h2 c0 acc) hacc)
      .empty (DepthOk.empty 12)
    rw [h0.2, getPath_empty, if_neg (fun h => hbb' h.1)]

lemma getPath_step6_c3 (a b b' c : Fin 6 → D4) (v : ℕ) :
    getPath (pairList6 b' c) (step6_c3 (pairList6 a b) v) =
      if b = b' ∧ c 1 = b 2 ∧ c 2 = b 3 ∧ okPair6 b' c = true ∧ okTriple6 a b' c = true then v else 0 := by
  change getPath (pairList6 b' c) (step6_c3 [a 0, b 0, a 1, b 1, a 2, b 2, a 3, b 3, a 4, b 4, a 5, b 5] v) = _
  unfold step6_c3
  dsimp only
  by_cases hbb' : b = b'
  · subst hbb'
    by_cases hA1 : ups6d (a 1) (b 1) (b 2) (b 3) (b 2) (a 2) = true
    · simp only [hA1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h5 := fun c0 c3 c4 => peel_ite2 (pairList6 b c) (c 5)
        (fun c5 => ups6d (a 4) (b 4) c4 c5 (b 5) (a 5))
        (fun c5 => ups6d (b 3) c3 c4 c5 (b 5) (b 4))
        (fun _ => c4 = c 4 ∧ c3 = c 3 ∧ b 3 = c 2 ∧ b 2 = c 1 ∧ c0 = c 0)
        (fun c5 acc => Trie4.merge Nat.add acc (singleton12 (b 0) c0 (b 1) (b 2) (b 2) (b 3) (b 3) c3 (b 4) c4 (b 5) c5 v))
        v (fun c5 acc hacc => peel_leaf_merge_pos b c c0 (b 2) (b 3) c3 c4 c5 v acc hacc)
      have h4 := fun c0 c3 => peel_ite2 (pairList6 b c) (c 4)
        (fun c4 => ups6d (a 3) (b 3) c3 c4 (b 4) (a 4))
        (fun c4 => ups6d (b 2) (b 3) c3 c4 (b 4) (b 3))
        (fun _ => c3 = c 3 ∧ b 3 = c 2 ∧ b 2 = c 1 ∧ c0 = c 0 ∧
           ups6d (a 4) (b 4) (c 4) (c 5) (b 5) (a 5) = true ∧ ups6d (b 3) c3 (c 4) (c 5) (b 5) (b 4) = true)
        _ v (fun c4 acc hacc => by
          have r := h5 c0 c3 c4 acc hacc
          exact ⟨r.1, r.2.trans (congrArg _ (ite_eq_of_iff v ⟨fun ⟨p1, p2, h4e, h3e, h2e, h1e, h0e⟩ => by subst h4e; exact ⟨rfl, h3e, h2e, h1e, h0e, p1, p2⟩,
            fun ⟨h4e, h3e, h2e, h1e, h0e, p1, p2⟩ => by subst h4e; exact ⟨p1, p2, rfl, h3e, h2e, h1e, h0e⟩⟩))⟩)
      have h3 := fun c0 => peel_ite2 (pairList6 b c) (c 3)
        (fun c3 => ups6d (a 2) (b 2) (b 3) c3 (b 3) (a 3))
        (fun c3 => ups6d (b 1) (b 2) (b 3) c3 (b 3) (b 2))
        (fun _ => b 3 = c 2 ∧ b 2 = c 1 ∧ c0 = c 0 ∧
           ups6d (a 3) (b 3) (c 3) (c 4) (b 4) (a 4) = true ∧ ups6d (b 2) (b 3) (c 3) (c 4) (b 4) (b 3) = true ∧
           ups6d (a 4) (b 4) (c 4) (c 5) (b 5) (a 5) = true ∧ ups6d (b 3) (c 3) (c 4) (c 5) (b 5) (b 4) = true)
        _ v (fun c3 acc hacc => by
          have r := h4 c0 c3 acc hacc
          exact ⟨r.1, r.2.trans (congrArg _ (ite_eq_of_iff v ⟨fun ⟨p1, p2, h3e, h2e, h1e, h0e, q⟩ => by subst h3e; exact ⟨rfl, h2e, h1e, h0e, p1, p2, q⟩,
            fun ⟨h3e, h2e, h1e, h0e, p1, p2, q⟩ => by subst h3e; exact ⟨p1, p2, rfl, h2e, h1e, h0e, q⟩⟩))⟩)
      have h0 := peel_ite2 (pairList6 b c) (c 0)
        (fun c0 => ups6d (a 0) (b 0) c0 (b 2) (b 1) (a 1))
        (fun c0 => ups6d (b 0) c0 (b 2) (b 3) (b 2) (b 1))
        (fun _ => b 3 = c 2 ∧ b 2 = c 1 ∧
           ups6d (a 2) (b 2) (b 3) (c 3) (b 3) (a 3) = true ∧ ups6d (b 1) (b 2) (b 3) (c 3) (b 3) (b 2) = true ∧
           ups6d (a 3) (b 3) (c 3) (c 4) (b 4) (a 4) = true ∧ ups6d (b 2) (b 3) (c 3) (c 4) (b 4) (b 3) = true ∧
           ups6d (a 4) (b 4) (c 4) (c 5) (b 5) (a 5) = true ∧ ups6d (b 3) (c 3) (c 4) (c 5) (b 5) (b 4) = true)
        _ v (fun c0 acc hacc => by
          have r := h3 c0 acc hacc
          exact ⟨r.1, r.2.trans (congrArg _ (ite_eq_of_iff v ⟨fun ⟨p1, p2, h2e, h1e, h0e, q⟩ => by subst h0e; exact ⟨rfl, h2e, h1e, p1, p2, q⟩,
            fun ⟨h0e, h2e, h1e, p1, p2, q⟩ => by subst h0e; exact ⟨p1, p2, h2e, h1e, rfl, q⟩⟩))⟩)
        .empty (DepthOk.empty 12)
      rw [h0.2, getPath_empty, zero_add]
      refine ite_eq_of_iff v ?_
      simp only [okPair6, okTriple6, Bool.and_eq_true, and_assoc]
      constructor
      · rintro ⟨h_a0, h_b0, hc2, hc1, h_a2, h_b1, h_a3, h_b2, h_a4, h_b3⟩
        have hc1' := hc1.symm; have hc2' := hc2.symm
        exact ⟨by simp, hc1', hc2',
          by rw [hc1', hc2']; exact h_b0, by rw [hc1', hc2']; exact h_b1, by rw [hc2']; exact h_b2, h_b3,
          by rw [hc1']; exact h_a0, by rw [hc1', hc2']; exact hA1, by rw [hc2']; exact h_a2, h_a3, h_a4⟩
      · rintro ⟨_, hc1, hc2, h_b0, h_b1, h_b2, h_b3, h_a0, _, h_a2, h_a3, h_a4⟩
        exact ⟨by have h := h_a0; rw [hc1] at h; exact h,
          by have h := h_b0; rw [hc1, hc2] at h; exact h, hc2.symm, hc1.symm,
          by have h := h_a2; rw [hc2] at h; exact h,
          by have h := h_b1; rw [hc1, hc2] at h; exact h, h_a3,
          by have h := h_b2; rw [hc2] at h; exact h, h_a4, h_b3⟩
    · simp only [hA1, Bool.not_false, ↓reduceIte, getPath_empty]
      symm; apply if_neg
      rintro ⟨_, hc1, hc2, _, hT⟩
      simp only [okTriple6, Bool.and_eq_true, and_assoc] at hT
      rcases hT with ⟨_, h_a1, _⟩
      rw [hc1, hc2] at h_a1
      exact hA1 h_a1
  · by_cases hA1 : ups6d (a 1) (b 1) (b 2) (b 3) (b 2) (a 2) = true
    · simp only [hA1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h5 := fun c0 c3 c4 => foldD4_preserve
        (fun c5 acc => if !(ups6d (a 4) (b 4) c4 c5 (b 5) (a 5)) then acc else
          if !(ups6d (b 3) c3 c4 c5 (b 5) (b 4)) then acc else
          Trie4.merge Nat.add acc (singleton12 (b 0) c0 (b 1) (b 2) (b 2) (b 3) (b 3) c3 (b 4) c4 (b 5) c5 v))
        (fun c5 acc hacc => ite2_preserve _ _ _ acc (fun h => peel_leaf_merge_neg hbb' c c0 (b 2) (b 3) c3 c4 c5 v acc h) hacc)
      have h4 := fun c0 c3 => foldD4_preserve
        (fun c4 acc => if !(ups6d (a 3) (b 3) c3 c4 (b 4) (a 4)) then acc else
          if !(ups6d (b 2) (b 3) c3 c4 (b 4) (b 3)) then acc else _)
        (fun c4 acc hacc => ite2_preserve _ _ _ acc (h5 c0 c3 c4 acc) hacc)
      have h3 := fun c0 => foldD4_preserve
        (fun c3 acc => if !(ups6d (a 2) (b 2) (b 3) c3 (b 3) (a 3)) then acc else
          if !(ups6d (b 1) (b 2) (b 3) c3 (b 3) (b 2)) then acc else _)
        (fun c3 acc hacc => ite2_preserve _ _ _ acc (h4 c0 c3 acc) hacc)
      have h0 := foldD4_preserve
        (fun c0 acc => if !(ups6d (a 0) (b 0) c0 (b 2) (b 1) (a 1)) then acc else
          if !(ups6d (b 0) c0 (b 2) (b 3) (b 2) (b 1)) then acc else _)
        (fun c0 acc hacc => ite2_preserve _ _ _ acc (h3 c0 acc) hacc)
        .empty (DepthOk.empty 12)
      rw [h0.2, getPath_empty, if_neg (fun h => hbb' h.1)]
    · simp only [hA1, Bool.not_false, ↓reduceIte, getPath_empty]
      exact (if_neg (fun h => hbb' h.1)).symm

lemma getPath_step6_cj (a b b' c : Fin 6 → D4) (v : ℕ) :
    getPath (pairList6 b' c) (step6_cj (pairList6 a b) v) =
      if b = b' ∧ c 2 = b 3 ∧ c 3 = b 4 ∧ okPair6 b' c = true ∧ okTriple6 a b' c = true then v else 0 := by
  change getPath (pairList6 b' c) (step6_cj [a 0, b 0, a 1, b 1, a 2, b 2, a 3, b 3, a 4, b 4, a 5, b 5] v) = _
  unfold step6_cj
  dsimp only
  by_cases hbb' : b = b'
  · subst hbb'
    by_cases hA2 : ups6d (a 2) (b 2) (b 3) (b 4) (b 3) (a 3) = true
    · simp only [hA2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h5 := fun c1 c0 c4 => peel_ite2 (pairList6 b c) (c 5)
        (fun c5 => ups6d (a 4) (b 4) c4 c5 (b 5) (a 5))
        (fun c5 => ups6d (b 3) (b 4) c4 c5 (b 5) (b 4))
        (fun _ => c4 = c 4 ∧ b 4 = c 3 ∧ b 3 = c 2 ∧ c1 = c 1 ∧ c0 = c 0)
        (fun c5 acc => Trie4.merge Nat.add acc (singleton12 (b 0) c0 (b 1) c1 (b 2) (b 3) (b 3) (b 4) (b 4) c4 (b 5) c5 v))
        v (fun c5 acc hacc => peel_leaf_merge_pos b c c0 c1 (b 3) (b 4) c4 c5 v acc hacc)
      have h4 := fun c1 c0 => peel_ite2 (pairList6 b c) (c 4)
        (fun c4 => ups6d (a 3) (b 3) (b 4) c4 (b 4) (a 4))
        (fun c4 => ups6d (b 2) (b 3) (b 4) c4 (b 4) (b 3))
        (fun _ => b 4 = c 3 ∧ b 3 = c 2 ∧ c1 = c 1 ∧ c0 = c 0 ∧
           ups6d (a 4) (b 4) (c 4) (c 5) (b 5) (a 5) = true ∧ ups6d (b 3) (b 4) (c 4) (c 5) (b 5) (b 4) = true)
        _ v (fun c4 acc hacc => by
          have r := h5 c1 c0 c4 acc hacc
          exact ⟨r.1, r.2.trans (congrArg _ (ite_eq_of_iff v ⟨fun ⟨p1, p2, h4e, h3e, h2e, h1e, h0e⟩ => by subst h4e; exact ⟨rfl, h3e, h2e, h1e, h0e, p1, p2⟩,
            fun ⟨h4e, h3e, h2e, h1e, h0e, p1, p2⟩ => by subst h4e; exact ⟨p1, p2, rfl, h3e, h2e, h1e, h0e⟩⟩))⟩)
      have h0 := fun c1 => peel_ite2 (pairList6 b c) (c 0)
        (fun c0 => ups6d (a 0) (b 0) c0 c1 (b 1) (a 1))
        (fun c0 => ups6d (b 0) c0 c1 (b 3) (b 2) (b 1))
        (fun _ => b 4 = c 3 ∧ b 3 = c 2 ∧ c1 = c 1 ∧
           ups6d (a 3) (b 3) (b 4) (c 4) (b 4) (a 4) = true ∧ ups6d (b 2) (b 3) (b 4) (c 4) (b 4) (b 3) = true ∧
           ups6d (a 4) (b 4) (c 4) (c 5) (b 5) (a 5) = true ∧ ups6d (b 3) (b 4) (c 4) (c 5) (b 5) (b 4) = true)
        _ v (fun c0 acc hacc => by
          have r := h4 c1 c0 acc hacc
          exact ⟨r.1, r.2.trans (congrArg _ (ite_eq_of_iff v ⟨fun ⟨p1, p2, h3e, h2e, h1e, h0e, q⟩ => by subst h0e; exact ⟨rfl, h3e, h2e, h1e, p1, p2, q⟩,
            fun ⟨h0e, h3e, h2e, h1e, p1, p2, q⟩ => by subst h0e; exact ⟨p1, p2, h3e, h2e, h1e, rfl, q⟩⟩))⟩)
      have h1 := peel_ite2 (pairList6 b c) (c 1)
        (fun c1 => ups6d (a 1) (b 1) c1 (b 3) (b 2) (a 2))
        (fun c1 => ups6d (b 1) c1 (b 3) (b 4) (b 3) (b 2))
        (fun _ => b 4 = c 3 ∧ b 3 = c 2 ∧
           ups6d (a 0) (b 0) (c 0) (c 1) (b 1) (a 1) = true ∧ ups6d (b 0) (c 0) (c 1) (b 3) (b 2) (b 1) = true ∧
           ups6d (a 3) (b 3) (b 4) (c 4) (b 4) (a 4) = true ∧ ups6d (b 2) (b 3) (b 4) (c 4) (b 4) (b 3) = true ∧
           ups6d (a 4) (b 4) (c 4) (c 5) (b 5) (a 5) = true ∧ ups6d (b 3) (b 4) (c 4) (c 5) (b 5) (b 4) = true)
        _ v (fun c1 acc hacc => by
          have r := h0 c1 acc hacc
          exact ⟨r.1, r.2.trans (congrArg _ (ite_eq_of_iff v ⟨fun ⟨p1, p2, h3e, h2e, h1e, q⟩ => by subst h1e; exact ⟨rfl, h3e, h2e, p1, p2, q⟩,
            fun ⟨h1e, h3e, h2e, p1, p2, q⟩ => by subst h1e; exact ⟨p1, p2, h3e, h2e, rfl, q⟩⟩))⟩)
        .empty (DepthOk.empty 12)
      rw [h1.2, getPath_empty, zero_add]
      refine ite_eq_of_iff v ?_
      simp only [okPair6, okTriple6, Bool.and_eq_true, and_assoc]
      constructor
      · rintro ⟨h_a1, h_b1, hc3, hc2, h_a0, h_b0, h_a3, h_b2, h_a4, h_b3⟩
        have hc2' := hc2.symm; have hc3' := hc3.symm
        exact ⟨by simp, hc2', hc3',
          by rw [hc2']; exact h_b0, by rw [hc2', hc3']; exact h_b1, by rw [hc2', hc3']; exact h_b2, by rw [hc3']; exact h_b3,
          h_a0, by rw [hc2']; exact h_a1, by rw [hc2', hc3']; exact hA2, by rw [hc3']; exact h_a3, h_a4⟩
      · rintro ⟨_, hc2, hc3, h_b0, h_b1, h_b2, h_b3, h_a0, h_a1, _, h_a3, h_a4⟩
        exact ⟨by have h := h_a1; rw [hc2] at h; exact h,
          by have h := h_b1; rw [hc2, hc3] at h; exact h, hc3.symm, hc2.symm,
          h_a0, by have h := h_b0; rw [hc2] at h; exact h,
          by have h := h_a3; rw [hc3] at h; exact h,
          by have h := h_b2; rw [hc2, hc3] at h; exact h, h_a4,
          by have h := h_b3; rw [hc3] at h; exact h⟩
    · simp only [hA2, Bool.not_false, ↓reduceIte, getPath_empty]
      symm; apply if_neg
      rintro ⟨_, hc2, hc3, _, hT⟩
      simp only [okTriple6, Bool.and_eq_true, and_assoc] at hT
      rcases hT with ⟨_, _, h_a2, _⟩
      rw [hc2, hc3] at h_a2
      exact hA2 h_a2
  · by_cases hA2 : ups6d (a 2) (b 2) (b 3) (b 4) (b 3) (a 3) = true
    · simp only [hA2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h5 := fun c1 c0 c4 => foldD4_preserve
        (fun c5 acc => if !(ups6d (a 4) (b 4) c4 c5 (b 5) (a 5)) then acc else
          if !(ups6d (b 3) (b 4) c4 c5 (b 5) (b 4)) then acc else
          Trie4.merge Nat.add acc (singleton12 (b 0) c0 (b 1) c1 (b 2) (b 3) (b 3) (b 4) (b 4) c4 (b 5) c5 v))
        (fun c5 acc hacc => ite2_preserve _ _ _ acc (fun h => peel_leaf_merge_neg hbb' c c0 c1 (b 3) (b 4) c4 c5 v acc h) hacc)
      have h4 := fun c1 c0 => foldD4_preserve
        (fun c4 acc => if !(ups6d (a 3) (b 3) (b 4) c4 (b 4) (a 4)) then acc else
          if !(ups6d (b 2) (b 3) (b 4) c4 (b 4) (b 3)) then acc else _)
        (fun c4 acc hacc => ite2_preserve _ _ _ acc (h5 c1 c0 c4 acc) hacc)
      have h0 := fun c1 => foldD4_preserve
        (fun c0 acc => if !(ups6d (a 0) (b 0) c0 c1 (b 1) (a 1)) then acc else
          if !(ups6d (b 0) c0 c1 (b 3) (b 2) (b 1)) then acc else _)
        (fun c0 acc hacc => ite2_preserve _ _ _ acc (h4 c1 c0 acc) hacc)
      have h1 := foldD4_preserve
        (fun c1 acc => if !(ups6d (a 1) (b 1) c1 (b 3) (b 2) (a 2)) then acc else
          if !(ups6d (b 1) c1 (b 3) (b 4) (b 3) (b 2)) then acc else _)
        (fun c1 acc hacc => ite2_preserve _ _ _ acc (h0 c1 acc) hacc)
        .empty (DepthOk.empty 12)
      rw [h1.2, getPath_empty, if_neg (fun h => hbb' h.1)]
    · simp only [hA2, Bool.not_false, ↓reduceIte, getPath_empty]
      exact (if_neg (fun h => hbb' h.1)).symm

-- ============================================================
-- Part 2 of scratch test: R = 6 DP definitions, prefix card,
-- join6 equivalence (C = 6..13), and C >= 14 middle-belt bridge
-- ============================================================

def dpNoAD_2 : Trie4 ℕ := mapMergePath 12 [] step6_noAD init6x2
def dpNoAD_3 : Trie4 ℕ := mapMergePath 12 [] step6_noAD dpNoAD_2

def dpAD_2 : Trie4 ℕ := mapMergePath 12 [] step6_c2 init6x2
def dpAD_3 : Trie4 ℕ := mapMergePath 12 [] step6_c3 dpAD_2
def dpAD_4 : Trie4 ℕ := mapMergePath 12 [] step6_cj dpAD_3
def dpAD_5 : Trie4 ℕ := mapMergePath 12 [] step6_cj dpAD_4
def dpAD_6 : Trie4 ℕ := mapMergePath 12 [] step6_cj dpAD_5
def dpAD_7 : Trie4 ℕ := mapMergePath 12 [] step6_cj dpAD_6

def getPair12 (t : Trie4 ℕ) (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : D4) : ℕ :=
  ((((((((((((t.get1 a0).get1 b0).get1 a1).get1 b1).get1 a2).get1 b2).get1 a3).get1 b3).get1 a4).get1 b4).get1 a5).get1 b5).getLeaf 0

lemma getPair12_eq_getPath (t : Trie4 ℕ) (a b : Fin 6 → D4) :
    getPair12 t (a 0) (b 0) (a 1) (b 1) (a 2) (b 2) (a 3) (b 3) (a 4) (b 4) (a 5) (b 5) =
      getPath (pairList6 a b) t := rfl

def join6_rv (tR : Trie4 ℕ) (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : D4) : ℕ :=
  foldD4 (fun k acc => acc + getPair12 tR
    (k.sub4 b5) (k.sub4 a5)
    (k.sub4 b4) (k.sub4 a4)
    (k.sub4 b3) (k.sub4 a3)
    (k.sub4 b2) (k.sub4 a2)
    (k.sub4 b1) (k.sub4 a1)
    (k.sub4 b0) (k.sub4 a0)) 0

def join6_fn (tR : Trie4 ℕ) : List D4 → ℕ → ℕ
  | [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5], v =>
    v * join6_rv tR a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5
  | _, _ => 0

lemma join6_fn_zero (tR : Trie4 ℕ) (p : List D4) : join6_fn tR p 0 = 0 := by
  unfold join6_fn
  split <;> simp

def join6 (tL tR : Trie4 ℕ) : ℕ :=
  4 * sumTrieWithPath 12 [] (join6_fn tR) tL

def sumLeftEnd (t : Trie4 ℕ) : ℕ :=
  sumTrieWithPath 12 [] (fun p v =>
    match p with
    | [_a0, b0, _a1, b1, _a2, b2, _a3, b3, _a4, b4, _a5, b5] =>
      if b0 == b1 && b1 == b2 && b3 == b4 && b4 == b5 && b2 != b3 then
        v * (b3.sub4 b2).toNat
      else 0
    | _ => 0) t

lemma qs_eq_pairList6 (qs : List D4) (hqs : qs.length = 12) :
    ∃ a b : Fin 6 → D4, qs = pairList6 a b := by
  rcases qs with _ | ⟨a0, _ | ⟨b0, _ | ⟨a1, _ | ⟨b1, _ | ⟨a2, _ | ⟨b2,
    _ | ⟨a3, _ | ⟨b3, _ | ⟨a4, _ | ⟨b4, _ | ⟨a5, _ | ⟨b5, t⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hqs
  cases hqs
  refine ⟨fun i => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5,
          fun i => match i with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5, rfl⟩

def pairVecEquiv : (Fin 6 → D4) × (Fin 6 → D4) ≃ (Fin 12 → D4) where
  toFun ab i := if i.val % 2 = 0 then ab.1 ⟨i.val / 2, by omega⟩ else ab.2 ⟨i.val / 2, by omega⟩
  invFun ps := (fun j => ps ⟨2 * j.val, by omega⟩, fun j => ps ⟨2 * j.val + 1, by omega⟩)
  left_inv ab := by
    ext j <;> fin_cases j <;> rfl
  right_inv ps := by
    ext i
    fin_cases i <;> rfl

lemma ofFn_pairVecEquiv (a b : Fin 6 → D4) :
    List.ofFn (pairVecEquiv (a, b)) = pairList6 a b := by
  simp [List.ofFn_succ, pairList6, pairVecEquiv]

lemma sumTrieWithPath_pair (t : Trie4 ℕ) (ht : DepthOk 12 t) (f : List D4 → ℕ → ℕ)
    (hf0 : ∀ p, f p 0 = 0) :
    sumTrieWithPath 12 [] f t =
      ∑ a : Fin 6 → D4, ∑ b : Fin 6 → D4, f (pairList6 a b) (getPath (pairList6 a b) t) := by
  rw [sumTrieWithPath_eq 12 [] f hf0 t ht]
  simp only [List.reverse_nil, List.nil_append]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv pairVecEquiv.symm _ _ fun ps => ?_
  have h : pairList6 (pairVecEquiv.symm ps).1 (pairVecEquiv.symm ps).2 = List.ofFn ps := by
    simpa [Equiv.apply_symm_apply] using (ofFn_pairVecEquiv (pairVecEquiv.symm ps).1 (pairVecEquiv.symm ps).2).symm
  rw [h]

lemma mapMergePath_pair (g : List D4 → ℕ → Trie4 ℕ)
    (hgD : ∀ p v, DepthOk 12 (g p v))
    (hgL : ∀ p v qs, qs.length = 12 → getPath qs (g p v) = v * getPath qs (g p 1))
    (t : Trie4 ℕ) (ht : DepthOk 12 t) :
    DepthOk 12 (mapMergePath 12 [] g t) ∧
    ∀ b' c : Fin 6 → D4,
      getPath (pairList6 b' c) (mapMergePath 12 [] g t) =
        ∑ a : Fin 6 → D4, ∑ b : Fin 6 → D4,
          getPath (pairList6 a b) t * getPath (pairList6 b' c) (g (pairList6 a b) 1) := by
  obtain ⟨hd, he⟩ := mapMergePath_spec 12 12 [] g hgD hgL t ht
  refine ⟨hd, fun b' c => ?_⟩
  rw [he (pairList6 b' c) rfl]
  simp only [List.reverse_nil, List.nil_append]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv pairVecEquiv.symm _ _ fun ps => ?_
  have h : pairList6 (pairVecEquiv.symm ps).1 (pairVecEquiv.symm ps).2 = List.ofFn ps := by
    simpa [Equiv.apply_symm_apply] using (ofFn_pairVecEquiv (pairVecEquiv.symm ps).1 (pairVecEquiv.symm ps).2).symm
  rw [h]

lemma step6_hom_of (step : List D4 → ℕ → Trie4 ℕ)
    (h12 : ∀ a b b' c v,
      getPath (pairList6 b' c) (step (pairList6 a b) v) =
        v * getPath (pairList6 b' c) (step (pairList6 a b) 1))
    (hempty : ∀ p v, p.length ≠ 12 → step p v = .empty)
    (p : List D4) (v : ℕ) (qs : List D4) (hqs : qs.length = 12) :
    getPath qs (step p v) = v * getPath qs (step p 1) := by
  obtain ⟨b', c, rfl⟩ := qs_eq_pairList6 qs hqs
  by_cases hp : p.length = 12
  · obtain ⟨a, b, rfl⟩ := qs_eq_pairList6 p hp
    exact h12 a b b' c v
  · rw [hempty p v hp, hempty p 1 hp, getPath_empty, mul_zero]

lemma step6_noAD_hom (p : List D4) (v : ℕ) (qs : List D4) (hqs : qs.length = 12) :
    getPath qs (step6_noAD p v) = v * getPath qs (step6_noAD p 1) :=
  step6_hom_of step6_noAD
    (fun a b b' c v => by rw [getPath_step6_noAD, getPath_step6_noAD]; split_ifs <;> ring)
    (fun p v hp => by unfold step6_noAD; split <;> first | exact absurd rfl hp | rfl)
    p v qs hqs

lemma step6_c2_hom (p : List D4) (v : ℕ) (qs : List D4) (hqs : qs.length = 12) :
    getPath qs (step6_c2 p v) = v * getPath qs (step6_c2 p 1) :=
  step6_hom_of step6_c2
    (fun a b b' c v => by rw [getPath_step6_c2, getPath_step6_c2]; split_ifs <;> ring)
    (fun p v hp => by unfold step6_c2; split <;> first | exact absurd rfl hp | rfl)
    p v qs hqs

lemma step6_c3_hom (p : List D4) (v : ℕ) (qs : List D4) (hqs : qs.length = 12) :
    getPath qs (step6_c3 p v) = v * getPath qs (step6_c3 p 1) :=
  step6_hom_of step6_c3
    (fun a b b' c v => by rw [getPath_step6_c3, getPath_step6_c3]; split_ifs <;> ring)
    (fun p v hp => by unfold step6_c3; split <;> first | exact absurd rfl hp | rfl)
    p v qs hqs

lemma step6_cj_hom (p : List D4) (v : ℕ) (qs : List D4) (hqs : qs.length = 12) :
    getPath qs (step6_cj p v) = v * getPath qs (step6_cj p 1) :=
  step6_hom_of step6_cj
    (fun a b b' c v => by rw [getPath_step6_cj, getPath_step6_cj]; split_ifs <;> ring)
    (fun p v hp => by unfold step6_cj; split <;> first | exact absurd rfl hp | rfl)
    p v qs hqs

def adStepCond (adMode : ℕ) (j : ℕ) (b c : Fin 6 → D4) : Prop :=
  if adMode = 0 ∨ j = 0 then True
  else if j = 1 then c 1 = b 2
  else if j = 2 then c 1 = b 2 ∧ c 2 = b 3
  else c 2 = b 3 ∧ c 3 = b 4

instance (adMode j : ℕ) (b c : Fin 6 → D4) : Decidable (adStepCond adMode j b c) := by
  unfold adStepCond
  infer_instance

def GoodCols6 (adMode : ℕ) (k : ℕ) (g : Fin (k + 1) → Fin 6 → D4) : Prop :=
  g 0 0 = .d0 ∧
  (∀ j : ℕ, (hj : j < k) → okPair6 (g ⟨j, by omega⟩) (g ⟨j + 1, by omega⟩) = true) ∧
  (∀ j : ℕ, (hj : j + 1 < k) →
    okTriple6 (g ⟨j, by omega⟩) (g ⟨j + 1, by omega⟩) (g ⟨j + 2, by omega⟩) = true) ∧
  (∀ j : ℕ, (hj : j < k) → adStepCond adMode j (g ⟨j, by omega⟩) (g ⟨j + 1, by omega⟩))

open Classical in
lemma step_card_eq (adMode k : ℕ) (hk : 1 ≤ k) (t : Trie4 ℕ)
    (hspec : ∀ a b : Fin 6 → D4, getPath (pairList6 a b) t =
      Fintype.card { g : Fin (k + 1) → Fin 6 → D4 //
        GoodCols6 adMode k g ∧ g ⟨k - 1, by omega⟩ = a ∧ g ⟨k, by omega⟩ = b })
    (step : List D4 → ℕ → Trie4 ℕ) (htD : DepthOk 12 t)
    (hgD : ∀ p v, DepthOk 12 (step p v))
    (hgL : ∀ p v qs, qs.length = 12 → getPath qs (step p v) = v * getPath qs (step p 1))
    (hstep : ∀ a b b' c : Fin 6 → D4,
      getPath (pairList6 b' c) (step (pairList6 a b) 1) =
        if b = b' ∧ adStepCond adMode k b' c ∧ okPair6 b' c = true ∧ okTriple6 a b' c = true then 1 else 0) :
    DepthOk 12 (mapMergePath 12 [] step t) ∧
    ∀ b c : Fin 6 → D4,
      getPath (pairList6 b c) (mapMergePath 12 [] step t) =
        Fintype.card { g : Fin (k + 2) → Fin 6 → D4 //
          GoodCols6 adMode (k + 1) g ∧ g ⟨k, by omega⟩ = b ∧ g ⟨k + 1, by omega⟩ = c } := by
  obtain ⟨hd, he⟩ := mapMergePath_pair step hgD hgL t htD
  refine ⟨hd, fun b' c => ?_⟩
  rw [he b' c]
  have hsum : (∑ a : Fin 6 → D4, ∑ b : Fin 6 → D4,
      getPath (pairList6 a b) t * getPath (pairList6 b' c) (step (pairList6 a b) 1)) =
      ∑ a : Fin 6 → D4,
        if adStepCond adMode k b' c ∧ okPair6 b' c = true ∧ okTriple6 a b' c = true
        then getPath (pairList6 a b') t else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : (∑ b : Fin 6 → D4, getPath (pairList6 a b) t *
        getPath (pairList6 b' c) (step (pairList6 a b) 1)) =
        ∑ b : Fin 6 → D4, if b = b' then (if adStepCond adMode k b' c ∧ okPair6 b' c = true ∧ okTriple6 a b' c = true
          then getPath (pairList6 a b) t else 0) else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hstep a b b' c]
      by_cases hbb' : b = b'
      · subst hbb'
        by_cases hcond : adStepCond adMode k b c ∧ okPair6 b c = true ∧ okTriple6 a b c = true
        · simp [hcond]
        · simp [hcond]
      · have hbb'' : b' ≠ b := Ne.symm hbb'
        simp [hbb', hbb'']
    rw [hinner, Finset.sum_ite_eq' Finset.univ b' _]
    simp
  rw [hsum]
  let E : { g : Fin (k + 2) → Fin 6 → D4 //
      GoodCols6 adMode (k + 1) g ∧ g ⟨k, by omega⟩ = b' ∧ g ⟨k + 1, by omega⟩ = c } ≃
      Σ a : { a : Fin 6 → D4 // adStepCond adMode k b' c ∧ okPair6 b' c = true ∧ okTriple6 a b' c = true },
      { g0 : Fin (k + 1) → Fin 6 → D4 //
        GoodCols6 adMode k g0 ∧ g0 ⟨k - 1, by omega⟩ = a.1 ∧ g0 ⟨k, by omega⟩ = b' } :=
    { toFun := fun ⟨g, hg, hgk, hgk1⟩ =>
        let g0 : Fin (k + 1) → Fin 6 → D4 := fun i => g ⟨i.val, by omega⟩
        let a := g0 ⟨k - 1, by omega⟩
        have ha : adStepCond adMode k b' c ∧ okPair6 b' c = true ∧ okTriple6 a b' c = true := by
          have had := hg.2.2.2 k (by omega)
          have hpr := hg.2.1 k (by omega)
          have htr := hg.2.2.1 (k - 1) (by omega)
          have ek1 : (⟨k - 1 + 1, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
          have ek2 : (⟨k - 1 + 2, by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hgk, hgk1] at had hpr
          dsimp [a, g0]
          rw [ek1, ek2, hgk, hgk1] at htr
          exact ⟨had, hpr, htr⟩
        ⟨⟨a, ha⟩, ⟨g0, ⟨hg.1, fun j hj => hg.2.1 j (by omega),
            fun j hj => hg.2.2.1 j (by omega), fun j hj => hg.2.2.2 j (by omega)⟩, rfl, hgk⟩⟩
      invFun := fun ⟨⟨a, had, hpr, htr⟩, ⟨g0, hg0, hg0a, hg0b⟩⟩ =>
        let g : Fin (k + 2) → Fin 6 → D4 := fun i => if h : i.val < k + 1 then g0 ⟨i.val, h⟩ else c
        have hgk : g ⟨k, by omega⟩ = b' := by
          dsimp [g]; rw [dif_pos (by omega)]; exact hg0b
        have hgk1 : g ⟨k + 1, by omega⟩ = c := by
          dsimp [g]; rw [dif_neg (by omega)]
        have h_lt : ∀ j (hj : j < k + 1), g ⟨j, by omega⟩ = g0 ⟨j, hj⟩ := fun j hj => by
          dsimp [g]; rw [dif_pos hj]
        ⟨g, ⟨by show (if h : (0 : Fin (k + 2)).val < k + 1 then g0 ⟨(0 : Fin (k + 2)).val, h⟩ else c) 0 = .d0
                rw [dif_pos (by simp)]; exact hg0.1,
          fun j hj => by
            by_cases hj' : j < k
            · rw [h_lt j (by omega), h_lt (j + 1) (by omega)]
              exact hg0.2.1 j hj'
            · have hjk : j = k := by omega
              have ej : (⟨j, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ := Fin.ext (by simp [hjk])
              have ej1 : (⟨j + 1, by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ := Fin.ext (by simp [hjk])
              rw [ej, ej1, hgk, hgk1]; exact hpr,
          fun j hj => by
            by_cases hj' : j + 1 < k
            · rw [h_lt j (by omega), h_lt (j + 1) (by omega), h_lt (j + 2) (by omega)]
              exact hg0.2.2.1 j hj'
            · have hjk : j = k - 1 := by omega
              have ej : (⟨j, by omega⟩ : Fin (k + 2)) = ⟨k - 1, by omega⟩ := Fin.ext (by simp [hjk])
              have ej1 : (⟨j + 1, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ := Fin.ext (by simp [hjk]; omega)
              have ej2 : (⟨j + 2, by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ := Fin.ext (by simp [hjk]; omega)
              rw [ej, ej1, ej2, h_lt (k - 1) (by omega), hg0a, hgk, hgk1]; exact htr,
          fun j hj => by
            by_cases hj' : j < k
            · rw [h_lt j (by omega), h_lt (j + 1) (by omega)]
              exact hg0.2.2.2 j hj'
            · have hjk : j = k := by omega
              have ej : (⟨j, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ := Fin.ext (by simp [hjk])
              have ej1 : (⟨j + 1, by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ := Fin.ext (by simp [hjk])
              rw [ej, ej1, hgk, hgk1, hjk]; exact had⟩, hgk, hgk1⟩
      left_inv := fun ⟨g, hg, hgk, hgk1⟩ => by
        apply Subtype.ext; ext i r
        change (if h : i.val < k + 1 then g ⟨i.val, by omega⟩ else c) r = g i r
        by_cases hi : i.val < k + 1
        · rw [dif_pos hi]
        · have hik : i.val = k + 1 := by omega
          have hi_eq : i = ⟨k + 1, by omega⟩ := Fin.ext hik
          rw [dif_neg hi, hi_eq, hgk1]
      right_inv := fun ⟨⟨a, had, hpr, htr⟩, ⟨g0, hg0, hg0a, hg0b⟩⟩ => by
        refine Sigma.ext (Subtype.ext ?_) ?_
        · simp [show k - 1 < k + 1 by omega, hg0a]
        · rw [Subtype.heq_iff_coe_eq]
          · ext i r; simp [i.isLt]
          · intro x; dsimp only; rw [dif_pos (by omega), hg0a] }
  rw [Fintype.card_congr E, Fintype.card_sigma]
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (p := fun a => adStepCond adMode k b' c ∧ okPair6 b' c = true ∧ okTriple6 a b' c = true)
    (fun a => if adStepCond adMode k b' c ∧ okPair6 b' c = true ∧ okTriple6 a b' c = true
      then getPath (pairList6 a b') t else 0)
  have hzero : (∑ a : { a : Fin 6 → D4 // ¬(adStepCond adMode k b' c ∧ okPair6 b' c = true ∧ okTriple6 a b' c = true) },
      if adStepCond adMode k b' c ∧ okPair6 b' c = true ∧ okTriple6 a.1 b' c = true
      then getPath (pairList6 a.1 b') t else 0) = 0 := by
    refine Finset.sum_eq_zero fun ⟨a, ha⟩ _ => by simp only [ha, ↓reduceIte]
  rw [hzero, add_zero] at hsplit
  symm
  rw [← hsplit]
  refine Fintype.sum_congr _ _ fun ⟨a, ha⟩ => ?_
  rw [if_pos ha]
  exact (hspec a b').symm

open Classical in
lemma init6x2_card_eq (adMode : ℕ) (a b : Fin 6 → D4) :
    getPath (pairList6 a b) init6x2 =
      Fintype.card { g : Fin 2 → Fin 6 → D4 //
        GoodCols6 adMode 1 g ∧ g ⟨0, by omega⟩ = a ∧ g ⟨1, by omega⟩ = b } := by
  rw [getPath_init6x2]
  by_cases hcond : a 0 = .d0 ∧ okPair6 a b = true
  · rw [if_pos hcond]
    symm
    refine Fintype.card_eq_one_iff.mpr ⟨⟨fun i => if i.val = 0 then a else b,
      ⟨hcond.1,
       fun j hj => by
         have hj0 : j = 0 := by omega
         rw [show (⟨j, by omega⟩ : Fin 2) = 0 from Fin.ext (by simp [hj0]),
             show (⟨j + 1, by omega⟩ : Fin 2) = 1 from Fin.ext (by simp [hj0])]
         exact hcond.2,
       fun j hj => by omega,
       fun j hj => by
         have hj0 : j = 0 := by omega
         simp only [hj0, adStepCond, or_true, ↓reduceIte]⟩,
      rfl, rfl⟩, fun ⟨g, hg, ha, hb⟩ => Subtype.ext (funext fun i => by fin_cases i <;> assumption)⟩
  · rw [if_neg hcond]
    symm
    refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨g, hg, ha, hb⟩ => hcond ⟨?_, ?_⟩⟩
    · rw [← ha]; exact hg.1
    · rw [← ha, ← hb]; exact hg.2.1 0 (by omega)

open Classical in
lemma dpNoAD_3_card_eq :
    DepthOk 12 dpNoAD_3 ∧
    ∀ a b : Fin 6 → D4, getPath (pairList6 a b) dpNoAD_3 =
      Fintype.card { g : Fin 4 → Fin 6 → D4 //
        GoodCols6 0 3 g ∧ g ⟨2, by omega⟩ = a ∧ g ⟨3, by omega⟩ = b } := by
  have h2 := step_card_eq 0 1 (by omega) init6x2 (init6x2_card_eq 0)
    step6_noAD DepthOk_init6x2 DepthOk_step6_noAD step6_noAD_hom
    (fun a b b' c => by rw [getPath_step6_noAD]; simp [adStepCond])
  have h3 := step_card_eq 0 2 (by omega) dpNoAD_2 h2.2
    step6_noAD h2.1 DepthOk_step6_noAD step6_noAD_hom
    (fun a b b' c => by rw [getPath_step6_noAD]; simp [adStepCond])
  exact h3

open Classical in
lemma dpAD_2_card_eq :
    DepthOk 12 dpAD_2 ∧
    ∀ a b : Fin 6 → D4, getPath (pairList6 a b) dpAD_2 =
      Fintype.card { g : Fin 3 → Fin 6 → D4 //
        GoodCols6 1 2 g ∧ g ⟨1, by omega⟩ = a ∧ g ⟨2, by omega⟩ = b } :=
  step_card_eq 1 1 (by omega) init6x2 (init6x2_card_eq 1)
    step6_c2 DepthOk_init6x2 DepthOk_step6_c2 step6_c2_hom
    (fun a b b' c => by
      rw [getPath_step6_c2]
      by_cases hbb' : b = b'
      · subst hbb'; simp [adStepCond]
      · simp [hbb'])

open Classical in
lemma dpAD_3_card_eq :
    DepthOk 12 dpAD_3 ∧
    ∀ a b : Fin 6 → D4, getPath (pairList6 a b) dpAD_3 =
      Fintype.card { g : Fin 4 → Fin 6 → D4 //
        GoodCols6 1 3 g ∧ g ⟨2, by omega⟩ = a ∧ g ⟨3, by omega⟩ = b } :=
  step_card_eq 1 2 (by omega) dpAD_2 dpAD_2_card_eq.2
    step6_c3 dpAD_2_card_eq.1 DepthOk_step6_c3 step6_c3_hom
    (fun a b b' c => by
      rw [getPath_step6_c3]
      by_cases hbb' : b = b'
      · subst hbb'; simp [adStepCond, and_assoc]
      · simp [hbb'])

open Classical in
lemma dpAD_4_card_eq :
    DepthOk 12 dpAD_4 ∧
    ∀ a b : Fin 6 → D4, getPath (pairList6 a b) dpAD_4 =
      Fintype.card { g : Fin 5 → Fin 6 → D4 //
        GoodCols6 1 4 g ∧ g ⟨3, by omega⟩ = a ∧ g ⟨4, by omega⟩ = b } :=
  step_card_eq 1 3 (by omega) dpAD_3 dpAD_3_card_eq.2
    step6_cj dpAD_3_card_eq.1 DepthOk_step6_cj step6_cj_hom
    (fun a b b' c => by
      rw [getPath_step6_cj]
      by_cases hbb' : b = b'
      · subst hbb'; simp [adStepCond, and_assoc]
      · simp [hbb'])

open Classical in
lemma dpAD_5_card_eq :
    DepthOk 12 dpAD_5 ∧
    ∀ a b : Fin 6 → D4, getPath (pairList6 a b) dpAD_5 =
      Fintype.card { g : Fin 6 → Fin 6 → D4 //
        GoodCols6 1 5 g ∧ g ⟨4, by omega⟩ = a ∧ g ⟨5, by omega⟩ = b } :=
  step_card_eq 1 4 (by omega) dpAD_4 dpAD_4_card_eq.2
    step6_cj dpAD_4_card_eq.1 DepthOk_step6_cj step6_cj_hom
    (fun a b b' c => by
      rw [getPath_step6_cj]
      by_cases hbb' : b = b'
      · subst hbb'; simp [adStepCond, and_assoc]
      · simp [hbb'])

open Classical in
lemma dpAD_6_card_eq :
    DepthOk 12 dpAD_6 ∧
    ∀ a b : Fin 6 → D4, getPath (pairList6 a b) dpAD_6 =
      Fintype.card { g : Fin 7 → Fin 6 → D4 //
        GoodCols6 1 6 g ∧ g ⟨5, by omega⟩ = a ∧ g ⟨6, by omega⟩ = b } :=
  step_card_eq 1 5 (by omega) dpAD_5 dpAD_5_card_eq.2
    step6_cj dpAD_5_card_eq.1 DepthOk_step6_cj step6_cj_hom
    (fun a b b' c => by
      rw [getPath_step6_cj]
      by_cases hbb' : b = b'
      · subst hbb'; simp [adStepCond, and_assoc]
      · simp [hbb'])

open Classical in
lemma dpAD_7_card_eq :
    DepthOk 12 dpAD_7 ∧
    ∀ a b : Fin 6 → D4, getPath (pairList6 a b) dpAD_7 =
      Fintype.card { g : Fin 8 → Fin 6 → D4 //
        GoodCols6 1 7 g ∧ g ⟨6, by omega⟩ = a ∧ g ⟨7, by omega⟩ = b } :=
  step_card_eq 1 6 (by omega) dpAD_6 dpAD_6_card_eq.2
    step6_cj dpAD_6_card_eq.1 DepthOk_step6_cj step6_cj_hom
    (fun a b b' c => by
      rw [getPath_step6_cj]
      by_cases hbb' : b = b'
      · subst hbb'; simp [adStepCond, and_assoc]
      · simp [hbb'])

lemma join6_eq_sum (tL tR : Trie4 ℕ) (htL : DepthOk 12 tL) :
    join6 tL tR =
      4 * ∑ a : Fin 6 → D4, ∑ b : Fin 6 → D4,
        getPath (pairList6 a b) tL *
        ∑ k : D4, getPath (pairList6 (fun i => k.sub4 (b ⟨5 - i.val, by omega⟩))
          (fun i => k.sub4 (a ⟨5 - i.val, by omega⟩))) tR := by
  unfold join6
  refine congrArg (4 * ·) ?_
  rw [sumTrieWithPath_pair tL htL (join6_fn tR) (join6_fn_zero tR)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  dsimp only [pairList6, join6_fn, join6_rv, foldD4]
  rw [zero_add, ← foldD4_sum]
  rfl

-- ============================================================
-- Rect / GoodR / Good_AD / join6 bridge (C = 6 and C = 7..13)
-- ============================================================

def inArc (x a b : ℕ) : Bool :=
  (x != a) && (((x + 4 - a) % 4) <= ((b + 4 - a) % 4))

def top_k (a b : Fin 4) : ℕ := (a - b).val
def bot_k (a b : Fin 4) : ℕ := (b - a).val
def M_mat (a b : Fin 4) : ℕ := if a = b then 0 else top_k a b * bot_k a b

lemma card_inArc_top (a b : Fin 4) (hab : a ≠ b) :
    Fintype.card { x : Fin 4 // inArc x.val b.val a.val = true } = top_k a b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

lemma card_inArc_bot (a b : Fin 4) (hab : a ≠ b) :
    Fintype.card { x : Fin 4 // inArc x.val a.val b.val = true } = bot_k a b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

lemma M_row_sum (a : Fin 4) : ∑ b : Fin 4, M_mat a b = 10 := by
  fin_cases a <;> decide


lemma col_to_D4_toNat (x : Fin 4) : (D4.ofFin4 x).toNat = x.val := by
  fin_cases x <;> rfl

lemma D4_toNat_eq_toFin4 (x : D4) : x.toNat = x.toFin4.val := by
  cases x <;> rfl

lemma D4_ofFin4_val (x : Fin 4) : D4.ofFin4 x = d4EquivFin4.symm x := rfl

lemma okPair6_iff (a b : Fin 6 → D4) :
    okPair6 a b = true ↔
      ∀ (i : ℕ) (hi : i < 4),
        ups6 (a ⟨i, by omega⟩).toNat (b ⟨i, by omega⟩).toNat (b ⟨i + 1, by omega⟩).toNat
             (b ⟨i + 2, by omega⟩).toNat (a ⟨i + 2, by omega⟩).toNat (a ⟨i + 1, by omega⟩).toNat = true := by
  unfold okPair6 ups6d
  simp only [Bool.and_eq_true, and_assoc]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ i hi
    interval_cases i <;> assumption
  · intro h
    exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)⟩

lemma okTriple6_iff (a b c : Fin 6 → D4) :
    okTriple6 a b c = true ↔
      ∀ (i : ℕ) (hi : i < 5),
        ups6 (a ⟨i, by omega⟩).toNat (b ⟨i, by omega⟩).toNat (c ⟨i, by omega⟩).toNat
             (c ⟨i + 1, by omega⟩).toNat (b ⟨i + 1, by omega⟩).toNat (a ⟨i + 1, by omega⟩).toNat = true := by
  unfold okTriple6 ups6d
  simp only [Bool.and_eq_true, and_assoc]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩ i hi
    interval_cases i <;> assumption
  · intro h
    exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)⟩

def colsOfRect {C : ℕ} (v : Rect 6 C) : Fin C → Fin 6 → D4 :=
  fun j i => D4.ofFin4 (v i j)

def rectOfCols {C : ℕ} (g : Fin C → Fin 6 → D4) : Rect 6 C :=
  fun i j => (g j i).toFin4

lemma ent_rectOfCols {C : ℕ} (g : Fin C → Fin 6 → D4) {i j : ℕ} (hi : i < 6) (hj : j < C) :
    ent (rectOfCols g) i j = (g ⟨j, hj⟩ ⟨i, hi⟩).toNat := by
  rw [ent_val _ hi hj]
  simp [rectOfCols, D4_toNat_eq_toFin4]

lemma colsOfRect_rectOfCols {C : ℕ} (g : Fin C → Fin 6 → D4) :
    colsOfRect (rectOfCols g) = g := by
  ext j i; simp [colsOfRect, rectOfCols, D4.ofFin4_toFin4]

lemma rectOfCols_colsOfRect {C : ℕ} (v : Rect 6 C) :
    rectOfCols (colsOfRect v) = v := by
  ext i j; simp [colsOfRect, rectOfCols, D4.toFin4_ofFin4]

lemma goodR_6_iff_cols {C : ℕ} (v : Rect 6 C) :
    GoodR 6 C v ↔
      (∀ j : ℕ, (hj : j + 1 < C) →
        okPair6 (colsOfRect v ⟨j, by omega⟩) (colsOfRect v ⟨j + 1, hj⟩) = true) ∧
      (∀ j : ℕ, (hj : j + 2 < C) →
        okTriple6 (colsOfRect v ⟨j, by omega⟩) (colsOfRect v ⟨j + 1, by omega⟩)
                  (colsOfRect v ⟨j + 2, hj⟩) = true) := by
  have hconv : ∀ (i j : ℕ) (hi : i < 6) (hj : j < C),
      ent v i j = (colsOfRect v ⟨j, hj⟩ ⟨i, hi⟩).toNat := fun i j hi hj => by
    rw [ent_val v hi hj]; simp [colsOfRect, col_to_D4_toNat]
  constructor
  · intro hv
    refine ⟨fun j hj => (okPair6_iff _ _).mpr fun i hi => ?_,
            fun j hj => (okTriple6_iff _ _ _).mpr fun i hi => ?_⟩
    · have h := hv.ups32 (i := i) (j := j) (by omega) (by omega)
      rw [hconv i j (by omega) (by omega), hconv i (j + 1) (by omega) (by omega),
          hconv (i + 1) (j + 1) (by omega) (by omega), hconv (i + 2) (j + 1) (by omega) (by omega),
          hconv (i + 2) j (by omega) (by omega), hconv (i + 1) j (by omega) (by omega)] at h
      exact h
    · have h := hv.ups23 (i := i) (j := j) (by omega) (by omega)
      rw [hconv i j (by omega) (by omega), hconv i (j + 1) (by omega) (by omega),
          hconv i (j + 2) (by omega) (by omega), hconv (i + 1) (j + 2) (by omega) (by omega),
          hconv (i + 1) (j + 1) (by omega) (by omega), hconv (i + 1) j (by omega) (by omega)] at h
      exact h
  · rintro ⟨hp, ht⟩
    refine ⟨fun {i j} hi hj => ?_, fun {i j} hi hj => ?_⟩
    · have h := (okTriple6_iff _ _ _).mp (ht j hj) i (by omega)
      rw [← hconv i j (by omega) (by omega), ← hconv i (j + 1) (by omega) (by omega),
          ← hconv i (j + 2) (by omega) (by omega), ← hconv (i + 1) (j + 2) (by omega) (by omega),
          ← hconv (i + 1) (j + 1) (by omega) (by omega), ← hconv (i + 1) j (by omega) (by omega)] at h
      exact h
    · have h := (okPair6_iff _ _).mp (hp j hj) i (by omega)
      rw [← hconv i j (by omega) (by omega), ← hconv i (j + 1) (by omega) (by omega),
          ← hconv (i + 1) (j + 1) (by omega) (by omega), ← hconv (i + 2) (j + 1) (by omega) (by omega),
          ← hconv (i + 2) j (by omega) (by omega), ← hconv (i + 1) j (by omega) (by omega)] at h
      exact h

-- Helper: D4 sub4 / shift symmetries on ups6d and okPair6 / okTriple6
lemma ups6d_shift (k a b c d e f : D4) :
    ups6d (k.sub4 a) (k.sub4 b) (k.sub4 c) (k.sub4 d) (k.sub4 e) (k.sub4 f) = ups6d a b c d e f := by
  cases k <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

lemma ups6d_rot (a b c d e f : D4) :
    ups6d d e f a b c = ups6d a b c d e f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

def revSub (k : D4) (c : Fin 6 → D4) : Fin 6 → D4 :=
  fun i => k.sub4 (c ⟨5 - i.val, by omega⟩)

lemma okPair6_revSub (k : D4) (a b : Fin 6 → D4) :
    okPair6 (revSub k b) (revSub k a) = okPair6 a b := by
  rw [Bool.eq_iff_iff, okPair6_iff, okPair6_iff]
  dsimp only [revSub]
  have hel : ∀ (i : ℕ) (hi : i < 4),
      ups6 (k.sub4 (b ⟨5 - i, by omega⟩)).toNat (k.sub4 (a ⟨5 - i, by omega⟩)).toNat
           (k.sub4 (a ⟨5 - (i + 1), by omega⟩)).toNat (k.sub4 (a ⟨5 - (i + 2), by omega⟩)).toNat
           (k.sub4 (b ⟨5 - (i + 2), by omega⟩)).toNat (k.sub4 (b ⟨5 - (i + 1), by omega⟩)).toNat =
      ups6 (a ⟨3 - i, by omega⟩).toNat (b ⟨3 - i, by omega⟩).toNat
           (b ⟨3 - i + 1, by omega⟩).toNat (b ⟨3 - i + 2, by omega⟩).toNat
           (a ⟨3 - i + 2, by omega⟩).toNat (a ⟨3 - i + 1, by omega⟩).toNat := by
    intro i hi
    have e0 : (⟨5 - i, by omega⟩ : Fin 6) = ⟨(3 - i) + 2, by omega⟩ := Fin.ext (by simp; omega)
    have e1 : (⟨5 - (i + 1), by omega⟩ : Fin 6) = ⟨(3 - i) + 1, by omega⟩ := Fin.ext (by simp; omega)
    have e2 : (⟨5 - (i + 2), by omega⟩ : Fin 6) = ⟨3 - i, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [e0, e1, e2]
    exact (ups6d_shift k _ _ _ _ _ _).trans (ups6d_rot _ _ _ _ _ _)
  constructor
  · intro h i hi
    have h' := h (3 - i) (by omega)
    rw [hel (3 - i) (by omega)] at h'
    have e3 : 3 - (3 - i) = i := by omega
    simpa only [e3] using h'
  · intro h i hi
    rw [hel i hi]
    exact h (3 - i) (by omega)

lemma okTriple6_revSub (k : D4) (a b c : Fin 6 → D4) :
    okTriple6 (revSub k c) (revSub k b) (revSub k a) = okTriple6 a b c := by
  rw [Bool.eq_iff_iff, okTriple6_iff, okTriple6_iff]
  dsimp only [revSub]
  have hel : ∀ (i : ℕ) (hi : i < 5),
      ups6 (k.sub4 (c ⟨5 - i, by omega⟩)).toNat (k.sub4 (b ⟨5 - i, by omega⟩)).toNat
           (k.sub4 (a ⟨5 - i, by omega⟩)).toNat (k.sub4 (a ⟨5 - (i + 1), by omega⟩)).toNat
           (k.sub4 (b ⟨5 - (i + 1), by omega⟩)).toNat (k.sub4 (c ⟨5 - (i + 1), by omega⟩)).toNat =
      ups6 (a ⟨4 - i, by omega⟩).toNat (b ⟨4 - i, by omega⟩).toNat
           (c ⟨4 - i, by omega⟩).toNat (c ⟨4 - i + 1, by omega⟩).toNat
           (b ⟨4 - i + 1, by omega⟩).toNat (a ⟨4 - i + 1, by omega⟩).toNat := by
    intro i hi
    have e0 : (⟨5 - i, by omega⟩ : Fin 6) = ⟨(4 - i) + 1, by omega⟩ := Fin.ext (by simp; omega)
    have e1 : (⟨5 - (i + 1), by omega⟩ : Fin 6) = ⟨4 - i, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [e0, e1]
    exact (ups6d_shift k _ _ _ _ _ _).trans (ups6d_rot _ _ _ _ _ _)
  constructor
  · intro h i hi
    have h' := h (4 - i) (by omega)
    rw [hel (4 - i) (by omega)] at h'
    have e4 : 4 - (4 - i) = i := by omega
    simpa only [e4] using h'
  · intro h i hi
    rw [hel i hi]
    exact h (4 - i) (by omega)

lemma D4.sub4_self (k : D4) : k.sub4 k = .d0 := by
  cases k <;> rfl

def D4.neg4 (k : D4) : D4 := k.sub4 .d0

lemma D4.sub4_inj (k x y : D4) : k.sub4 x = k.sub4 y ↔ x = y := by
  cases k <;> cases x <;> cases y <;> decide

lemma D4.neg4_sub4 (k x : D4) : (k.neg4).sub4 (k.sub4 x) = x := by
  cases k <;> cases x <;> rfl

lemma D4.sub4_neg4 (k x : D4) : k.sub4 ((k.neg4).sub4 x) = x := by
  cases k <;> cases x <;> rfl

lemma revSub_inv (k : D4) (c : Fin 6 → D4) :
    revSub k.neg4 (revSub k c) = c := by
  ext i
  simp [revSub, D4.neg4_sub4, show 5 - (5 - i.val) = i.val by omega]

lemma revSub_inv' (k : D4) (c : Fin 6 → D4) :
    revSub k (revSub k.neg4 c) = c := by
  ext i
  simp [revSub, D4.sub4_neg4, show 5 - (5 - i.val) = i.val by omega]

lemma ups6_shiftK_fin (k a b c d e f : Fin 4) :
    ups6 (a + k).val (b + k).val (c + k).val (d + k).val (e + k).val (f + k).val =
    ups6 a.val b.val c.val d.val e.val f.val := by
  fin_cases k
  · have h : ∀ a0 a1 a2 a3 a4 a5 : Fin 4,
        ups6 (a0 + 0).val (a1 + 0).val (a2 + 0).val (a3 + 0).val (a4 + 0).val (a5 + 0).val =
        ups6 a0.val a1.val a2.val a3.val a4.val a5.val := by decide
    exact h a b c d e f
  · have h : ∀ a0 a1 a2 a3 a4 a5 : Fin 4,
        ups6 (a0 + 1).val (a1 + 1).val (a2 + 1).val (a3 + 1).val (a4 + 1).val (a5 + 1).val =
        ups6 a0.val a1.val a2.val a3.val a4.val a5.val := by decide
    exact h a b c d e f
  · have h : ∀ a0 a1 a2 a3 a4 a5 : Fin 4,
        ups6 (a0 + 2).val (a1 + 2).val (a2 + 2).val (a3 + 2).val (a4 + 2).val (a5 + 2).val =
        ups6 a0.val a1.val a2.val a3.val a4.val a5.val := by decide
    exact h a b c d e f
  · have h : ∀ a0 a1 a2 a3 a4 a5 : Fin 4,
        ups6 (a0 + 3).val (a1 + 3).val (a2 + 3).val (a3 + 3).val (a4 + 3).val (a5 + 3).val =
        ups6 a0.val a1.val a2.val a3.val a4.val a5.val := by decide
    exact h a b c d e f

lemma shiftK_goodR {R C : ℕ} (k : Fin 4) {v : Rect R C} (hv : GoodR R C v) :
    GoodR R C (shiftK k v) := by
  refine ⟨fun {i j} hi hj => ?_, fun {i j} hi hj => ?_⟩
  · have h := hv.ups23 hi hj
    simp only [ent_val _ (by omega : i < R) (by omega : j < C),
      ent_val _ (by omega : i < R) (by omega : j + 1 < C),
      ent_val _ (by omega : i < R) (by omega : j + 2 < C),
      ent_val _ (by omega : i + 1 < R) (by omega : j + 2 < C),
      ent_val _ (by omega : i + 1 < R) (by omega : j + 1 < C),
      ent_val _ (by omega : i + 1 < R) (by omega : j < C)] at h ⊢
    simpa only [shiftK, ups6_shiftK_fin] using h
  · have h := hv.ups32 hi hj
    simp only [ent_val _ (by omega : i < R) (by omega : j < C),
      ent_val _ (by omega : i < R) (by omega : j + 1 < C),
      ent_val _ (by omega : i + 1 < R) (by omega : j + 1 < C),
      ent_val _ (by omega : i + 2 < R) (by omega : j + 1 < C),
      ent_val _ (by omega : i + 2 < R) (by omega : j < C),
      ent_val _ (by omega : i + 1 < R) (by omega : j < C)] at h ⊢
    simpa only [shiftK, ups6_shiftK_fin] using h

lemma shiftK_AD_iff {R C : ℕ} (k : Fin 4) (v : Rect R C) {i j : ℕ} (hi : i + 1 < R) (hj : j + 1 < C) :
    AD (ent (shiftK k v)) i j ↔ AD (ent v) i j := by
  simp only [AD, ent_val _ (by omega : i + 1 < R) (by omega : j < C),
    ent_val _ (by omega : i < R) (by omega : j + 1 < C), shiftK]
  constructor
  · intro h; exact congrArg Fin.val (add_right_cancel (Fin.ext h))
  · intro h; exact congrArg Fin.val (congrArg (· + k) (Fin.ext h))

lemma shiftK_goodAD {R C : ℕ} (k : Fin 4) {v : Rect R C} (hv : Good_AD R C v) :
    Good_AD R C (shiftK k v) :=
  ⟨shiftK_goodR k hv.1, fun r c hr1 hr2 hc1 hc2 =>
    (shiftK_AD_iff k v (by omega) (by omega)).mpr (hv.2 r c hr1 hr2 hc1 hc2)⟩

open Classical in
lemma card_shift_factor {C : ℕ} (P : Rect 6 C → Prop) (hC : 1 ≤ C)
    (hshift : ∀ (k : Fin 4) (v : Rect 6 C), P (shiftK k v) ↔ P v) :
    Fintype.card { v : Rect 6 C // P v } = 4 * Fintype.card { v : Rect 6 C // P v ∧ v 0 ⟨0, hC⟩ = 0 } := by
  let E : { v : Rect 6 C // P v } ≃ Fin 4 × { v : Rect 6 C // P v ∧ v 0 ⟨0, hC⟩ = 0 } :=
    { toFun := fun ⟨v, hv⟩ =>
        let k := v 0 ⟨0, hC⟩
        ⟨k, ⟨shiftK (-k) v, (hshift (-k) v).mpr hv, by simp [shiftK, k]⟩⟩
      invFun := fun ⟨k, ⟨u, hu, _⟩⟩ =>
        ⟨shiftK k u, (hshift k u).mpr hu⟩
      left_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext; ext i j; simp [shiftK]
      right_inv := fun ⟨k, ⟨u, hu, hu0⟩⟩ =>
        Prod.ext (by simp [shiftK, hu0])
          (Subtype.ext (funext fun i => funext fun j => by simp [shiftK, hu0])) }
  rw [Fintype.card_congr E, Fintype.card_prod, Fintype.card_fin]

open Classical in
lemma split_join6_card (adMode kL kR : ℕ) (hkL : 3 ≤ kL) (hkR : 3 ≤ kR)
    (hL_cond : adMode = 0 ∨ 4 ≤ kL)
    (tL tR : Trie4 ℕ)
    (htLD : DepthOk 12 tL)
    (htL : ∀ a b : Fin 6 → D4, getPath (pairList6 a b) tL =
      Fintype.card { g : Fin (kL + 1) → Fin 6 → D4 //
        GoodCols6 adMode kL g ∧ g ⟨kL - 1, by omega⟩ = a ∧ g ⟨kL, by omega⟩ = b })
    (htR : ∀ a b : Fin 6 → D4, getPath (pairList6 a b) tR =
      Fintype.card { g : Fin (kR + 1) → Fin 6 → D4 //
        GoodCols6 adMode kR g ∧ g ⟨kR - 1, by omega⟩ = a ∧ g ⟨kR, by omega⟩ = b })
    (P : Rect 6 (kL + kR) → Prop)
    (hshift : ∀ (k : Fin 4) (v : Rect 6 (kL + kR)), P (shiftK k v) ↔ P v)
    (hP_iff : ∀ u : Rect 6 (kL + kR),
      (P u ∧ u 0 ⟨0, by omega⟩ = 0) ↔
      (colsOfRect u ⟨0, by omega⟩ 0 = .d0 ∧
       (∀ j : ℕ, (hj : j + 1 < kL + kR) →
         okPair6 (colsOfRect u ⟨j, by omega⟩) (colsOfRect u ⟨j + 1, hj⟩) = true) ∧
       (∀ j : ℕ, (hj : j + 2 < kL + kR) →
         okTriple6 (colsOfRect u ⟨j, by omega⟩) (colsOfRect u ⟨j + 1, by omega⟩)
                   (colsOfRect u ⟨j + 2, hj⟩) = true) ∧
       (∀ j : ℕ, (hj : j < kL) →
         adStepCond adMode j (colsOfRect u ⟨j, by omega⟩) (colsOfRect u ⟨j + 1, by omega⟩)) ∧
       (∀ j : ℕ, (hj : j < kR) →
         adStepCond adMode j
           (revSub (colsOfRect u ⟨kL + kR - 1, by omega⟩ 5) (colsOfRect u ⟨kL + kR - 1 - j, by omega⟩))
           (revSub (colsOfRect u ⟨kL + kR - 1, by omega⟩ 5) (colsOfRect u ⟨kL + kR - 1 - (j + 1), by omega⟩))))) :
    Fintype.card { v : Rect 6 (kL + kR) // P v } = join6 tL tR := by
  rw [card_shift_factor P (by omega) hshift, join6_eq_sum tL tR htLD]
  refine congrArg (4 * ·) ?_
  let U := { u : Rect 6 (kL + kR) // P u ∧ u 0 ⟨0, by omega⟩ = 0 }
  let S := Σ (p : (Fin 6 → D4) × (Fin 6 → D4)),
    { gL : Fin (kL + 1) → Fin 6 → D4 // GoodCols6 adMode kL gL ∧ gL ⟨kL - 1, by omega⟩ = p.1 ∧ gL ⟨kL, by omega⟩ = p.2 } ×
    (Σ (k : D4),
      { gR : Fin (kR + 1) → Fin 6 → D4 //
        GoodCols6 adMode kR gR ∧ gR ⟨kR - 1, by omega⟩ = revSub k p.2 ∧ gR ⟨kR, by omega⟩ = revSub k p.1 })
  let S_flat := { tup : ((Fin 6 → D4) × (Fin 6 → D4)) × (Fin (kL + 1) → Fin 6 → D4) × D4 × (Fin (kR + 1) → Fin 6 → D4) //
    GoodCols6 adMode kL tup.2.1 ∧ tup.2.1 ⟨kL - 1, by omega⟩ = tup.1.1 ∧ tup.2.1 ⟨kL, by omega⟩ = tup.1.2 ∧
    GoodCols6 adMode kR tup.2.2.2 ∧ tup.2.2.2 ⟨kR - 1, by omega⟩ = revSub tup.2.2.1 tup.1.2 ∧
    tup.2.2.2 ⟨kR, by omega⟩ = revSub tup.2.2.1 tup.1.1 }
  have hS_flat : S_flat ≃ S :=
    { toFun := fun ⟨⟨p, gL, k, gR⟩, h⟩ =>
        ⟨p, ⟨gL, h.1, h.2.1, h.2.2.1⟩, ⟨k, ⟨gR, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩⟩
      invFun := fun ⟨p, ⟨gL, hL⟩, ⟨k, ⟨gR, hR⟩⟩⟩ =>
        ⟨⟨p, gL, k, gR⟩, hL.1, hL.2.1, hL.2.2, hR.1, hR.2.1, hR.2.2⟩
      left_inv := fun ⟨⟨p, gL, k, gR⟩, _⟩ => rfl
      right_inv := fun ⟨p, ⟨gL, _⟩, ⟨k, ⟨gR, _⟩⟩⟩ => rfl }
  have hS : Fintype.card S =
      ∑ a : Fin 6 → D4, ∑ b : Fin 6 → D4,
        getPath (pairList6 a b) tL *
        ∑ k : D4, getPath (pairList6 (revSub k b) (revSub k a)) tR := by
    simp only [S, Fintype.card_sigma, Fintype.card_prod, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [htL a b]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [htR (revSub k b) (revSub k a)]
  change Fintype.card U =
      ∑ a : Fin 6 → D4, ∑ b : Fin 6 → D4,
        getPath (pairList6 a b) tL *
        ∑ k : D4, getPath (pairList6 (revSub k b) (revSub k a)) tR
  rw [← hS, ← Fintype.card_congr hS_flat]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨u, hu⟩ =>
        let g := colsOfRect u
        have hgu := (hP_iff u).mp hu
        let a := g ⟨kL - 1, by omega⟩
        let b := g ⟨kL, by omega⟩
        let k := g ⟨kL + kR - 1, by omega⟩ 5
        let gL : Fin (kL + 1) → Fin 6 → D4 := fun j => g ⟨j.val, by omega⟩
        let gR : Fin (kR + 1) → Fin 6 → D4 := fun j => revSub k (g ⟨kL + kR - 1 - j.val, by omega⟩)
        have hgL : GoodCols6 adMode kL gL ∧ gL ⟨kL - 1, by omega⟩ = a ∧ gL ⟨kL, by omega⟩ = b :=
          ⟨⟨hgu.1, fun j hj => hgu.2.1 j (by omega), fun j hj => hgu.2.2.1 j (by omega),
            fun j hj => hgu.2.2.2.1 j hj⟩, rfl, rfl⟩
        have hgR : GoodCols6 adMode kR gR ∧ gR ⟨kR - 1, by omega⟩ = revSub k b ∧ gR ⟨kR, by omega⟩ = revSub k a := by
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
          · dsimp [gR, revSub, k]; exact D4.sub4_self _
          · intro j hj
            dsimp [gR, revSub]
            have e1 : kL + kR - 1 - (j + 1) + 1 = kL + kR - 1 - j := by omega
            have hj' : kL + kR - 1 - (j + 1) + 1 < kL + kR := by omega
            have hp := hgu.2.1 (kL + kR - 1 - (j + 1)) hj'
            have efin1 : (⟨kL + kR - 1 - (j + 1) + 1, hj'⟩ : Fin (kL + kR)) = ⟨kL + kR - 1 - j, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [efin1] at hp
            rw [okPair6_revSub]
            exact hp
          · intro j hj
            dsimp [gR]
            have hj' : kL + kR - 1 - (j + 2) + 2 < kL + kR := by omega
            have ht := hgu.2.2.1 (kL + kR - 1 - (j + 2)) hj'
            have efin1 : (⟨kL + kR - 1 - (j + 2) + 1, by omega⟩ : Fin (kL + kR)) = ⟨kL + kR - 1 - (j + 1), by omega⟩ :=
              Fin.ext (by simp; omega)
            have efin2 : (⟨kL + kR - 1 - (j + 2) + 2, hj'⟩ : Fin (kL + kR)) = ⟨kL + kR - 1 - j, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [efin1, efin2] at ht
            rw [okTriple6_revSub]
            exact ht
          · intro j hj
            exact hgu.2.2.2.2 j hj
          · exact congrArg (revSub k) (congrArg g (Fin.ext (by simp; omega)))
          · exact congrArg (revSub k) (congrArg g (Fin.ext (by simp; omega)))
        ⟨⟨(a, b), gL, k, gR⟩, hgL.1, hgL.2.1, hgL.2.2, hgR.1, hgR.2.1, hgR.2.2⟩
      invFun := fun ⟨⟨(a, b), gL, k, gR⟩, hgL, hgLa, hgLb, hgR, hgRa, hgRb⟩ =>
        have hgLa' : gL ⟨kL - 1, by omega⟩ = a := hgLa
        have hgLb' : gL ⟨kL, by omega⟩ = b := hgLb
        have hgRa' : gR ⟨kR - 1, by omega⟩ = revSub k b := hgRa
        have hgRb' : gR ⟨kR, by omega⟩ = revSub k a := hgRb
        let g : Fin (kL + kR) → Fin 6 → D4 := fun j =>
          if h : j.val ≤ kL then gL ⟨j.val, by omega⟩
          else revSub k.neg4 (gR ⟨kL + kR - 1 - j.val, by omega⟩)
        let u := rectOfCols g
        have hg_eq : colsOfRect u = g := colsOfRect_rectOfCols g
        have h_le : ∀ j (hj : j ≤ kL), g ⟨j, by omega⟩ = gL ⟨j, by omega⟩ := fun j hj => by
          dsimp [g]; rw [dif_pos hj]
        have h_ge : ∀ j (hj1 : kL - 1 ≤ j) (hj2 : j < kL + kR),
            g ⟨j, hj2⟩ = revSub k.neg4 (gR ⟨kL + kR - 1 - j, by omega⟩) := fun j hj1 hj2 => by
          by_cases hjL : j ≤ kL
          · rw [h_le j hjL]
            by_cases hjk : j = kL
            · have eL : (⟨j, by omega⟩ : Fin (kL + 1)) = ⟨kL, by omega⟩ := Fin.ext (by simp [hjk])
              have eR : (⟨kL + kR - 1 - j, by omega⟩ : Fin (kR + 1)) = ⟨kR - 1, by omega⟩ :=
                Fin.ext (by simp [hjk]; omega)
              rw [eL, hgLb', eR, hgRa', revSub_inv]
            · have hjk1 : j = kL - 1 := by omega
              have eL : (⟨j, by omega⟩ : Fin (kL + 1)) = ⟨kL - 1, by omega⟩ := Fin.ext (by simp [hjk1])
              have eR : (⟨kL + kR - 1 - j, by omega⟩ : Fin (kR + 1)) = ⟨kR, by omega⟩ :=
                Fin.ext (by simp [hjk1]; omega)
              rw [eL, hgLa', eR, hgRb', revSub_inv]
          · dsimp [g]; rw [dif_neg hjL]
        have hu_last : g ⟨kL + kR - 1, by omega⟩ 5 = k := by
          rw [h_ge (kL + kR - 1) (by omega) (by omega)]
          have eR0 : (⟨kL + kR - 1 - (kL + kR - 1), by omega⟩ : Fin (kR + 1)) = 0 :=
            Fin.ext (by simp)
          rw [eR0]
          dsimp [revSub]
          have h0 : gR 0 ⟨5 - 5, by omega⟩ = .d0 := hgR.1
          change (k.neg4).sub4 (gR 0 ⟨5 - 5, by omega⟩) = k
          rw [h0]; cases k <;> rfl
        have hu_cond : P u ∧ u 0 ⟨0, by omega⟩ = 0 := by
          rw [hP_iff u, hg_eq]
          refine ⟨by rw [h_le 0 (by omega)]; exact hgL.1, ?_, ?_, ?_, ?_⟩
          · intro j hj
            by_cases hjL : j + 1 ≤ kL
            · rw [h_le j (by omega), h_le (j + 1) hjL]
              exact hgL.2.1 j (by omega)
            · rw [h_ge j (by omega) (by omega), h_ge (j + 1) (by omega) hj]
              have e1 : (⟨kL + kR - 1 - j, by omega⟩ : Fin (kR + 1)) =
                  ⟨(kL + kR - 1 - (j + 1)) + 1, by omega⟩ := Fin.ext (by simp; omega)
              rw [e1, okPair6_revSub]
              exact hgR.2.1 (kL + kR - 1 - (j + 1)) (by omega)
          · intro j hj
            by_cases hjL : j + 2 ≤ kL
            · rw [h_le j (by omega), h_le (j + 1) (by omega), h_le (j + 2) hjL]
              exact hgL.2.2.1 j (by omega)
            · rw [h_ge j (by omega) (by omega), h_ge (j + 1) (by omega) (by omega), h_ge (j + 2) (by omega) hj]
              have e1 : (⟨kL + kR - 1 - (j + 1), by omega⟩ : Fin (kR + 1)) =
                  ⟨(kL + kR - 1 - (j + 2)) + 1, by omega⟩ := Fin.ext (by simp; omega)
              have e2 : (⟨kL + kR - 1 - j, by omega⟩ : Fin (kR + 1)) =
                  ⟨(kL + kR - 1 - (j + 2)) + 2, by omega⟩ := Fin.ext (by simp; omega)
              rw [e1, e2, okTriple6_revSub]
              exact hgR.2.2.1 (kL + kR - 1 - (j + 2)) (by omega)
          · intro j hj
            rw [h_le j (by omega), h_le (j + 1) (by omega)]
            exact hgL.2.2.2 j hj
          · intro j hj
            rw [hu_last, h_ge (kL + kR - 1 - j) (by omega) (by omega),
                h_ge (kL + kR - 1 - (j + 1)) (by omega) (by omega), revSub_inv', revSub_inv']
            have e0 : (⟨kL + kR - 1 - (kL + kR - 1 - j), by omega⟩ : Fin (kR + 1)) = ⟨j, by omega⟩ :=
              Fin.ext (by simp; omega)
            have e1 : (⟨kL + kR - 1 - (kL + kR - 1 - (j + 1)), by omega⟩ : Fin (kR + 1)) = ⟨j + 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [e0, e1]
            exact hgR.2.2.2 j hj
        ⟨u, hu_cond⟩
      left_inv := fun ⟨u, hu⟩ => by
        apply Subtype.ext
        refine funext fun r => funext fun j => ?_
        dsimp only [rectOfCols]
        by_cases hj : j.val ≤ kL
        · rw [dif_pos hj]
          simp [colsOfRect, D4.toFin4_ofFin4]
        · rw [dif_neg hj, revSub_inv]
          simp only [colsOfRect, D4.toFin4_ofFin4]
          exact congrArg (u r) (Fin.ext (by simp; omega))
      right_inv := fun ⟨⟨(a, b), gL, k, gR⟩, hgL, hgLa, hgLb, hgR, hgRa, hgRb⟩ => by
        apply Subtype.ext
        dsimp only at hgLa hgLb hgRa hgRb ⊢
        let g : Fin (kL + kR) → Fin 6 → D4 := fun j =>
          if h : j.val ≤ kL then gL ⟨j.val, by omega⟩
          else revSub k.neg4 (gR ⟨kL + kR - 1 - j.val, by omega⟩)
        have hg_eq : colsOfRect (rectOfCols g) = g := colsOfRect_rectOfCols g
        have h_le : ∀ j (hj : j ≤ kL), g ⟨j, by omega⟩ = gL ⟨j, by omega⟩ := fun j hj => by
          dsimp [g]; rw [dif_pos hj]
        have h_ge : ∀ j (hj1 : kL - 1 ≤ j) (hj2 : j < kL + kR),
            g ⟨j, hj2⟩ = revSub k.neg4 (gR ⟨kL + kR - 1 - j, by omega⟩) := fun j hj1 hj2 => by
          by_cases hjL : j ≤ kL
          · rw [h_le j hjL]
            by_cases hjk : j = kL
            · have eL : (⟨j, by omega⟩ : Fin (kL + 1)) = ⟨kL, by omega⟩ := Fin.ext (by simp [hjk])
              have eR : (⟨kL + kR - 1 - j, by omega⟩ : Fin (kR + 1)) = ⟨kR - 1, by omega⟩ :=
                Fin.ext (by simp [hjk]; omega)
              rw [eL, hgLb, eR, hgRa, revSub_inv]
            · have hjk1 : j = kL - 1 := by omega
              have eL : (⟨j, by omega⟩ : Fin (kL + 1)) = ⟨kL - 1, by omega⟩ := Fin.ext (by simp [hjk1])
              have eR : (⟨kL + kR - 1 - j, by omega⟩ : Fin (kR + 1)) = ⟨kR, by omega⟩ :=
                Fin.ext (by simp [hjk1]; omega)
              rw [eL, hgLa, eR, hgRb, revSub_inv]
          · dsimp [g]; rw [dif_neg hjL]
        have hu_last : g ⟨kL + kR - 1, by omega⟩ 5 = k := by
          rw [h_ge (kL + kR - 1) (by omega) (by omega)]
          have eR0 : (⟨kL + kR - 1 - (kL + kR - 1), by omega⟩ : Fin (kR + 1)) = 0 := Fin.ext (by simp)
          rw [eR0]; dsimp [revSub]
          have h0 : gR 0 ⟨5 - 5, by omega⟩ = .d0 := hgR.1
          change (k.neg4).sub4 (gR 0 ⟨5 - 5, by omega⟩) = k
          rw [h0]; cases k <;> rfl
        have ha' : colsOfRect (rectOfCols g) ⟨kL - 1, by omega⟩ = a := by
          rw [hg_eq, h_le (kL - 1) (by omega)]; exact hgLa
        have hb' : colsOfRect (rectOfCols g) ⟨kL, by omega⟩ = b := by
          rw [hg_eq, h_le kL (by omega)]; exact hgLb
        have hk' : colsOfRect (rectOfCols g) ⟨kL + kR - 1, by omega⟩ 5 = k := by
          rw [hg_eq]; exact hu_last
        have hgL' : (fun j : Fin (kL + 1) => colsOfRect (rectOfCols g) ⟨j.val, by omega⟩) = gL := by
          ext j i; rw [hg_eq, h_le j.val (by omega)]
        have hgR' : (fun j : Fin (kR + 1) => revSub (colsOfRect (rectOfCols g) ⟨kL + kR - 1, by omega⟩ 5)
            (colsOfRect (rectOfCols g) ⟨kL + kR - 1 - j.val, by omega⟩)) = gR := by
          ext j i
          rw [hk', hg_eq, h_ge (kL + kR - 1 - j.val) (by omega) (by omega)]
          have e0 : (⟨kL + kR - 1 - (kL + kR - 1 - j.val), by omega⟩ : Fin (kR + 1)) = j :=
            Fin.ext (by simp; omega)
          rw [e0, revSub_inv']
        refine Prod.ext (Prod.ext ha' hb') (Prod.ext hgL' (Prod.ext hk' hgR')) }

open Classical in
lemma card_goodR_6_6 :
    Fintype.card { v : Rect 6 6 // GoodR 6 6 v } = join6 dpNoAD_3 dpNoAD_3 := by
  refine split_join6_card 0 3 3 (by omega) (by omega) (Or.inl rfl)
    dpNoAD_3 dpNoAD_3 dpNoAD_3_card_eq.1 dpNoAD_3_card_eq.2 dpNoAD_3_card_eq.2
    (GoodR 6 6)
    (fun k v => ⟨fun h => by
      have h' := shiftK_goodR (-k) h
      have hv : shiftK (-k) (shiftK k v) = v := by ext i j; simp [shiftK]
      rwa [hv] at h', shiftK_goodR k⟩)
    (fun u => by
      rw [goodR_6_iff_cols]
      constructor
      · rintro ⟨⟨hp, ht⟩, hu0⟩
        refine ⟨?_, hp, ht, fun j _ => trivial, fun j _ => trivial⟩
        have h00 : u 0 0 = 0 := hu0
        change D4.ofFin4 (u 0 0) = .d0
        rw [h00]; rfl
      · rintro ⟨h0, hp, ht, _, _⟩
        refine ⟨⟨hp, ht⟩, ?_⟩
        have h0' : D4.ofFin4 (u 0 ⟨0, by omega⟩) = .d0 := h0
        have h0'' : (D4.ofFin4 (u 0 ⟨0, by omega⟩)).toFin4 = D4.d0.toFin4 := congrArg D4.toFin4 h0'
        rwa [D4.toFin4_ofFin4] at h0'')

open Classical in
lemma card_goodAD_6_split (kL kR : ℕ) (hkL : 4 ≤ kL) (hkR : 3 ≤ kR)
    (tL tR : Trie4 ℕ)
    (htLD : DepthOk 12 tL)
    (htL : ∀ a b : Fin 6 → D4, getPath (pairList6 a b) tL =
      Fintype.card { g : Fin (kL + 1) → Fin 6 → D4 //
        GoodCols6 1 kL g ∧ g ⟨kL - 1, by omega⟩ = a ∧ g ⟨kL, by omega⟩ = b })
    (htR : ∀ a b : Fin 6 → D4, getPath (pairList6 a b) tR =
      Fintype.card { g : Fin (kR + 1) → Fin 6 → D4 //
        GoodCols6 1 kR g ∧ g ⟨kR - 1, by omega⟩ = a ∧ g ⟨kR, by omega⟩ = b })
    (hAD1 : ∀ (v : Rect 6 (kL + kR)), Good_AD 6 (kL + kR) v →
      ∀ j, 1 ≤ j → j + 5 ≤ kL + kR → AD (ent v) 1 j)
    (hADR3 : ∀ (v : Rect 6 (kL + kR)), Good_AD 6 (kL + kR) v →
      ∀ j, 3 ≤ j → j + 3 ≤ kL + kR → AD (ent v) 3 j) :
    Fintype.card { v : Rect 6 (kL + kR) // Good_AD 6 (kL + kR) v } = join6 tL tR := by
  refine split_join6_card 1 kL kR (by omega) hkR (Or.inr hkL) tL tR htLD htL htR
    (Good_AD 6 (kL + kR))
    (fun k v => ⟨fun h => by
      have h' := shiftK_goodAD (-k) h
      have hv : shiftK (-k) (shiftK k v) = v := by ext i j; simp [shiftK]
      rwa [hv] at h', shiftK_goodAD k⟩)
    (fun u => by
      have had_conv : ∀ (r c : ℕ) (hr : r + 1 < 6) (hc : c + 1 < kL + kR),
          AD (ent u) r c ↔
            colsOfRect u ⟨c + 1, by omega⟩ ⟨r, by omega⟩ = colsOfRect u ⟨c, by omega⟩ ⟨r + 1, by omega⟩ := by
        intro r c hr hc
        simp only [AD, ent_val _ (by omega : r + 1 < 6) (by omega : c < kL + kR),
          ent_val _ (by omega : r < 6) (by omega : c + 1 < kL + kR), colsOfRect]
        constructor
        · intro h; exact congrArg D4.ofFin4 (Fin.ext h.symm)
        · intro h
          have h' := congrArg D4.toFin4 h
          simp only [D4.toFin4_ofFin4] at h'
          exact congrArg Fin.val h'.symm
      constructor
      · rintro ⟨hu, hu0⟩
        have hgr := (goodR_6_iff_cols u).mp hu.1
        have h1 := hAD1 u hu
        have h3 := hADR3 u hu
        refine ⟨by show D4.ofFin4 (u 0 ⟨0, by omega⟩) = .d0; simp [hu0, D4.ofFin4],
          hgr.1, hgr.2, fun j hj => ?_, fun j hj => ?_⟩
        · unfold adStepCond
          simp only [show ¬(1 = 0) by omega, false_or]
          by_cases hj0 : j = 0
          · simp [hj0]
          · by_cases hj1 : j = 1
            · subst hj1; simp only [show ¬(1 = 0) by omega, ↓reduceIte]
              exact (had_conv 1 1 (by omega) (by omega)).mp (h1 1 (by omega) (by omega))
            · by_cases hj2 : j = 2
              · subst hj2; simp only [show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ↓reduceIte]
                exact ⟨(had_conv 1 2 (by omega) (by omega)).mp (h1 2 (by omega) (by omega)),
                       (had_conv 2 2 (by omega) (by omega)).mp (hu.2 2 2 (by omega) (by omega) (by omega) (by omega))⟩
              · simp only [hj0, hj1, hj2, ↓reduceIte]
                exact ⟨(had_conv 2 j (by omega) (by omega)).mp (hu.2 2 j (by omega) (by omega) (by omega) (by omega)),
                       (had_conv 3 j (by omega) (by omega)).mp (h3 j (by omega) (by omega))⟩
        · unfold adStepCond
          simp only [show ¬(1 = 0) by omega, false_or]
          have hrev_eq : ∀ (r c : ℕ) (hr : r + 1 < 6) (hc : c + 1 < kR + 1),
              (revSub (colsOfRect u ⟨kL + kR - 1, by omega⟩ 5) (colsOfRect u ⟨kL + kR - 1 - (c + 1), by omega⟩) ⟨r, by omega⟩ =
               revSub (colsOfRect u ⟨kL + kR - 1, by omega⟩ 5) (colsOfRect u ⟨kL + kR - 1 - c, by omega⟩) ⟨r + 1, by omega⟩) ↔
              AD (ent u) (4 - r) (kL + kR - 2 - c) := by
            intro r c hr hc
            dsimp only [revSub]
            rw [D4.sub4_inj]
            have er0 : (⟨5 - r, by omega⟩ : Fin 6) = ⟨(4 - r) + 1, by omega⟩ := Fin.ext (by simp; omega)
            have er1 : (⟨5 - (r + 1), by omega⟩ : Fin 6) = ⟨4 - r, by omega⟩ := Fin.ext (by simp)
            have ec0 : (⟨kL + kR - 1 - (c + 1), by omega⟩ : Fin (kL + kR)) = ⟨kL + kR - 2 - c, by omega⟩ :=
              Fin.ext (by simp; omega)
            have ec1 : (⟨kL + kR - 1 - c, by omega⟩ : Fin (kL + kR)) = ⟨(kL + kR - 2 - c) + 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [er0, er1, ec0, ec1]
            exact eq_comm.trans (had_conv (4 - r) (kL + kR - 2 - c) (by omega) (by omega)).symm
          by_cases hj0 : j = 0
          · simp [hj0]
          · by_cases hj1 : j = 1
            · subst hj1; simp only [show ¬(1 = 0) by omega, ↓reduceIte]
              exact (hrev_eq 1 1 (by omega) (by omega)).mpr (h3 (kL + kR - 3) (by omega) (by omega))
            · by_cases hj2 : j = 2
              · subst hj2; simp only [show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ↓reduceIte]
                exact ⟨(hrev_eq 1 2 (by omega) (by omega)).mpr (h3 (kL + kR - 4) (by omega) (by omega)),
                       (hrev_eq 2 2 (by omega) (by omega)).mpr (hu.2 2 (kL + kR - 4) (by omega) (by omega) (by omega) (by omega))⟩
              · simp only [hj0, hj1, hj2, ↓reduceIte]
                exact ⟨(hrev_eq 2 j (by omega) (by omega)).mpr (hu.2 2 (kL + kR - 2 - j) (by omega) (by omega) (by omega) (by omega)),
                       (hrev_eq 3 j (by omega) (by omega)).mpr (h1 (kL + kR - 2 - j) (by omega) (by omega))⟩
      · rintro ⟨h0, hp, ht, hL, hR⟩
        have hgr : GoodR 6 (kL + kR) u := (goodR_6_iff_cols u).mpr ⟨hp, ht⟩
        have hu0 : u 0 ⟨0, by omega⟩ = 0 := by
          have h0' : D4.ofFin4 (u 0 ⟨0, by omega⟩) = .d0 := h0
          have h0'' : (D4.ofFin4 (u 0 ⟨0, by omega⟩)).toFin4 = D4.d0.toFin4 := congrArg D4.toFin4 h0'
          rwa [D4.toFin4_ofFin4] at h0''
        refine ⟨⟨hgr, fun r c hr1 hr2 hc1 hc2 => ?_⟩, hu0⟩
        have hr_eq : r = 2 := by omega
        subst hr_eq
        rw [had_conv 2 c (by omega) (by omega)]
        by_cases hcL : c < kL
        · have had := hL c hcL
          unfold adStepCond at had
          simp only [show ¬(1 = 0) by omega, false_or] at had
          by_cases hc0 : c = 0
          · exfalso; omega
          · by_cases hc1' : c = 1
            · exfalso; omega
            · by_cases hc2' : c = 2
              · subst hc2'; simp only [show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ↓reduceIte] at had
                exact had.2
              · simp only [hc0, hc1', hc2', ↓reduceIte] at had
                exact had.1
        · let j := kL + kR - 2 - c
          have hj_lt : j < kR := by omega
          have hj_ge2 : 2 ≤ j := by omega
          have had := hR j hj_lt
          unfold adStepCond at had
          simp only [show ¬(1 = 0) by omega, false_or] at had
          have hback : ∀ (h : revSub (colsOfRect u ⟨kL + kR - 1, by omega⟩ 5)
              (colsOfRect u ⟨kL + kR - 1 - (j + 1), by omega⟩) ⟨2, by omega⟩ =
            revSub (colsOfRect u ⟨kL + kR - 1, by omega⟩ 5)
              (colsOfRect u ⟨kL + kR - 1 - j, by omega⟩) ⟨3, by omega⟩),
            colsOfRect u ⟨c + 1, by omega⟩ ⟨2, by omega⟩ =
            colsOfRect u ⟨c, by omega⟩ ⟨3, by omega⟩ := fun h => by
            dsimp only [revSub] at h
            rw [D4.sub4_inj] at h
            have ec0 : (⟨kL + kR - 1 - (j + 1), by omega⟩ : Fin (kL + kR)) = ⟨c, by omega⟩ :=
              Fin.ext (by simp [j]; omega)
            have ec1 : (⟨kL + kR - 1 - j, by omega⟩ : Fin (kL + kR)) = ⟨c + 1, by omega⟩ :=
              Fin.ext (by simp [j]; omega)
            change colsOfRect u ⟨kL + kR - 1 - (j + 1), by omega⟩ ⟨3, by omega⟩ =
                   colsOfRect u ⟨kL + kR - 1 - j, by omega⟩ ⟨2, by omega⟩ at h
            rw [ec0, ec1] at h
            exact h.symm
          by_cases hj0 : j = 0
          · exfalso; omega
          · by_cases hj1 : j = 1
            · exfalso; omega
            · by_cases hj2 : j = 2
              · simp only [hj0, hj1, if_pos hj2] at had
                exact hback had.2
              · simp only [hj0, hj1, hj2, ↓reduceIte] at had
                exact hback had.1)


-- ============================================================
-- R = 6, C >= 14: Kernels, sumLeftEnd invariance, and Phase Bijection
-- ============================================================

def all4 (P : ℕ → Bool) : Bool := P 0 && P 1 && P 2 && P 3
def all3ne (x : ℕ) (P : ℕ → Bool) : Bool :=
  all4 fun y => if y == x then true else P y

lemma all4_elim {P : ℕ → Bool} (h : all4 P = true) {x : ℕ} (hx : x < 4) : P x = true := by
  simp only [all4, Bool.and_eq_true] at h
  interval_cases x <;> tauto

lemma all3ne_elim {x : ℕ} {P : ℕ → Bool} (h : all3ne x P = true) {y : ℕ} (hy : y < 4) (hne : y ≠ x) :
    P y = true := by
  have h' := all4_elim h hy
  simpa [hne] using h'

def top_4col_gen_kbool : Bool :=
  all4 fun b0 => all3ne b0 fun b1 =>
  all4 fun x0 => all4 fun x1 => all4 fun x2 => all4 fun x3 => all4 fun y13 =>
  if !(ups6 x0 x1 x2 b0 b0 b0 && ups6 x1 x2 x3 y13 b0 b0 &&
       ups6 x0 x1 b0 b0 b0 b0 && ups6 x1 x2 b0 b1 b0 b0 && ups6 x2 x3 y13 b1 b1 b0 &&
       ups6 b0 b0 y13 b1 b1 b0 && ups6 b0 y13 b1 b1 b1 b1) then true
  else x1 == b0

lemma top_4col_gen_kbool_true : top_4col_gen_kbool = true := by decide

lemma top_4col_kernel_gen (b0 b1 x0 x1 x2 x3 y13 : Fin 4) (h01 : b0 ≠ b1)
    (h1 : ups6 x0.val x1.val x2.val b0.val b0.val b0.val = true)
    (h2 : ups6 x1.val x2.val x3.val y13.val b0.val b0.val = true)
    (h3 : ups6 x0.val x1.val b0.val b0.val b0.val b0.val = true)
    (h4 : ups6 x1.val x2.val b0.val b1.val b0.val b0.val = true)
    (h5 : ups6 x2.val x3.val y13.val b1.val b1.val b0.val = true)
    (h6 : ups6 b0.val b0.val y13.val b1.val b1.val b0.val = true)
    (h7 : ups6 b0.val y13.val b1.val b1.val b1.val b1.val = true) :
    x1 = b0 := by
  have h := top_4col_gen_kbool_true
  unfold top_4col_gen_kbool at h
  have h := all4_elim h b0.isLt
  have h := all3ne_elim h b1.isLt (fun e => h01 (Fin.ext e.symm))
  have h := all4_elim h x0.isLt
  have h := all4_elim h x1.isLt
  have h := all4_elim h x2.isLt
  have h := all4_elim h x3.isLt
  have h := all4_elim h y13.isLt
  have hcond : (ups6 x0.val x1.val x2.val b0.val b0.val b0.val &&
      ups6 x1.val x2.val x3.val y13.val b0.val b0.val &&
      ups6 x0.val x1.val b0.val b0.val b0.val b0.val &&
      ups6 x1.val x2.val b0.val b1.val b0.val b0.val &&
      ups6 x2.val x3.val y13.val b1.val b1.val b0.val &&
      ups6 b0.val b0.val y13.val b1.val b1.val b0.val &&
      ups6 b0.val y13.val b1.val b1.val b1.val b1.val) = true := by
    simp [h1, h2, h3, h4, h5, h6, h7]
  simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h
  exact Fin.ext h

def bot_4col_kbool : Bool :=
  all4 fun b0 => all3ne b0 fun b1 => all3ne b1 fun b2 =>
  all4 fun x0 => all4 fun x1 => all4 fun x2 => all4 fun x3 =>
  if !(ups6 b1 b1 b1 x2 x1 x0 && ups6 b1 b1 b2 x3 x2 x1 &&
       ups6 b0 b1 b1 x1 x0 b1 && ups6 b1 b1 b1 x2 x1 b1 && ups6 b1 b1 b2 x3 x2 b1) then true
  else x1 == b1

lemma bot_4col_kbool_true : bot_4col_kbool = true := by decide

lemma bot_4col_kernel (b0 b1 b2 x0 x1 x2 x3 : Fin 4) (h01 : b0 ≠ b1) (h12 : b1 ≠ b2)
    (h1 : ups6 b1.val b1.val b1.val x2.val x1.val x0.val = true)
    (h2 : ups6 b1.val b1.val b2.val x3.val x2.val x1.val = true)
    (h3 : ups6 b0.val b1.val b1.val x1.val x0.val b1.val = true)
    (h4 : ups6 b1.val b1.val b1.val x2.val x1.val b1.val = true)
    (h5 : ups6 b1.val b1.val b2.val x3.val x2.val b1.val = true) :
    x1 = b1 := by
  have h := bot_4col_kbool_true
  unfold bot_4col_kbool at h
  have h := all4_elim h b0.isLt
  have h := all3ne_elim h b1.isLt (fun e => h01 (Fin.ext e.symm))
  have h := all3ne_elim h b2.isLt (fun e => h12 (Fin.ext e.symm))
  have h := all4_elim h x0.isLt
  have h := all4_elim h x1.isLt
  have h := all4_elim h x2.isLt
  have h := all4_elim h x3.isLt
  have hcond : (ups6 b1.val b1.val b1.val x2.val x1.val x0.val &&
      ups6 b1.val b1.val b2.val x3.val x2.val x1.val &&
      ups6 b0.val b1.val b1.val x1.val x0.val b1.val &&
      ups6 b1.val b1.val b1.val x2.val x1.val b1.val &&
      ups6 b1.val b1.val b2.val x3.val x2.val b1.val) = true := by
    simp [h1, h2, h3, h4, h5]
  simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h
  exact Fin.ext h

def constCol (b0 b1 : D4) : Fin 6 → D4 := fun i => if i.val < 3 then b0 else b1

def midCol1 (b0 b1 x1 y1 : D4) : Fin 6 → D4 :=
  fun i => match i with | 0 => x1 | 1 => b0 | 2 => b1 | 3 => b1 | 4 => b1 | 5 => y1

def midCol2 (b1 b2 x2 y2 : D4) : Fin 6 → D4 :=
  fun i => match i with | 0 => x2 | 1 => b1 | 2 => b1 | 3 => b1 | 4 => b2 | 5 => y2

def mid_4col_kbool : Bool :=
  all4 fun b0 => all3ne b0 fun b1 => all3ne b1 fun b2 =>
  all4 fun x1 => all4 fun y1 => all4 fun x2 => all4 fun y2 =>
    let lhs :=
      ups6 b0 b0 b1 b1 b1 x1 && ups6 b0 b1 b1 b1 b1 b0 &&
      ups6 b1 b1 b1 b1 b1 b1 && ups6 b1 b1 b1 y1 b1 b1 &&
      ups6 x1 b1 b1 b1 b1 b0 && ups6 b0 b1 b1 b1 b1 x2 &&
      ups6 b1 b1 b1 b2 b1 b1 && ups6 b1 b1 b2 y2 y1 b1 &&
      ups6 b1 b1 b1 b2 b2 b1 && ups6 b1 b1 b2 b2 b2 b1 &&
      ups6 b1 b2 b2 b2 b2 y2 && ups6 b2 b2 b2 b2 b2 b2 &&
      ups6 x1 b0 x2 b1 b1 b0 && ups6 b0 b1 b1 b1 b1 b1 &&
      ups6 b1 b1 b1 b1 b1 b1 && ups6 b1 b1 b1 b2 b1 b1 &&
      ups6 b1 b1 b2 y2 y1 b1 &&
      ups6 x1 x2 b1 b1 b1 b0 && ups6 b0 b1 b1 b1 b1 b1 &&
      ups6 b1 b1 b1 b2 b1 b1 && ups6 b1 b1 b2 b2 b2 b1 &&
      ups6 y1 y2 b2 b2 b2 b1
    let rhs :=
      (x1 == b0) && (y2 == b2) && inArc y1 b1 b2 && inArc x2 b1 b0
    lhs == rhs

-- Cleaner: use fin_cases / all4 directly with okPair6 & okTriple6 via D4.ofFin4!
def finCol0 (b0 b1 : ℕ) : Fin 6 → D4 :=
  constCol (D4.ofFin4 ⟨b0 % 4, Nat.mod_lt _ (by decide)⟩)
           (D4.ofFin4 ⟨b1 % 4, Nat.mod_lt _ (by decide)⟩)

def mid_4col_bool : Bool :=
  all4 fun b0 => all3ne b0 fun b1 => all3ne b1 fun b2 =>
  all4 fun x1 => all4 fun y1 => all4 fun x2 => all4 fun y2 =>
    let db0 := D4.ofFin4 ⟨b0 % 4, Nat.mod_lt _ (by decide)⟩
    let db1 := D4.ofFin4 ⟨b1 % 4, Nat.mod_lt _ (by decide)⟩
    let db2 := D4.ofFin4 ⟨b2 % 4, Nat.mod_lt _ (by decide)⟩
    let dx1 := D4.ofFin4 ⟨x1 % 4, Nat.mod_lt _ (by decide)⟩
    let dy1 := D4.ofFin4 ⟨y1 % 4, Nat.mod_lt _ (by decide)⟩
    let dx2 := D4.ofFin4 ⟨x2 % 4, Nat.mod_lt _ (by decide)⟩
    let dy2 := D4.ofFin4 ⟨y2 % 4, Nat.mod_lt _ (by decide)⟩
    let c0 := constCol db0 db1
    let c1 := midCol1 db0 db1 dx1 dy1
    let c2 := midCol2 db1 db2 dx2 dy2
    let c3 := constCol db1 db2
    (okPair6 c0 c1 && okPair6 c1 c2 && okPair6 c2 c3 &&
     okTriple6 c0 c1 c2 && okTriple6 c1 c2 c3) ==
    ((x1 == b0) && (y2 == b2) && inArc y1 b1 b2 && inArc x2 b1 b0)

lemma mid_4col_bool_true : mid_4col_bool = true := by decide

lemma mid_4col_iff (b0 b1 b2 x1 y1 x2 y2 : D4) (h01 : b0 ≠ b1) (h12 : b1 ≠ b2) :
    (okPair6 (constCol b0 b1) (midCol1 b0 b1 x1 y1) = true ∧
     okPair6 (midCol1 b0 b1 x1 y1) (midCol2 b1 b2 x2 y2) = true ∧
     okPair6 (midCol2 b1 b2 x2 y2) (constCol b1 b2) = true ∧
     okTriple6 (constCol b0 b1) (midCol1 b0 b1 x1 y1) (midCol2 b1 b2 x2 y2) = true ∧
     okTriple6 (midCol1 b0 b1 x1 y1) (midCol2 b1 b2 x2 y2) (constCol b1 b2) = true) ↔
    (x1 = b0 ∧ y2 = b2 ∧
     inArc y1.toNat b1.toNat b2.toNat = true ∧
     inArc x2.toNat b1.toNat b0.toNat = true) := by
  have hb0 : b0.toFin4.val < 4 := b0.toFin4.isLt
  have hb1 : b1.toFin4.val < 4 := b1.toFin4.isLt
  have hb2 : b2.toFin4.val < 4 := b2.toFin4.isLt
  have h := mid_4col_bool_true
  unfold mid_4col_bool at h
  have h := all4_elim h hb0
  have h := all3ne_elim h hb1 (fun e => h01 (d4EquivFin4.injective (Fin.ext e.symm)))
  have h := all3ne_elim h hb2 (fun e => h12 (d4EquivFin4.injective (Fin.ext e.symm)))
  have h := all4_elim h x1.toFin4.isLt
  have h := all4_elim h y1.toFin4.isLt
  have h := all4_elim h x2.toFin4.isLt
  have h := all4_elim h y2.toFin4.isLt
  have hfix : ∀ d : D4, D4.ofFin4 ⟨d.toFin4.val % 4, Nat.mod_lt _ (by decide)⟩ = d := fun d => by
    cases d <;> rfl
  have htn : ∀ d : D4, d.toFin4.val = d.toNat := fun d => by cases d <;> rfl
  dsimp only at h
  simp only [hfix] at h
  have h' : ((okPair6 (constCol b0 b1) (midCol1 b0 b1 x1 y1) &&
      okPair6 (midCol1 b0 b1 x1 y1) (midCol2 b1 b2 x2 y2) &&
      okPair6 (midCol2 b1 b2 x2 y2) (constCol b1 b2) &&
      okTriple6 (constCol b0 b1) (midCol1 b0 b1 x1 y1) (midCol2 b1 b2 x2 y2) &&
      okTriple6 (midCol1 b0 b1 x1 y1) (midCol2 b1 b2 x2 y2) (constCol b1 b2)) = true) ↔
    (((x1.toFin4.val == b0.toFin4.val) && (y2.toFin4.val == b2.toFin4.val) &&
      inArc y1.toFin4.val b1.toFin4.val b2.toFin4.val &&
      inArc x2.toFin4.val b1.toFin4.val b0.toFin4.val) = true) := by
    have hbeq : ∀ a b : Bool, (a == b) = true → a = b := fun a b hab => by
      cases a <;> cases b <;> simp_all
    rw [hbeq _ _ h]
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc, htn] at h'
  have heq_x1 : (x1.toNat = b0.toNat) ↔ x1 = b0 := by
    cases x1 <;> cases b0 <;> decide
  have heq_y2 : (y2.toNat = b2.toNat) ↔ y2 = b2 := by
    cases y2 <;> cases b2 <;> decide
  rw [heq_x1, heq_y2] at h'
  exact h'

def leftCol (a0 a1 a2 b0 b1 a5 : D4) : Fin 6 → D4 :=
  fun i => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | 5 => a5

def left_triple_bool : Bool :=
  all4 fun b0 => all3ne b0 fun b1 => all3ne b1 fun b2 =>
  all4 fun a0 => all4 fun a1 => all4 fun a2 => all4 fun a5 => all4 fun y1 =>
    let db0 := D4.ofFin4 ⟨b0 % 4, Nat.mod_lt _ (by decide)⟩
    let db1 := D4.ofFin4 ⟨b1 % 4, Nat.mod_lt _ (by decide)⟩
    let da0 := D4.ofFin4 ⟨a0 % 4, Nat.mod_lt _ (by decide)⟩
    let da1 := D4.ofFin4 ⟨a1 % 4, Nat.mod_lt _ (by decide)⟩
    let da2 := D4.ofFin4 ⟨a2 % 4, Nat.mod_lt _ (by decide)⟩
    let da5 := D4.ofFin4 ⟨a5 % 4, Nat.mod_lt _ (by decide)⟩
    let dy1 := D4.ofFin4 ⟨y1 % 4, Nat.mod_lt _ (by decide)⟩
    let a := leftCol da0 da1 da2 db0 db1 da5
    let b := constCol db0 db1
    let c1 := midCol1 db0 db1 db0 dy1
    if !(okPair6 a b && inArc y1 b1 b2) then true
    else (a1 == b0) && (a2 == b0) && okTriple6 a b c1

lemma left_triple_bool_true : left_triple_bool = true := by decide

lemma left_triple_auto (b0 b1 b2 y1 : D4) (a : Fin 6 → D4)
    (h01 : b0 ≠ b1) (h12 : b1 ≠ b2) (ha3 : a 3 = b0) (ha4 : a 4 = b1)
    (hp : okPair6 a (constCol b0 b1) = true)
    (hy1 : inArc y1.toNat b1.toNat b2.toNat = true) :
    a 1 = b0 ∧ a 2 = b0 ∧ okTriple6 a (constCol b0 b1) (midCol1 b0 b1 b0 y1) = true := by
  have h := left_triple_bool_true
  unfold left_triple_bool at h
  have h := all4_elim h b0.toFin4.isLt
  have h := all3ne_elim h b1.toFin4.isLt (fun e => h01 (d4EquivFin4.injective (Fin.ext e.symm)))
  have h := all3ne_elim h b2.toFin4.isLt (fun e => h12 (d4EquivFin4.injective (Fin.ext e.symm)))
  have h := all4_elim h (a 0).toFin4.isLt
  have h := all4_elim h (a 1).toFin4.isLt
  have h := all4_elim h (a 2).toFin4.isLt
  have h := all4_elim h (a 5).toFin4.isLt
  have h := all4_elim h y1.toFin4.isLt
  have hfix : ∀ d : D4, D4.ofFin4 ⟨d.toFin4.val % 4, Nat.mod_lt _ (by decide)⟩ = d := fun d => by
    cases d <;> rfl
  have htn : ∀ d : D4, d.toFin4.val = d.toNat := fun d => by cases d <;> rfl
  have ha_eq : leftCol (a 0) (a 1) (a 2) b0 b1 (a 5) = a := by
    ext i; fin_cases i <;> simp [leftCol, ha3, ha4]
  dsimp only at h
  simp only [hfix] at h
  simp only [htn, ha_eq] at h
  have hcond : (okPair6 a (constCol b0 b1) && inArc y1.toNat b1.toNat b2.toNat) = true := by
    simp [hp, hy1]
  rw [hcond] at h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
  have heq1 : (a 1).toNat = b0.toNat → a 1 = b0 := by cases a 1 <;> cases b0 <;> decide
  have heq2 : (a 2).toNat = b0.toNat → a 2 = b0 := by cases a 2 <;> cases b0 <;> decide
  exact ⟨heq1 h.1.1, heq2 h.1.2, h.2⟩

lemma right_triple_auto (bprev b0 b1 x2 : D4) (d : Fin 6 → D4)
    (hp0 : bprev ≠ b0) (h01 : b0 ≠ b1) (hd1 : d 1 = b0) (hd2 : d 2 = b1)
    (hp : okPair6 (constCol b0 b1) d = true)
    (hx2 : inArc x2.toNat b0.toNat bprev.toNat = true) :
    d 3 = b1 ∧ d 4 = b1 ∧ okTriple6 (midCol2 b0 b1 x2 b1) (constCol b0 b1) d = true := by
  let a : Fin 6 → D4 := revSub .d0 d
  have hsub0 : ∀ x : D4, D4.sub4 .d0 x = x := fun x => by cases x <;> rfl
  have ha3 : a 3 = b1 := by dsimp [a, revSub]; change D4.sub4 .d0 (d 2) = b1; rw [hd2, hsub0]
  have ha4 : a 4 = b0 := by dsimp [a, revSub]; change D4.sub4 .d0 (d 1) = b0; rw [hd1, hsub0]
  have hrev_const : revSub .d0 (constCol b0 b1) = constCol b1 b0 := by
    ext i; fin_cases i <;> simp [revSub, constCol, hsub0]
  have hap : okPair6 a (constCol b1 b0) = true := by
    rw [← hrev_const]
    have e : a = revSub .d0 d := rfl
    rw [e, okPair6_revSub]
    exact hp
  have hr := left_triple_auto b1 b0 bprev x2 a h01.symm hp0.symm ha3 ha4 hap hx2
  refine ⟨?_, ?_, ?_⟩
  · have h1 : a 2 = b1 := hr.2.1
    change D4.sub4 .d0 (d ⟨5 - 2, by omega⟩) = b1 at h1
    rw [show (⟨5 - 2, by omega⟩ : Fin 6) = 3 by rfl, hsub0] at h1
    exact h1
  · have h2 : a 1 = b1 := hr.1
    change D4.sub4 .d0 (d ⟨5 - 1, by omega⟩) = b1 at h2
    rw [show (⟨5 - 1, by omega⟩ : Fin 6) = 4 by rfl, hsub0] at h2
    exact h2
  · have ht := hr.2.2
    have hrev_mid : revSub .d0 (midCol1 b1 b0 b1 x2) = midCol2 b0 b1 x2 b1 := by
      ext i; fin_cases i <;> simp [revSub, midCol1, midCol2, hsub0]
    have hrev_const' : revSub .d0 (constCol b1 b0) = constCol b0 b1 := by
      ext i; fin_cases i <;> simp [revSub, constCol, hsub0]
    have hrev_a : revSub .d0 a = d := by
      ext i; dsimp [a, revSub]; rw [hsub0]; exact congrArg d (Fin.ext (by simp; omega))
    rw [← hrev_mid, ← hrev_const', ← hrev_a, okTriple6_revSub]
    exact ht

def mid_join_bool : Bool :=
  all4 fun b0 => all3ne b0 fun b1 => all3ne b1 fun b2 => all3ne b2 fun b3 =>
  all4 fun x2 => all4 fun y1 =>
    if inArc x2 b1 b0 && inArc y1 b2 b3 then
      let db1 := D4.ofFin4 ⟨b1 % 4, Nat.mod_lt _ (by decide)⟩
      let db2 := D4.ofFin4 ⟨b2 % 4, Nat.mod_lt _ (by decide)⟩
      let dx2 := D4.ofFin4 ⟨x2 % 4, Nat.mod_lt _ (by decide)⟩
      let dy1 := D4.ofFin4 ⟨y1 % 4, Nat.mod_lt _ (by decide)⟩
      okTriple6 (midCol2 db1 db2 dx2 db2) (constCol db1 db2) (midCol1 db1 db2 db1 dy1)
    else true

lemma mid_join_bool_true : mid_join_bool = true := by decide

lemma mid_join_triple (b0 b1 b2 b3 x2 y1 : D4)
    (h01 : b0 ≠ b1) (h12 : b1 ≠ b2) (h23 : b2 ≠ b3)
    (hx2 : inArc x2.toNat b1.toNat b0.toNat = true)
    (hy1 : inArc y1.toNat b2.toNat b3.toNat = true) :
    okTriple6 (midCol2 b1 b2 x2 b2) (constCol b1 b2) (midCol1 b1 b2 b1 y1) = true := by
  have h := mid_join_bool_true
  unfold mid_join_bool at h
  have h := all4_elim h b0.toFin4.isLt
  have h := all3ne_elim h b1.toFin4.isLt (fun e => h01 (d4EquivFin4.injective (Fin.ext e.symm)))
  have h := all3ne_elim h b2.toFin4.isLt (fun e => h12 (d4EquivFin4.injective (Fin.ext e.symm)))
  have h := all3ne_elim h b3.toFin4.isLt (fun e => h23 (d4EquivFin4.injective (Fin.ext e.symm)))
  have h := all4_elim h x2.toFin4.isLt
  have h := all4_elim h y1.toFin4.isLt
  have hfix : ∀ d : D4, D4.ofFin4 ⟨d.toFin4.val % 4, Nat.mod_lt _ (by decide)⟩ = d := fun d => by
    cases d <;> rfl
  have htn : ∀ d : D4, d.toFin4.val = d.toNat := fun d => by cases d <;> rfl
  dsimp only at h
  simp only [hfix] at h
  simp only [htn, hx2, hy1, Bool.and_self, ↓reduceIte] at h
  exact h

def sumLeftEnd_fn : List D4 → ℕ → ℕ
  | [_a0, b0, _a1, b1, _a2, b2, _a3, b3, _a4, b4, _a5, b5], v =>
    if b0 == b1 && b1 == b2 && b3 == b4 && b4 == b5 && b2 != b3 then
      v * (b3.sub4 b2).toNat
    else 0
  | _, _ => 0

lemma sumLeftEnd_fn_zero (p : List D4) : sumLeftEnd_fn p 0 = 0 := by
  unfold sumLeftEnd_fn
  split <;> simp

lemma sumLeftEnd_eq_fn (t : Trie4 ℕ) :
    sumLeftEnd t = sumTrieWithPath 12 [] sumLeftEnd_fn t := by
  unfold sumLeftEnd
  refine congrArg (fun f => sumTrieWithPath 12 [] f t) ?_
  ext p v
  rcases p with _ | ⟨a0, _ | ⟨b0, _ | ⟨a1, _ | ⟨b1, _ | ⟨a2, _ | ⟨b2,
    _ | ⟨a3, _ | ⟨b3, _ | ⟨a4, _ | ⟨b4, _ | ⟨a5, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals rfl

def LCount (t : Trie4 ℕ) (b0 b1 : D4) : ℕ :=
  ∑ a : Fin 6 → D4, getPath (pairList6 a (constCol b0 b1)) t

def LTot (t : Trie4 ℕ) (b0 b1 : D4) : ℕ :=
  ∑ k0 : D4, LCount t (k0.sub4 b0) (k0.sub4 b1)

lemma sumLeftEnd_eq_LCount (t : Trie4 ℕ) (ht : DepthOk 12 t) :
    sumLeftEnd t =
      ∑ b0 : D4, ∑ b1 : D4,
        if b0 ≠ b1 then LCount t b0 b1 * top_k b0.toFin4 b1.toFin4 else 0 := by
  rw [sumLeftEnd_eq_fn, sumTrieWithPath_pair t ht sumLeftEnd_fn sumLeftEnd_fn_zero]
  rw [Finset.sum_comm]
  have hb_split : ∀ b : Fin 6 → D4,
      (∑ a : Fin 6 → D4, sumLeftEnd_fn (pairList6 a b) (getPath (pairList6 a b) t)) =
      if b 0 = b 1 ∧ b 1 = b 2 ∧ b 3 = b 4 ∧ b 4 = b 5 ∧ b 2 ≠ b 3 then
        LCount t (b 2) (b 3) * top_k (b 2).toFin4 (b 3).toFin4 else 0 := by
    intro b
    by_cases hcond : b 0 = b 1 ∧ b 1 = b 2 ∧ b 3 = b 4 ∧ b 4 = b 5 ∧ b 2 ≠ b 3
    · rw [if_pos hcond]
      have hconst : b = constCol (b 2) (b 3) := by
        ext i; fin_cases i <;> simp [constCol, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1]
      have htop : ((b 3).sub4 (b 2)).toNat = top_k (b 2).toFin4 (b 3).toFin4 := by
        rw [D4_toNat_eq_toFin4, D4.sub4_toFin4]; rfl
      dsimp only [LCount]
      rw [← hconst, ← htop, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [pairList6, sumLeftEnd_fn]
      have hne25 : b 2 ≠ b 5 := by rw [← hcond.2.2.2.1, ← hcond.2.2.1]; exact hcond.2.2.2.2
      simp [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hne25]
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun a _ => ?_
      dsimp only [pairList6, sumLeftEnd_fn]
      have hbool : (b 0 == b 1 && b 1 == b 2 && b 3 == b 4 && b 4 == b 5 && b 2 != b 3) = false := by
        by_contra hc
        simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
        exact hcond ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
      simp [hbool]
  simp_rw [hb_split]
  have hcol : ∀ b0 b1 : D4,
      (∑ b : Fin 6 → D4, if b = constCol b0 b1 then
        (if b 0 = b 1 ∧ b 1 = b 2 ∧ b 3 = b 4 ∧ b 4 = b 5 ∧ b 2 ≠ b 3 then
          LCount t (b 2) (b 3) * top_k (b 2).toFin4 (b 3).toFin4 else 0) else 0) =
      if b0 ≠ b1 then LCount t b0 b1 * top_k b0.toFin4 b1.toFin4 else 0 := by
    intro b0 b1
    rw [Finset.sum_ite_eq' Finset.univ (constCol b0 b1)]
    simp [constCol]
  have heq_sum : (∑ b : Fin 6 → D4,
      if b 0 = b 1 ∧ b 1 = b 2 ∧ b 3 = b 4 ∧ b 4 = b 5 ∧ b 2 ≠ b 3 then
        LCount t (b 2) (b 3) * top_k (b 2).toFin4 (b 3).toFin4 else 0) =
      ∑ b : Fin 6 → D4, ∑ b0 : D4, ∑ b1 : D4, if b = constCol b0 b1 then
        (if b 0 = b 1 ∧ b 1 = b 2 ∧ b 3 = b 4 ∧ b 4 = b 5 ∧ b 2 ≠ b 3 then
          LCount t (b 2) (b 3) * top_k (b 2).toFin4 (b 3).toFin4 else 0) else 0 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hcond : b 0 = b 1 ∧ b 1 = b 2 ∧ b 3 = b 4 ∧ b 4 = b 5 ∧ b 2 ≠ b 3
    · have hconst : b = constCol (b 2) (b 3) := by
        ext i; fin_cases i <;> simp [constCol, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1]
      have huniq : ∀ b0 b1 : D4, b = constCol b0 b1 ↔ (b0 = b 2 ∧ b1 = b 3) := by
        intro b0 b1
        constructor
        · intro hb
          have h2 : b 2 = constCol b0 b1 2 := congrFun hb 2
          have h3 : b 3 = constCol b0 b1 3 := congrFun hb 3
          simp [constCol] at h2 h3
          exact ⟨h2.symm, h3.symm⟩
        · rintro ⟨rfl, rfl⟩; exact hconst
      simp_rw [huniq]
      rw [if_pos hcond]
      have h_eq : ∀ x : D4,
          (∑ y : D4, if x = b 2 ∧ y = b 3 then
            LCount t (b 2) (b 3) * top_k (b 2).toFin4 (b 3).toFin4 else 0) =
          if x = b 2 then LCount t (b 2) (b 3) * top_k (b 2).toFin4 (b 3).toFin4 else 0 := fun x => by
        by_cases hx : x = b 2 <;> simp [hx, Finset.sum_ite_eq']
      simp_rw [h_eq]
      simp [Finset.sum_ite_eq']
    · rw [if_neg hcond]
      simp [hcond]
  rw [heq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b0 _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b1 _ => hcol b0 b1

open Classical in
lemma LTot_mul_top_eq (t : Trie4 ℕ) (ht : DepthOk 12 t) (b1 : D4) :
    (∑ b0 : D4, if b0 ≠ b1 then LTot t b0 b1 * top_k b0.toFin4 b1.toFin4 else 0) =
      sumLeftEnd t := by
  rw [sumLeftEnd_eq_LCount t ht]
  dsimp only [LTot]
  have h1 : ∀ b0 : D4,
      (if b0 ≠ b1 then (∑ k0 : D4, LCount t (k0.sub4 b0) (k0.sub4 b1)) * top_k b0.toFin4 b1.toFin4 else 0) =
      ∑ k0 : D4, if k0.sub4 b0 ≠ k0.sub4 b1 then
        LCount t (k0.sub4 b0) (k0.sub4 b1) * top_k (k0.sub4 b0).toFin4 (k0.sub4 b1).toFin4 else 0 := by
    intro b0
    rw [Finset.sum_mul]
    by_cases hne : b0 ≠ b1
    · have hne' : ∀ k0 : D4, k0.sub4 b0 ≠ k0.sub4 b1 := fun k0 h => hne ((D4.sub4_inj k0 b0 b1).mp h)
      refine Eq.trans ?_ (Finset.sum_congr rfl fun k0 _ => (if_pos (hne' k0)).symm)
      rw [if_pos hne]
      refine Finset.sum_congr rfl fun k0 _ => congrArg (LCount t (k0.sub4 b0) (k0.sub4 b1) * ·) ?_
      simp [top_k, D4.sub4_toFin4]
    · rw [if_neg hne]
      symm
      refine Finset.sum_eq_zero fun k0 _ => ?_
      have he : b0 = b1 := not_not.mp hne
      subst he; simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  -- Reindex `(k0, b0)` via `(b0', b1') = (k0.sub4 b0, k0.sub4 b1)`!
  let E : D4 × D4 ≃ D4 × D4 :=
    { toFun := fun ⟨k0, b0⟩ => (k0.sub4 b0, k0.sub4 b1)
      invFun := fun ⟨b0', b1'⟩ => (b1'.sub4 b1, (b1'.sub4 b1).neg4.sub4 b0')
      left_inv := fun ⟨k0, b0⟩ => by
        cases k0 <;> cases b0 <;> cases b1 <;> rfl
      right_inv := fun ⟨b0', b1'⟩ => by
        cases b0' <;> cases b1' <;> cases b1 <;> rfl }
  have hL : (∑ k0 : D4, ∑ b0 : D4,
      if k0.sub4 b0 ≠ k0.sub4 b1 then
        LCount t (k0.sub4 b0) (k0.sub4 b1) * top_k (k0.sub4 b0).toFin4 (k0.sub4 b1).toFin4
      else 0) =
    ∑ p : D4 × D4,
      if p.1.sub4 p.2 ≠ p.1.sub4 b1 then
        LCount t (p.1.sub4 p.2) (p.1.sub4 b1) * top_k (p.1.sub4 p.2).toFin4 (p.1.sub4 b1).toFin4
      else 0 :=
    (Fintype.sum_prod_type (fun p : D4 × D4 =>
      if p.1.sub4 p.2 ≠ p.1.sub4 b1 then
        LCount t (p.1.sub4 p.2) (p.1.sub4 b1) * top_k (p.1.sub4 p.2).toFin4 (p.1.sub4 b1).toFin4
      else 0)).symm
  have hR : (∑ b0' : D4, ∑ b1' : D4,
      if b0' ≠ b1' then LCount t b0' b1' * top_k b0'.toFin4 b1'.toFin4 else 0) =
    ∑ p : D4 × D4,
      if p.1 ≠ p.2 then LCount t p.1 p.2 * top_k p.1.toFin4 p.2.toFin4 else 0 :=
    (Fintype.sum_prod_type (fun p : D4 × D4 =>
      if p.1 ≠ p.2 then LCount t p.1 p.2 * top_k p.1.toFin4 p.2.toFin4 else 0)).symm
  rw [hL, hR]
  exact Fintype.sum_equiv E _ _ fun ⟨k0, b0⟩ => rfl

lemma LTot_mul_bot_eq (t : Trie4 ℕ) (ht : DepthOk 12 t) (b0 : D4) :
    (∑ b1 : D4, if b0 ≠ b1 then bot_k b0.toFin4 b1.toFin4 * LTot t b1 b0 else 0) =
      sumLeftEnd t := by
  have hconv : ∀ b1 : D4,
      (if b0 ≠ b1 then bot_k b0.toFin4 b1.toFin4 * LTot t b1 b0 else 0) =
      (if b1 ≠ b0 then LTot t b1 b0 * top_k b1.toFin4 b0.toFin4 else 0) := fun b1 => by
    have htb : bot_k b0.toFin4 b1.toFin4 = top_k b1.toFin4 b0.toFin4 := rfl
    rw [htb, mul_comm]
    by_cases h : b0 ≠ b1
    · simp [h, h.symm]
    · have h' : b1 = b0 := (not_not.mp h).symm
      subst h'; simp
  simp_rw [hconv]
  exact LTot_mul_top_eq t ht b0

def GoodAlt (n : ℕ) (b : Fin n → D4) : Prop :=
  ∀ j : ℕ, (hj : j + 1 < n) → b ⟨j, by omega⟩ ≠ b ⟨j + 1, hj⟩

open Classical in
lemma sum_M_chain_alt (k : ℕ) (b0 : D4) :
    (∑ b : { b : Fin (k + 1) → D4 // b 0 = b0 ∧ GoodAlt (k + 1) b },
      ∏ t : Fin k, M_mat (b.1 t.castSucc).toFin4 (b.1 t.succ).toFin4) = 10 ^ k := by
  induction k generalizing b0 with
  | zero =>
    have huniq : Fintype.card { b : Fin 1 → D4 // b 0 = b0 ∧ GoodAlt 1 b } = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => b0, rfl, fun j hj => by omega⟩, fun ⟨b, hb, _⟩ => by
        apply Subtype.ext; ext i; fin_cases i; exact hb⟩
    have hprod : ∀ b : { b : Fin 1 → D4 // b 0 = b0 ∧ GoodAlt 1 b },
        (∏ t : Fin 0, M_mat (b.1 t.castSucc).toFin4 (b.1 t.succ).toFin4) = 1 := fun _ => by
      simp
    simp_rw [hprod]
    rw [Finset.sum_const, Finset.card_univ, huniq]
    simp
  | succ k ih =>
    let E : { b : Fin (k + 2) → D4 // b 0 = b0 ∧ GoodAlt (k + 2) b } ≃
        Σ b1 : { b1 : D4 // b0 ≠ b1 },
          { b' : Fin (k + 1) → D4 // b' 0 = b1.1 ∧ GoodAlt (k + 1) b' } :=
      { toFun := fun ⟨b, hb0, hg⟩ =>
          ⟨⟨b 1, by rw [← hb0]; exact hg 0 (by omega)⟩,
           ⟨fun i => b i.succ, rfl, fun j hj => hg (j + 1) (by omega)⟩⟩
        invFun := fun ⟨⟨b1, hb01⟩, ⟨b', hb'0, hg'⟩⟩ =>
          ⟨Fin.cons b0 b', by simp, fun j hj => by
            cases j with
            | zero =>
              rw [show (⟨0, by omega⟩ : Fin (k + 2)) = 0 from rfl,
                  show (⟨0 + 1, hj⟩ : Fin (k + 2)) = Fin.succ 0 from rfl]
              simp only [Fin.cons_zero, Fin.cons_succ]
              rw [hb'0]; exact hb01
            | succ j => exact hg' j (by omega)⟩
        left_inv := fun ⟨b, hb0, hg⟩ => by
          apply Subtype.ext; ext i
          refine Fin.cases ?_ ?_ i
          · simp [hb0]
          · intro j; simp
        right_inv := fun ⟨⟨b1, hb01⟩, ⟨b', hb'0, hg'⟩⟩ => by
          refine Sigma.ext (Subtype.ext (by simp [hb'0])) ?_
          rw [Subtype.heq_iff_coe_eq]
          · ext i; simp
          · intro x; simp [hb'0] }
    rw [Fintype.sum_equiv E _ (fun tup =>
        M_mat b0.toFin4 tup.1.1.toFin4 *
        ∏ t : Fin k, M_mat (tup.2.1 t.castSucc).toFin4 (tup.2.1 t.succ).toFin4) (fun ⟨b, hb0, hg⟩ => by
      dsimp [E]
      rw [Fin.prod_univ_succ]
      simp [hb0])]
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum, ih]
    have hs : (∑ b1 : { b1 : D4 // b0 ≠ b1 }, M_mat b0.toFin4 b1.1.toFin4 * 10 ^ k) =
        (∑ b1 : Fin 4, M_mat b0.toFin4 b1) * 10 ^ k := by
      have h4 : (∑ b1 : Fin 4, M_mat b0.toFin4 b1) * 10 ^ k =
          ∑ d : D4, M_mat b0.toFin4 d.toFin4 * 10 ^ k := by
        rw [Finset.sum_mul]
        exact (Fintype.sum_equiv d4EquivFin4 (fun d : D4 => M_mat b0.toFin4 d.toFin4 * 10 ^ k)
          (fun b1 : Fin 4 => M_mat b0.toFin4 b1 * 10 ^ k) (fun _ => rfl)).symm
      have hs2 := Fintype.sum_subtype_add_sum_subtype (p := fun b1 : D4 => b0 ≠ b1)
        (f := fun b1 : D4 => M_mat b0.toFin4 b1.toFin4 * 10 ^ k)
      have hz : (∑ b1 : { b1 : D4 // ¬b0 ≠ b1 }, M_mat b0.toFin4 b1.1.toFin4 * 10 ^ k) = 0 := by
        refine Finset.sum_eq_zero fun ⟨b1, hb1⟩ _ => ?_
        have he : b0 = b1 := not_not.mp hb1
        subst he; simp [M_mat]
      rw [hz, add_zero] at hs2
      rw [h4, hs2]
    rw [hs, M_row_sum, pow_succ']


-- ============================================================
-- Step 2: R = 6, C ≥ 14 Exact Card Formula via Phase Bijection
-- ============================================================

lemma ups6_sub4 (k a b c d e f : D4) :
    ups6 (k.sub4 a).toNat (k.sub4 b).toNat (k.sub4 c).toNat
         (k.sub4 d).toNat (k.sub4 e).toNat (k.sub4 f).toNat =
    ups6 a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat := by
  have hconv : ∀ x : D4, (k.sub4 x).toNat = (x.toFin4 + (-k.toFin4)).val := fun x => by
    rw [D4_toNat_eq_toFin4, D4.sub4_toFin4, sub_eq_add_neg]
  simp only [hconv, D4_toNat_eq_toFin4]
  exact ups6_shiftK_fin (-k.toFin4) a.toFin4 b.toFin4 c.toFin4 d.toFin4 e.toFin4 f.toFin4

lemma okPair6_sub4 (k : D4) (a b : Fin 6 → D4) :
    okPair6 (fun i => k.sub4 (a i)) (fun i => k.sub4 (b i)) = okPair6 a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [okPair6_iff, ups6_sub4]

lemma okTriple6_sub4 (k : D4) (a b c : Fin 6 → D4) :
    okTriple6 (fun i => k.sub4 (a i)) (fun i => k.sub4 (b i)) (fun i => k.sub4 (c i)) =
    okTriple6 a b c := by
  apply Bool.eq_iff_iff.mpr
  simp only [okTriple6_iff, ups6_sub4]

lemma adStepCond_sub4 (adMode j : ℕ) (k : D4) (b c : Fin 6 → D4) :
    adStepCond adMode j (fun i => k.sub4 (b i)) (fun i => k.sub4 (c i)) ↔
    adStepCond adMode j b c := by
  unfold adStepCond
  simp only [D4.sub4_inj]

def dpAD_of : ℕ → Trie4 ℕ
  | 4 => dpAD_4
  | 5 => dpAD_5
  | _ => dpAD_6

lemma dpAD_of_depth (j : ℕ) (hj1 : 4 ≤ j) (hj2 : j ≤ 6) : DepthOk 12 (dpAD_of j) := by
  rcases (by omega : j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl
  · exact dpAD_4_card_eq.1
  · exact dpAD_5_card_eq.1
  · exact dpAD_6_card_eq.1

open Classical in
lemma dpAD_of_card_eq (j : ℕ) (hj1 : 4 ≤ j) (hj2 : j ≤ 6) (a b : Fin 6 → D4) :
    getPath (pairList6 a b) (dpAD_of j) =
      Fintype.card { g : Fin (j + 1) → Fin 6 → D4 //
        GoodCols6 1 j g ∧ g ⟨j - 1, by omega⟩ = a ∧ g ⟨j, by omega⟩ = b } := by
  rcases (by omega : j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl
  · exact dpAD_4_card_eq.2 a b
  · exact dpAD_5_card_eq.2 a b
  · exact dpAD_6_card_eq.2 a b

open Classical in
lemma card_leftPiece (j : ℕ) (hj1 : 4 ≤ j) (hj2 : j ≤ 6) (b0 b1 : D4) :
    Fintype.card (Σ (k0 : D4), { g : Fin (j + 1) → Fin 6 → D4 //
      GoodCols6 1 j g ∧ g ⟨j, by omega⟩ = constCol (k0.sub4 b0) (k0.sub4 b1) }) =
    LTot (dpAD_of j) b0 b1 := by
  rw [Fintype.card_sigma]
  dsimp only [LTot, LCount]
  refine Finset.sum_congr rfl fun k0 _ => ?_
  let f : { g : Fin (j + 1) → Fin 6 → D4 //
      GoodCols6 1 j g ∧ g ⟨j, by omega⟩ = constCol (k0.sub4 b0) (k0.sub4 b1) } → (Fin 6 → D4) :=
    fun g => g.1 ⟨j - 1, by omega⟩
  have hfib := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [← hfib, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dpAD_of_card_eq j hj1 hj2 a (constCol (k0.sub4 b0) (k0.sub4 b1))]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨⟨g, hg1, hg2⟩, ha⟩ => ⟨g, hg1, ha, hg2⟩
      invFun := fun ⟨g, hg1, ha, hg2⟩ => ⟨⟨g, hg1, hg2⟩, ha⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

open Classical in
lemma sum_subtype_eq_ite {α : Type*} [Fintype α] (q : α → Prop) (f : α → ℕ) :
    (∑ x : { x : α // q x }, f x.1) = ∑ x : α, if q x then f x else 0 := by
  have h := Fintype.sum_subtype_add_sum_subtype q (fun x => if q x then f x else 0)
  have h1 : (∑ x : { x : α // q x }, if q x.1 then f x.1 else 0) =
      ∑ x : { x : α // q x }, f x.1 :=
    Finset.sum_congr rfl fun x _ => if_pos x.2
  have h2 : (∑ x : { x : α // ¬q x }, if q x.1 then f x.1 else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => if_neg x.2
  rw [h1, h2, add_zero] at h
  exact h

open Classical in
lemma sum_pack_eq (m : ℕ) (hm : 1 ≤ m) (tL tR : Trie4 ℕ)
    (htL : DepthOk 12 tL) (htR : DepthOk 12 tR) :
    (∑ b : { b : Fin (m + 2) → D4 // GoodAlt (m + 2) b },
      LTot tL (b.1 0) (b.1 1) *
      (∏ t : Fin m, top_k (b.1 ⟨t.val, by omega⟩).toFin4 (b.1 ⟨t.val + 1, by omega⟩).toFin4 *
                    bot_k (b.1 ⟨t.val + 1, by omega⟩).toFin4 (b.1 ⟨t.val + 2, by omega⟩).toFin4) *
      LTot tR (b.1 ⟨m + 1, by omega⟩) (b.1 ⟨m, by omega⟩)) =
    4 * sumLeftEnd tL * sumLeftEnd tR * 10 ^ (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  let Mid := { b' : Fin (n + 1) → D4 // GoodAlt (n + 1) b' }
  let P (x : Mid × D4 × D4) : Prop := x.2.1 ≠ x.1.1 0 ∧ x.1.1 ⟨n, by omega⟩ ≠ x.2.2
  let E : { b : Fin (n + 1 + 2) → D4 // GoodAlt (n + 1 + 2) b } ≃ { x : Mid × D4 × D4 // P x } :=
    { toFun := fun ⟨b, hg⟩ =>
        ⟨(⟨fun u => b ⟨u.val + 1, by omega⟩, fun j hj => hg (j + 1) (by omega)⟩,
          b 0, b ⟨n + 2, by omega⟩),
         ⟨(hg 0 (by omega)), hg (n + 1) (by omega)⟩⟩
      invFun := fun ⟨⟨bm, b0, bend⟩, hb0, hbend⟩ =>
        ⟨fun i => if h0 : i.val = 0 then b0
                  else if htop : i.val = n + 2 then bend
                  else bm.1 ⟨i.val - 1, by omega⟩,
         fun j hj => by
           dsimp only
           by_cases hj0 : j = 0
           · subst hj0
             rw [dif_pos rfl, dif_neg (by decide : ¬(1 = 0)), dif_neg (by omega : ¬(1 = n + 2))]
             exact hb0
           · by_cases hjtop : j = n + 1
             · subst hjtop
               rw [dif_neg (by omega : ¬(n + 1 = 0)), dif_neg (by omega : ¬(n + 1 = n + 2)),
                   dif_neg (by omega : ¬(n + 2 = 0)), dif_pos (by omega : n + 1 + 1 = n + 2)]
               have hidx : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext (by simp)
               rw [hidx]; exact hbend
             · rw [dif_neg hj0, dif_neg (by omega : ¬(j = n + 2)),
                   dif_neg (by omega : ¬(j + 1 = 0)), dif_neg (by omega : ¬(j + 1 = n + 2))]
               have hidx : (⟨j + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨(j - 1) + 1, by omega⟩ :=
                 Fin.ext (by simp; omega)
               rw [hidx]; exact bm.2 (j - 1) (by omega)⟩
      left_inv := fun ⟨b, hg⟩ => by
        apply Subtype.ext; ext i; dsimp only
        by_cases h0 : i.val = 0
        · rw [dif_pos h0]; exact congrArg b (Fin.ext h0.symm)
        · by_cases htop : i.val = n + 2
          · rw [dif_neg h0, dif_pos htop]; exact congrArg b (Fin.ext htop.symm)
          · rw [dif_neg h0, dif_neg htop]; exact congrArg b (Fin.ext (by simp; omega))
      right_inv := fun ⟨⟨⟨bm, hbm⟩, b0, bend⟩, hb0, hbend⟩ => by
        apply Subtype.ext
        refine Prod.ext (Subtype.ext (funext fun u => ?_)) (Prod.ext ?_ ?_)
        · dsimp only
          rw [dif_neg (by omega : ¬(u.val + 1 = 0)), dif_neg (by omega : ¬(u.val + 1 = n + 2))]
          exact congrArg bm (Fin.ext (by simp))
        · dsimp only; simp
        · dsimp only; simp }
  let g (x : Mid × D4 × D4) : ℕ :=
    (LTot tL x.2.1 (x.1.1 0) * top_k x.2.1.toFin4 (x.1.1 0).toFin4) *
    (∏ u : Fin n, M_mat (x.1.1 u.castSucc).toFin4 (x.1.1 u.succ).toFin4) *
    (bot_k (x.1.1 ⟨n, by omega⟩).toFin4 x.2.2.toFin4 * LTot tR x.2.2 (x.1.1 ⟨n, by omega⟩))
  have hterm : ∀ b : { b : Fin (n + 1 + 2) → D4 // GoodAlt (n + 1 + 2) b },
      LTot tL (b.1 0) (b.1 1) *
        (∏ t : Fin (n + 1), top_k (b.1 ⟨t.val, by omega⟩).toFin4 (b.1 ⟨t.val + 1, by omega⟩).toFin4 *
                            bot_k (b.1 ⟨t.val + 1, by omega⟩).toFin4 (b.1 ⟨t.val + 2, by omega⟩).toFin4) *
        LTot tR (b.1 ⟨n + 1 + 1, by omega⟩) (b.1 ⟨n + 1, by omega⟩) =
      g (E b).1 := by
    intro ⟨b, hg⟩
    have hp1 : (∏ t : Fin (n + 1),
        top_k (b ⟨t.val, by omega⟩).toFin4 (b ⟨t.val + 1, by omega⟩).toFin4 *
        bot_k (b ⟨t.val + 1, by omega⟩).toFin4 (b ⟨t.val + 2, by omega⟩).toFin4) =
      (∏ t : Fin (n + 1), top_k (b ⟨t.val, by omega⟩).toFin4 (b ⟨t.val + 1, by omega⟩).toFin4) *
      (∏ t : Fin (n + 1), bot_k (b ⟨t.val + 1, by omega⟩).toFin4 (b ⟨t.val + 2, by omega⟩).toFin4) :=
      Finset.prod_mul_distrib
    have hptop : (∏ t : Fin (n + 1), top_k (b ⟨t.val, by omega⟩).toFin4 (b ⟨t.val + 1, by omega⟩).toFin4) =
        top_k (b 0).toFin4 (b 1).toFin4 *
        ∏ u : Fin n, top_k (b ⟨u.val + 1, by omega⟩).toFin4 (b ⟨u.val + 2, by omega⟩).toFin4 := by
      rw [Fin.prod_univ_succ]; rfl
    have hpbot : (∏ t : Fin (n + 1), bot_k (b ⟨t.val + 1, by omega⟩).toFin4 (b ⟨t.val + 2, by omega⟩).toFin4) =
        (∏ u : Fin n, bot_k (b ⟨u.val + 1, by omega⟩).toFin4 (b ⟨u.val + 2, by omega⟩).toFin4) *
        bot_k (b ⟨n + 1, by omega⟩).toFin4 (b ⟨n + 2, by omega⟩).toFin4 := by
      rw [Fin.prod_univ_castSucc]; rfl
    have hM : (∏ u : Fin n, top_k (b ⟨u.val + 1, by omega⟩).toFin4 (b ⟨u.val + 2, by omega⟩).toFin4) *
        (∏ u : Fin n, bot_k (b ⟨u.val + 1, by omega⟩).toFin4 (b ⟨u.val + 2, by omega⟩).toFin4) =
        ∏ u : Fin n, M_mat (b ⟨u.val + 1, by omega⟩).toFin4 (b ⟨u.val + 2, by omega⟩).toFin4 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      have hne : (b ⟨u.val + 1, by omega⟩).toFin4 ≠ (b ⟨u.val + 2, by omega⟩).toFin4 := fun h =>
        hg (u.val + 1) (by omega) (d4EquivFin4.injective h)
      simp [M_mat, hne]
    rw [hp1, hptop, hpbot]
    dsimp [g, E]
    have hprod_eq : (∏ u : Fin n, M_mat (b ⟨u.val + 1, by omega⟩).toFin4 (b ⟨u.val + 2, by omega⟩).toFin4) =
        (∏ u : Fin n, M_mat (b ⟨u.castSucc.val + 1, by omega⟩).toFin4 (b ⟨u.succ.val + 1, by omega⟩).toFin4) := rfl
    calc LTot tL (b 0) (b 1) *
          (top_k (b 0).toFin4 (b 1).toFin4 *
            (∏ u : Fin n, top_k (b ⟨u.val + 1, by omega⟩).toFin4 (b ⟨u.val + 2, by omega⟩).toFin4) *
            ((∏ u : Fin n, bot_k (b ⟨u.val + 1, by omega⟩).toFin4 (b ⟨u.val + 2, by omega⟩).toFin4) *
              bot_k (b ⟨n + 1, by omega⟩).toFin4 (b ⟨n + 2, by omega⟩).toFin4)) *
          LTot tR (b ⟨n + 2, by omega⟩) (b ⟨n + 1, by omega⟩)
        = (LTot tL (b 0) (b 1) * top_k (b 0).toFin4 (b 1).toFin4) *
          ((∏ u : Fin n, top_k (b ⟨u.val + 1, by omega⟩).toFin4 (b ⟨u.val + 2, by omega⟩).toFin4) *
           (∏ u : Fin n, bot_k (b ⟨u.val + 1, by omega⟩).toFin4 (b ⟨u.val + 2, by omega⟩).toFin4)) *
          (bot_k (b ⟨n + 1, by omega⟩).toFin4 (b ⟨n + 2, by omega⟩).toFin4 *
            LTot tR (b ⟨n + 2, by omega⟩) (b ⟨n + 1, by omega⟩)) := by ring
      _ = _ := by rw [hM, hprod_eq]
  rw [Fintype.sum_equiv E _ (fun x => g x.1) hterm]
  have hsub := Fintype.sum_subtype_add_sum_subtype P (fun x => if P x then g x else 0)
  have hsub1 : (∑ x : { x : Mid × D4 × D4 // P x }, if P x.1 then g x.1 else 0) =
      ∑ x : { x : Mid × D4 × D4 // P x }, g x.1 :=
    Finset.sum_congr rfl fun x _ => if_pos x.2
  have hsub2 : (∑ x : { x : Mid × D4 × D4 // ¬P x }, if P x.1 then g x.1 else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => if_neg x.2
  rw [hsub1, hsub2, add_zero] at hsub
  rw [hsub]
  rw [Fintype.sum_prod_type]
  have hbm_sum : ∀ bm : Mid,
      (∑ p : D4 × D4, if P (bm, p) then g (bm, p) else 0) =
      sumLeftEnd tL * sumLeftEnd tR *
        (∏ u : Fin n, M_mat (bm.1 u.castSucc).toFin4 (bm.1 u.succ).toFin4) := by
    intro bm
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ b0 bend : D4,
        (if P (bm, b0, bend) then g (bm, b0, bend) else 0) =
        (if b0 ≠ bm.1 0 then LTot tL b0 (bm.1 0) * top_k b0.toFin4 (bm.1 0).toFin4 else 0) *
        (∏ u : Fin n, M_mat (bm.1 u.castSucc).toFin4 (bm.1 u.succ).toFin4) *
        (if bm.1 ⟨n, by omega⟩ ≠ bend then
          bot_k (bm.1 ⟨n, by omega⟩).toFin4 bend.toFin4 * LTot tR bend (bm.1 ⟨n, by omega⟩) else 0) := by
      intro b0 bend
      by_cases h1 : b0 ≠ bm.1 0 <;> by_cases h2 : bm.1 ⟨n, by omega⟩ ≠ bend <;>
        simp [P, g, h1, h2]
    simp_rw [hsplit]
    have hR : (∑ bend : D4, if bm.1 ⟨n, by omega⟩ ≠ bend then
        bot_k (bm.1 ⟨n, by omega⟩).toFin4 bend.toFin4 * LTot tR bend (bm.1 ⟨n, by omega⟩) else 0) =
        sumLeftEnd tR := LTot_mul_bot_eq tR htR (bm.1 ⟨n, by omega⟩)
    have hL : (∑ b0 : D4, if b0 ≠ bm.1 0 then
        LTot tL b0 (bm.1 0) * top_k b0.toFin4 (bm.1 0).toFin4 else 0) = sumLeftEnd tL :=
      LTot_mul_top_eq tL htL (bm.1 0)
    have hinner : ∀ b0 : D4,
        (∑ bend : D4,
          (if b0 ≠ bm.1 0 then LTot tL b0 (bm.1 0) * top_k b0.toFin4 (bm.1 0).toFin4 else 0) *
          (∏ u : Fin n, M_mat (bm.1 u.castSucc).toFin4 (bm.1 u.succ).toFin4) *
          (if bm.1 ⟨n, by omega⟩ ≠ bend then
            bot_k (bm.1 ⟨n, by omega⟩).toFin4 bend.toFin4 * LTot tR bend (bm.1 ⟨n, by omega⟩) else 0)) =
        (if b0 ≠ bm.1 0 then LTot tL b0 (bm.1 0) * top_k b0.toFin4 (bm.1 0).toFin4 else 0) *
        (∏ u : Fin n, M_mat (bm.1 u.castSucc).toFin4 (bm.1 u.succ).toFin4) * sumLeftEnd tR := fun b0 => by
      rw [← Finset.mul_sum, hR]
    simp_rw [hinner, ← Finset.sum_mul, hL]
    ring
  simp_rw [hbm_sum, ← Finset.mul_sum]
  let Esplit : Mid ≃ Σ b1 : D4, { b' : Fin (n + 1) → D4 // b' 0 = b1 ∧ GoodAlt (n + 1) b' } :=
    { toFun := fun ⟨b', hg'⟩ => ⟨b' 0, ⟨b', rfl, hg'⟩⟩
      invFun := fun ⟨_, ⟨b', _, hg'⟩⟩ => ⟨b', hg'⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, rfl, _⟩⟩ => rfl }
  have hMtot : (∑ bm : Mid, ∏ u : Fin n, M_mat (bm.1 u.castSucc).toFin4 (bm.1 u.succ).toFin4) =
      4 * 10 ^ n := by
    rw [Fintype.sum_equiv Esplit _ (fun tup =>
      ∏ u : Fin n, M_mat (tup.2.1 u.castSucc).toFin4 (tup.2.1 u.succ).toFin4) (fun ⟨_, _⟩ => rfl)]
    rw [Fintype.sum_sigma]
    simp_rw [sum_M_chain_alt n]
    simp [show Fintype.card D4 = 4 by decide]
  rw [hMtot]
  ring

def jL6 (p : Fin 3) : ℕ := 4 + p.val
def jR6 (C : ℕ) (p : Fin 3) : ℕ := 4 + (C + 3 - p.val) % 3
def mSteps6 (C : ℕ) (p : Fin 3) : ℕ := (C - 1 - jR6 C p - jL6 p) / 3

lemma jL6_ge4 (p : Fin 3) : 4 ≤ jL6 p := by unfold jL6; omega
lemma jL6_le6 (p : Fin 3) : jL6 p ≤ 6 := by unfold jL6; omega
lemma jR6_ge4 (C : ℕ) (p : Fin 3) : 4 ≤ jR6 C p := by unfold jR6; omega
lemma jR6_le6 (C : ℕ) (p : Fin 3) : jR6 C p ≤ 6 := by unfold jR6; omega

lemma mSteps6_ge1 {C : ℕ} (hC : 14 ≤ C) (p : Fin 3) : 1 ≤ mSteps6 C p := by
  unfold mSteps6 jL6 jR6; omega

lemma mSteps6_eq {C : ℕ} (hC : 14 ≤ C) (p : Fin 3) :
    jL6 p + 3 * mSteps6 C p = C - 1 - jR6 C p := by
  unfold mSteps6 jL6 jR6; omega

lemma D4_toNat_inj {a b : D4} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all [D4.toNat]

lemma jL6_col_lt {C : ℕ} (hC : 14 ≤ C) (p : Fin 3) {t : ℕ} (ht : t ≤ mSteps6 C p) :
    jL6 p + 3 * t + 2 < C := by
  have := mSteps6_eq hC p; have := jR6_ge4 C p; omega

def bOfRect {C : ℕ} (hC : 14 ≤ C) (p : Fin 3) (v : Rect 6 C) : Fin (mSteps6 C p + 2) → D4 :=
  fun t =>
    if h : t.val ≤ mSteps6 C p then
      colsOfRect v ⟨jL6 p + 3 * t.val, by have := jL6_col_lt hC p h; omega⟩ 2
    else
      colsOfRect v ⟨jL6 p + 3 * mSteps6 C p, by have := jL6_col_lt hC p (le_refl _); omega⟩ 3

private lemma rect6_top_col_eq {C : ℕ} (v : Rect 6 C) {c0 c1 c2 c3 : ℕ}
    (hc01 : c0 + 1 = c1) (hc02 : c0 + 2 = c2) (hc11 : c1 + 1 = c2) (hc12 : c1 + 2 = c3)
    (hc21 : c2 + 1 = c3) (hc3_lt : c3 < C) (hv : GoodR 6 C v) (b0 b1 : D4) (hne01 : b0 ≠ b1)
    (h10 : colsOfRect v ⟨c0, by omega⟩ ⟨1, by omega⟩ = b0)
    (h20 : colsOfRect v ⟨c0, by omega⟩ ⟨2, by omega⟩ = b0)
    (h11 : colsOfRect v ⟨c1, by omega⟩ ⟨1, by omega⟩ = b0)
    (h21 : colsOfRect v ⟨c1, by omega⟩ ⟨2, by omega⟩ = b0)
    (h12 : colsOfRect v ⟨c2, by omega⟩ ⟨1, by omega⟩ = b0)
    (h22 : colsOfRect v ⟨c2, by omega⟩ ⟨2, by omega⟩ = b1)
    (h32 : colsOfRect v ⟨c2, by omega⟩ ⟨3, by omega⟩ = b1)
    (h23 : colsOfRect v ⟨c3, by omega⟩ ⟨2, by omega⟩ = b1)
    (h33 : colsOfRect v ⟨c3, by omega⟩ ⟨3, by omega⟩ = b1) :
    colsOfRect v ⟨c1, by omega⟩ ⟨0, by omega⟩ = b0 := by
  have h_entry : ∀ (i j : ℕ) (hi : i < 6) (hj : j < C),
      ent v i j = (v ⟨i, hi⟩ ⟨j, hj⟩).val := fun i j hi hj => ent_val v hi hj
  have h_col_fin : ∀ (i j : ℕ) (hi : i < 6) (hj : j < C) (d : D4),
      colsOfRect v ⟨j, hj⟩ ⟨i, hi⟩ = d → (v ⟨i, hi⟩ ⟨j, hj⟩).val = d.toFin4.val := by
    intro i j hi hj d hd
    have h' := congrArg D4.toFin4 hd
    simp only [colsOfRect, D4.toFin4_ofFin4] at h'
    exact congrArg Fin.val h'
  have hu1 := hv.ups23 (i := 0) (j := c0) (by omega) (by omega)
  have hu2 := hv.ups23 (i := 0) (j := c1) (by omega) (by omega)
  have hu3 := hv.ups32 (i := 0) (j := c0) (by omega) (by omega)
  have hu4 := hv.ups32 (i := 0) (j := c1) (by omega) (by omega)
  have hu5 := hv.ups32 (i := 0) (j := c2) (by omega) (by omega)
  have hu6 := hv.ups23 (i := 1) (j := c1) (by omega) (by omega)
  have hu7 := hv.ups32 (i := 1) (j := c2) (by omega) (by omega)
  rw [hc01, hc02] at hu1
  rw [hc01] at hu3
  rw [hc11, hc12] at hu2 hu6
  rw [hc11] at hu4
  rw [hc21] at hu5 hu7
  rw [h_entry 0 c0 (by omega) (by omega), h_entry 0 c1 (by omega) (by omega),
      h_entry 0 c2 (by omega) (by omega),
      h_entry 1 c2 (by omega) (by omega), h_col_fin 1 c2 (by omega) (by omega) _ h12,
      h_entry 1 c1 (by omega) (by omega), h_col_fin 1 c1 (by omega) (by omega) _ h11,
      h_entry 1 c0 (by omega) (by omega), h_col_fin 1 c0 (by omega) (by omega) _ h10] at hu1
  rw [h_entry 0 c1 (by omega) (by omega), h_entry 0 c2 (by omega) (by omega),
      h_entry 0 c3 (by omega) (by omega), h_entry 1 c3 (by omega) (by omega),
      h_entry 1 c2 (by omega) (by omega), h_col_fin 1 c2 (by omega) (by omega) _ h12,
      h_entry 1 c1 (by omega) (by omega), h_col_fin 1 c1 (by omega) (by omega) _ h11] at hu2
  rw [h_entry 0 c0 (by omega) (by omega), h_entry 0 c1 (by omega) (by omega),
      h_entry 1 c1 (by omega) (by omega), h_col_fin 1 c1 (by omega) (by omega) _ h11,
      h_entry 2 c1 (by omega) (by omega), h_col_fin 2 c1 (by omega) (by omega) _ h21,
      h_entry 2 c0 (by omega) (by omega), h_col_fin 2 c0 (by omega) (by omega) _ h20,
      h_entry 1 c0 (by omega) (by omega), h_col_fin 1 c0 (by omega) (by omega) _ h10] at hu3
  rw [h_entry 0 c1 (by omega) (by omega), h_entry 0 c2 (by omega) (by omega),
      h_entry 1 c2 (by omega) (by omega), h_col_fin 1 c2 (by omega) (by omega) _ h12,
      h_entry 2 c2 (by omega) (by omega), h_col_fin 2 c2 (by omega) (by omega) _ h22,
      h_entry 2 c1 (by omega) (by omega), h_col_fin 2 c1 (by omega) (by omega) _ h21,
      h_entry 1 c1 (by omega) (by omega), h_col_fin 1 c1 (by omega) (by omega) _ h11] at hu4
  rw [h_entry 0 c2 (by omega) (by omega), h_entry 0 c3 (by omega) (by omega),
      h_entry 1 c3 (by omega) (by omega),
      h_entry 2 c3 (by omega) (by omega), h_col_fin 2 c3 (by omega) (by omega) _ h23,
      h_entry 2 c2 (by omega) (by omega), h_col_fin 2 c2 (by omega) (by omega) _ h22,
      h_entry 1 c2 (by omega) (by omega), h_col_fin 1 c2 (by omega) (by omega) _ h12] at hu5
  rw [h_entry 1 c1 (by omega) (by omega), h_col_fin 1 c1 (by omega) (by omega) _ h11,
      h_entry 1 c2 (by omega) (by omega), h_col_fin 1 c2 (by omega) (by omega) _ h12,
      h_entry 1 c3 (by omega) (by omega),
      h_entry 2 c3 (by omega) (by omega), h_col_fin 2 c3 (by omega) (by omega) _ h23,
      h_entry 2 c2 (by omega) (by omega), h_col_fin 2 c2 (by omega) (by omega) _ h22,
      h_entry 2 c1 (by omega) (by omega), h_col_fin 2 c1 (by omega) (by omega) _ h21] at hu6
  rw [h_entry 1 c2 (by omega) (by omega), h_col_fin 1 c2 (by omega) (by omega) _ h12,
      h_entry 1 c3 (by omega) (by omega),
      h_entry 2 c3 (by omega) (by omega), h_col_fin 2 c3 (by omega) (by omega) _ h23,
      h_entry 3 c3 (by omega) (by omega), h_col_fin 3 c3 (by omega) (by omega) _ h33,
      h_entry 3 c2 (by omega) (by omega), h_col_fin 3 c2 (by omega) (by omega) _ h32,
      h_entry 2 c2 (by omega) (by omega), h_col_fin 2 c2 (by omega) (by omega) _ h22] at hu7
  have hne01' : b0.toFin4 ≠ b1.toFin4 := fun h => hne01 (d4EquivFin4.injective h)
  have ht0 := top_4col_kernel_gen b0.toFin4 b1.toFin4
    (v ⟨0, by omega⟩ ⟨c0, by omega⟩) (v ⟨0, by omega⟩ ⟨c1, by omega⟩)
    (v ⟨0, by omega⟩ ⟨c2, by omega⟩) (v ⟨0, by omega⟩ ⟨c3, by omega⟩)
    (v ⟨1, by omega⟩ ⟨c3, by omega⟩) hne01' hu1 hu2 hu3 hu4 hu5 hu6 hu7
  simp only [colsOfRect, ht0]; exact D4.ofFin4_toFin4 _

private lemma col_ent_eq {C : ℕ} (v : Rect 6 C) {i j : ℕ} (hi : i < 6) (hj : j < C) (d : D4)
    (hd : colsOfRect v ⟨j, hj⟩ ⟨i, hi⟩ = d) :
    ent v i j = d.toFin4.val := by
  rw [ent_val v hi hj]
  have h' := congrArg D4.toFin4 hd
  simp only [colsOfRect, D4.toFin4_ofFin4] at h'
  exact congrArg Fin.val h'

set_option maxHeartbeats 400000 in
private lemma rect6_bot_col_eq {C : ℕ} (v : Rect 6 C) {c0 c1 c2 c3 : ℕ}
    (hc01 : c0 + 1 = c1) (hc02 : c0 + 2 = c2) (hc11 : c1 + 1 = c2) (hc12 : c1 + 2 = c3)
    (hc21 : c2 + 1 = c3) (hc3_lt : c3 < C) (hv : GoodR 6 C v) (b0 b1 : D4) (hne01 : b0 ≠ b1)
    (h30 : colsOfRect v ⟨c0, by omega⟩ ⟨3, by omega⟩ = b0)
    (h40 : colsOfRect v ⟨c0, by omega⟩ ⟨4, by omega⟩ = b1)
    (h31 : colsOfRect v ⟨c1, by omega⟩ ⟨3, by omega⟩ = b1)
    (h41 : colsOfRect v ⟨c1, by omega⟩ ⟨4, by omega⟩ = b1)
    (h32 : colsOfRect v ⟨c2, by omega⟩ ⟨3, by omega⟩ = b1)
    (h42 : colsOfRect v ⟨c2, by omega⟩ ⟨4, by omega⟩ = b1)
    (h33 : colsOfRect v ⟨c3, by omega⟩ ⟨3, by omega⟩ = b1)
    (hb2_diff : v ⟨4, by decide⟩ ⟨c3, hc3_lt⟩ ≠ b1.toFin4) :
    colsOfRect v ⟨c1, by omega⟩ ⟨5, by omega⟩ = b1 := by
  have hc0 : c0 < C := by omega
  have hc1 : c1 < C := by omega
  have hc2 : c2 < C := by omega
  have hu1 := hv.ups23 (i := 4) (j := c0) (by decide) (by omega)
  have hu2 := hv.ups23 (i := 4) (j := c1) (by decide) (by omega)
  have hu3 := hv.ups32 (i := 3) (j := c0) (by decide) (by omega)
  have hu4 := hv.ups32 (i := 3) (j := c1) (by decide) (by omega)
  have hu5 := hv.ups32 (i := 3) (j := c2) (by decide) (by omega)
  rw [hc01, hc02] at hu1
  rw [hc01] at hu3
  rw [hc11, hc12] at hu2
  rw [hc11] at hu4
  rw [hc21] at hu5
  simp only [show (4 : ℕ) + 1 = 5 from rfl, show (3 : ℕ) + 1 = 4 from rfl] at hu1 hu2 hu3 hu4 hu5
  rw [col_ent_eq v (by decide) hc0 _ h40, col_ent_eq v (by decide) hc1 _ h41,
      col_ent_eq v (by decide) hc2 _ h42,
      ent_val v (by decide) hc2, ent_val v (by decide) hc1, ent_val v (by decide) hc0] at hu1
  rw [col_ent_eq v (by decide) hc1 _ h41, col_ent_eq v (by decide) hc2 _ h42,
      ent_val v (by decide) hc3_lt,
      ent_val v (by decide) hc3_lt, ent_val v (by decide) hc2, ent_val v (by decide) hc1] at hu2
  rw [col_ent_eq v (by decide) hc0 _ h30, col_ent_eq v (by decide) hc1 _ h31,
      col_ent_eq v (by decide) hc1 _ h41,
      ent_val v (by decide) hc1, ent_val v (by decide) hc0,
      col_ent_eq v (by decide) hc0 _ h40] at hu3
  rw [col_ent_eq v (by decide) hc1 _ h31, col_ent_eq v (by decide) hc2 _ h32,
      col_ent_eq v (by decide) hc2 _ h42,
      ent_val v (by decide) hc2, ent_val v (by decide) hc1,
      col_ent_eq v (by decide) hc1 _ h41] at hu4
  rw [col_ent_eq v (by decide) hc2 _ h32, col_ent_eq v (by decide) hc3_lt _ h33,
      ent_val v (by decide) hc3_lt,
      ent_val v (by decide) hc3_lt, ent_val v (by decide) hc2,
      col_ent_eq v (by decide) hc2 _ h42] at hu5
  have hne01' : b0.toFin4 ≠ b1.toFin4 := fun h => hne01 (d4EquivFin4.injective h)
  have hb5 := bot_4col_kernel b0.toFin4 b1.toFin4
    (v ⟨4, by decide⟩ ⟨c3, hc3_lt⟩)
    (v ⟨5, by decide⟩ ⟨c0, hc0⟩) (v ⟨5, by decide⟩ ⟨c1, hc1⟩)
    (v ⟨5, by decide⟩ ⟨c2, hc2⟩) (v ⟨5, by decide⟩ ⟨c3, hc3_lt⟩)
    hne01' hb2_diff.symm hu1 hu2 hu3 hu4 hu5
  simp only [colsOfRect, hb5]; exact D4.ofFin4_toFin4 _

lemma rect6_phase_cols {C : ℕ} (hC : 14 ≤ C) (p : Fin 3) (v : Rect 6 C)
    (hv : Good_AD 6 C v) (hp : HasPhase v p)
    (hdiam : ∀ {i j : ℕ}, InDm 6 C i j → ent v i j = fDiag v (i + j)) :
    GoodAlt (mSteps6 C p + 2) (bOfRect hC p v) ∧
    (∀ (t : ℕ) (ht : t ≤ mSteps6 C p),
      colsOfRect v ⟨jL6 p + 3 * t, by have := jL6_col_lt hC p ht; omega⟩ =
        constCol (bOfRect hC p v ⟨t, by omega⟩) (bOfRect hC p v ⟨t + 1, by omega⟩)) ∧
    (∀ (t : ℕ) (ht : t < mSteps6 C p),
      colsOfRect v ⟨jL6 p + 3 * t + 1, by have := jL6_col_lt hC p (Nat.le_of_lt ht); omega⟩ =
        midCol1 (bOfRect hC p v ⟨t, by omega⟩) (bOfRect hC p v ⟨t + 1, by omega⟩)
          (bOfRect hC p v ⟨t, by omega⟩)
          (colsOfRect v ⟨jL6 p + 3 * t + 1, by have := jL6_col_lt hC p (Nat.le_of_lt ht); omega⟩ 5)) ∧
    (∀ (t : ℕ) (ht : t < mSteps6 C p),
      colsOfRect v ⟨jL6 p + 3 * t + 2, by have := jL6_col_lt hC p (Nat.le_of_lt ht); omega⟩ =
        midCol2 (bOfRect hC p v ⟨t + 1, by omega⟩) (bOfRect hC p v ⟨t + 2, by omega⟩)
          (colsOfRect v ⟨jL6 p + 3 * t + 2, by have := jL6_col_lt hC p (Nat.le_of_lt ht); omega⟩ 0)
          (bOfRect hC p v ⟨t + 2, by omega⟩)) ∧
    (∀ (t : ℕ) (ht : t < mSteps6 C p),
      inArc (colsOfRect v ⟨jL6 p + 3 * t + 2, by have := jL6_col_lt hC p (Nat.le_of_lt ht); omega⟩ 0).toFin4.val
            (bOfRect hC p v ⟨t + 1, by omega⟩).toFin4.val (bOfRect hC p v ⟨t, by omega⟩).toFin4.val = true ∧
      inArc (colsOfRect v ⟨jL6 p + 3 * t + 1, by have := jL6_col_lt hC p (Nat.le_of_lt ht); omega⟩ 5).toFin4.val
            (bOfRect hC p v ⟨t + 1, by omega⟩).toFin4.val (bOfRect hC p v ⟨t + 2, by omega⟩).toFin4.val = true) := by
  let b := bOfRect hC p v
  let jL := jL6 p
  let jR := jR6 C p
  let m := mSteps6 C p
  have hm1 : 1 ≤ m := mSteps6_ge1 hC p
  have hmeq : jL + 3 * m = C - 1 - jR := mSteps6_eq hC p
  have hjL4 : 4 ≤ jL := jL6_ge4 p
  have hjL6 : jL ≤ 6 := jL6_le6 p
  have hjR4 : 4 ≤ jR := jR6_ge4 C p
  have hjR6 : jR ≤ 6 := jR6_le6 C p
  have hjL_mod : (jL + 2) % 3 = p.val := by dsimp only [jL, jL6]; omega
  -- Helper: ent v i j = D4.toNat (colsOfRect v ⟨j, _⟩ ⟨i, _⟩)
  have hcol_nat : ∀ (i j : ℕ) (hi : i < 6) (hj : j < C),
      (colsOfRect v ⟨j, hj⟩ ⟨i, hi⟩).toNat = ent v i j := fun i j hi hj => by
    rw [ent_val v hi hj]; simp [colsOfRect, col_to_D4_toNat]
  -- Helper: diamond entries equal fDiag
  have hdm_val : ∀ (i : Fin 6) (j : ℕ) (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ 4) (hj1 : 1 ≤ j) (hj2 : j + 2 ≤ C)
      (hlo : i.val ≤ j + 1) (hhi : j ≤ i.val + (C - 5)),
      (colsOfRect v ⟨j, by omega⟩ i).toNat = fDiag v (i.val + j) := fun i j hi1 hi2 hj1 hj2 hlo hhi => by
    rw [show i = ⟨i.val, i.isLt⟩ from Fin.ext rfl, hcol_nat i.val j i.isLt (by omega)]
    exact hdiam ⟨hi1, by omega, hj1, hj2, by omega, hhi⟩
  -- Helper: fDiag value at b t
  have hb_fdiag : ∀ (t : ℕ) (ht : t ≤ m + 1),
      (b ⟨t, by omega⟩).toNat = fDiag v (jL + 2 + 3 * t) := by
    intro t ht
    by_cases htm : t ≤ m
    · dsimp only [b, bOfRect]; rw [dif_pos htm]
      rw [hdm_val 2 (jL + 3 * t) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)]
      congr 1; simp; omega
    · have hteq : t = m + 1 := by omega
      subst hteq
      dsimp only [b, bOfRect]; rw [dif_neg (by omega)]
      rw [hdm_val 3 (jL + 3 * m) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)]
      have hcb := fDiag_const_band hp (a := jL + 3 + 3 * m) (b := jL + 2 + 3 * (m + 1))
        (by dsimp [jL]; omega) (by omega) (by dsimp [jL, m] at *; omega) (fun r hr1 hr2 => by
          have : r % 3 ≠ (jL + 2) % 3 := by omega
          rwa [← hjL_mod])
      rw [show (3 : Fin 6).val + (jL + 3 * m) = jL + 3 + 3 * m by change 3 + _ = _; ring, hcb]
  -- Helper: constant bands on (k_t - 2 .. k_t) and (k_t + 1 .. k_t + 3)
  have hband_lo : ∀ (t : ℕ) (ht : t ≤ m) (k : ℕ) (hk1 : jL + 3 * t ≤ k) (hk2 : k ≤ jL + 2 + 3 * t),
      fDiag v k = (b ⟨t, by omega⟩).toNat := by
    intro t ht k hk1 hk2
    rw [hb_fdiag t (by omega)]
    have h1 := fDiag_const_band hp (a := jL + 3 * t) (b := k) (by omega) hk1 (by omega) (fun r hr1 hr2 => by
      have : r % 3 ≠ (jL + 2) % 3 := by omega
      rwa [← hjL_mod])
    have h2 := fDiag_const_band hp (a := jL + 3 * t) (b := jL + 2 + 3 * t) (by omega) (by omega) (by omega) (fun r hr1 hr2 => by
      have : r % 3 ≠ (jL + 2) % 3 := by omega
      rwa [← hjL_mod])
    rw [h1, h2]
  have hband_hi : ∀ (t : ℕ) (ht : t ≤ m) (k : ℕ) (hk1 : jL + 3 + 3 * t ≤ k) (hk2 : k ≤ jL + 5 + 3 * t),
      fDiag v k = (b ⟨t + 1, by omega⟩).toNat := by
    intro t ht k hk1 hk2
    rw [hb_fdiag (t + 1) (by omega)]
    have h1 := fDiag_const_band hp (a := jL + 3 + 3 * t) (b := k) (by omega) hk1 (by omega) (fun r hr1 hr2 => by
      have : r % 3 ≠ (jL + 2) % 3 := by omega
      rwa [← hjL_mod])
    have h2 := fDiag_const_band hp (a := jL + 3 + 3 * t) (b := jL + 2 + 3 * (t + 1)) (by omega) (by omega) (by omega) (fun r hr1 hr2 => by
      have : r % 3 ≠ (jL + 2) % 3 := by omega
      rwa [← hjL_mod])
    rw [h1, h2]
  have hgoodAlt : GoodAlt (m + 2) b := by
    intro t ht
    have hmod_step : (jL + 2 + 3 * t) % 3 = p.val := by rw [← hjL_mod]; omega
    have hne : fDiag v (jL + 2 + 3 * t) ≠ fDiag v (jL + 3 + 3 * t) := by
      rw [show jL + 3 + 3 * t = jL + 2 + 3 * t + 1 by omega]
      exact fDiag_jump hp (k := jL + 2 + 3 * t) (by dsimp [jL]; omega) (by dsimp [jL, m] at *; omega) hmod_step
    intro heq
    apply hne
    rw [hband_lo t (by omega) (jL + 2 + 3 * t) (by omega) (by omega),
        hband_hi t (by omega) (jL + 3 + 3 * t) (by omega) (by omega), heq]
  have hd_eq : ∀ (i : Fin 6) (j : ℕ) (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ 4) (hj1 : 1 ≤ j) (hj2 : j + 2 ≤ C)
      (hlo : i.val ≤ j + 1) (hhi : j ≤ i.val + (C - 5)) (d : D4)
      (hfd : fDiag v (i.val + j) = d.toNat),
      colsOfRect v ⟨j, by omega⟩ i = d := by
    intro i j hi1 hi2 hj1 hj2 hlo hhi d hfd
    exact D4_toNat_inj (by rw [hdm_val i j hi1 hi2 hj1 hj2 hlo hhi, hfd])
  -- Now prove constCol at every jL + 3 * t
  have hconst : ∀ (t : ℕ) (ht : t ≤ m),
      colsOfRect v ⟨jL + 3 * t, by omega⟩ = constCol (b ⟨t, by omega⟩) (b ⟨t + 1, by omega⟩) := by
    intro t ht
    let c0 := jL + 3 * t - 1
    let c1 := jL + 3 * t
    let c2 := jL + 3 * t + 1
    let c3 := jL + 3 * t + 2
    have hc01 : c0 + 1 = c1 := by dsimp [c0, c1]; omega
    have hc02 : c0 + 2 = c2 := by dsimp [c0, c2]; omega
    have hc11 : c1 + 1 = c2 := rfl
    have hc12 : c1 + 2 = c3 := rfl
    have hc21 : c2 + 1 = c3 := rfl
    have h10 : colsOfRect v ⟨c0, by dsimp [c0]; omega⟩ ⟨1, by omega⟩ = b ⟨t, by omega⟩ :=
      hd_eq 1 c0 (by decide) (by decide) (by dsimp [c0]; omega) (by dsimp [c0]; omega)
        (by dsimp [c0]; omega) (by dsimp [c0]; omega) _
        (hband_lo t ht (1 + c0) (by dsimp [c0]; omega) (by dsimp [c0]; omega))
    have h20 : colsOfRect v ⟨c0, by dsimp [c0]; omega⟩ ⟨2, by omega⟩ = b ⟨t, by omega⟩ :=
      hd_eq 2 c0 (by decide) (by decide) (by dsimp [c0]; omega) (by dsimp [c0]; omega)
        (by dsimp [c0]; omega) (by dsimp [c0]; omega) _
        (hband_lo t ht (2 + c0) (by dsimp [c0]; omega) (by dsimp [c0]; omega))
    have h30 : colsOfRect v ⟨c0, by dsimp [c0]; omega⟩ ⟨3, by omega⟩ = b ⟨t, by omega⟩ :=
      hd_eq 3 c0 (by decide) (by decide) (by dsimp [c0]; omega) (by dsimp [c0]; omega)
        (by dsimp [c0]; omega) (by dsimp [c0]; omega) _
        (hband_lo t ht (3 + c0) (by dsimp [c0]; omega) (by dsimp [c0]; omega))
    have h40 : colsOfRect v ⟨c0, by dsimp [c0]; omega⟩ ⟨4, by omega⟩ = b ⟨t + 1, by omega⟩ :=
      hd_eq 4 c0 (by decide) (by decide) (by dsimp [c0]; omega) (by dsimp [c0]; omega)
        (by dsimp [c0]; omega) (by dsimp [c0]; omega) _
        (hband_hi t ht (4 + c0) (by dsimp [c0]; omega) (by dsimp [c0]; omega))
    have h11 : colsOfRect v ⟨c1, by dsimp [c1]; omega⟩ ⟨1, by omega⟩ = b ⟨t, by omega⟩ :=
      hd_eq 1 c1 (by decide) (by decide) (by dsimp [c1]; omega) (by dsimp [c1]; omega)
        (by dsimp [c1]; omega) (by dsimp [c1]; omega) _
        (hband_lo t ht (1 + c1) (by dsimp [c1]; omega) (by dsimp [c1]; omega))
    have h21 : colsOfRect v ⟨c1, by dsimp [c1]; omega⟩ ⟨2, by omega⟩ = b ⟨t, by omega⟩ :=
      hd_eq 2 c1 (by decide) (by decide) (by dsimp [c1]; omega) (by dsimp [c1]; omega)
        (by dsimp [c1]; omega) (by dsimp [c1]; omega) _
        (hband_lo t ht (2 + c1) (by dsimp [c1]; omega) (by dsimp [c1]; omega))
    have h31 : colsOfRect v ⟨c1, by dsimp [c1]; omega⟩ ⟨3, by omega⟩ = b ⟨t + 1, by omega⟩ :=
      hd_eq 3 c1 (by decide) (by decide) (by dsimp [c1]; omega) (by dsimp [c1]; omega)
        (by dsimp [c1]; omega) (by dsimp [c1]; omega) _
        (hband_hi t ht (3 + c1) (by dsimp [c1]; omega) (by dsimp [c1]; omega))
    have h41 : colsOfRect v ⟨c1, by dsimp [c1]; omega⟩ ⟨4, by omega⟩ = b ⟨t + 1, by omega⟩ :=
      hd_eq 4 c1 (by decide) (by decide) (by dsimp [c1]; omega) (by dsimp [c1]; omega)
        (by dsimp [c1]; omega) (by dsimp [c1]; omega) _
        (hband_hi t ht (4 + c1) (by dsimp [c1]; omega) (by dsimp [c1]; omega))
    have h12 : colsOfRect v ⟨c2, by dsimp [c2]; omega⟩ ⟨1, by omega⟩ = b ⟨t, by omega⟩ :=
      hd_eq 1 c2 (by decide) (by decide) (by dsimp [c2]; omega) (by dsimp [c2]; omega)
        (by dsimp [c2]; omega) (by dsimp [c2]; omega) _
        (hband_lo t ht (1 + c2) (by dsimp [c2]; omega) (by dsimp [c2]; omega))
    have h22 : colsOfRect v ⟨c2, by dsimp [c2]; omega⟩ ⟨2, by omega⟩ = b ⟨t + 1, by omega⟩ :=
      hd_eq 2 c2 (by decide) (by decide) (by dsimp [c2]; omega) (by dsimp [c2]; omega)
        (by dsimp [c2]; omega) (by dsimp [c2]; omega) _
        (hband_hi t ht (2 + c2) (by dsimp [c2]; omega) (by dsimp [c2]; omega))
    have h32 : colsOfRect v ⟨c2, by dsimp [c2]; omega⟩ ⟨3, by omega⟩ = b ⟨t + 1, by omega⟩ :=
      hd_eq 3 c2 (by decide) (by decide) (by dsimp [c2]; omega) (by dsimp [c2]; omega)
        (by dsimp [c2]; omega) (by dsimp [c2]; omega) _
        (hband_hi t ht (3 + c2) (by dsimp [c2]; omega) (by dsimp [c2]; omega))
    have h42 : colsOfRect v ⟨c2, by dsimp [c2]; omega⟩ ⟨4, by omega⟩ = b ⟨t + 1, by omega⟩ :=
      hd_eq 4 c2 (by decide) (by decide) (by dsimp [c2]; omega) (by dsimp [c2]; omega)
        (by dsimp [c2]; omega) (by dsimp [c2]; omega) _
        (hband_hi t ht (4 + c2) (by dsimp [c2]; omega) (by dsimp [c2]; omega))
    have h23 : colsOfRect v ⟨c3, by dsimp [c3]; omega⟩ ⟨2, by omega⟩ = b ⟨t + 1, by omega⟩ :=
      hd_eq 2 c3 (by decide) (by decide) (by dsimp [c3]; omega) (by dsimp [c3]; omega)
        (by dsimp [c3]; omega) (by dsimp [c3]; omega) _
        (hband_hi t ht (2 + c3) (by dsimp [c3]; omega) (by dsimp [c3]; omega))
    have h33 : colsOfRect v ⟨c3, by dsimp [c3]; omega⟩ ⟨3, by omega⟩ = b ⟨t + 1, by omega⟩ :=
      hd_eq 3 c3 (by decide) (by decide) (by dsimp [c3]; omega) (by dsimp [c3]; omega)
        (by dsimp [c3]; omega) (by dsimp [c3]; omega) _
        (hband_hi t ht (3 + c3) (by dsimp [c3]; omega) (by dsimp [c3]; omega))
    -- (4, c3) has diagonal jL + 3*t + 6, which differs from b (t + 1)
    have hb2_diff : v ⟨4, by decide⟩ ⟨c3, by dsimp [c3]; omega⟩ ≠ (b ⟨t + 1, by omega⟩).toFin4 := by
      have hdm43 : (colsOfRect v ⟨c3, by dsimp [c3]; omega⟩ ⟨4, by omega⟩).toNat = fDiag v (4 + c3) :=
        hdm_val 4 c3 (by decide) (by decide) (by dsimp [c3]; omega) (by dsimp [c3]; omega)
          (by dsimp [c3]; omega) (by dsimp [c3]; omega)
      have hmod5 : (jL + 5 + 3 * t) % 3 = p.val := by rw [← hjL_mod]; omega
      have hne : fDiag v (jL + 5 + 3 * t) ≠ fDiag v (jL + 6 + 3 * t) := by
        rw [show jL + 6 + 3 * t = jL + 5 + 3 * t + 1 by omega]
        exact fDiag_jump hp (k := jL + 5 + 3 * t) (by dsimp [jL]; omega) (by dsimp [jL, m] at *; omega) hmod5
      have h4c3 : jL + 6 + 3 * t = 4 + c3 := by dsimp [c3]; omega
      intro heq
      apply hne
      rw [hband_hi t ht (jL + 5 + 3 * t) (by omega) (by omega),
          h4c3, ← hdm43, hcol_nat 4 c3 (by omega) (by dsimp [c3]; omega),
          ent_val _ (by omega) (by dsimp [c3]; omega), heq, D4_toNat_eq_toFin4]
    have ht0 : colsOfRect v ⟨c1, by dsimp [c1]; omega⟩ ⟨0, by omega⟩ = b ⟨t, by omega⟩ :=
      rect6_top_col_eq v hc01 hc02 hc11 hc12 hc21 (by dsimp [c3]; omega) hv.1
        (b ⟨t, by omega⟩) (b ⟨t + 1, by omega⟩) (hgoodAlt t (by omega))
        h10 h20 h11 h21 h12 h22 h32 h23 h33
    have hb5 : colsOfRect v ⟨c1, by dsimp [c1]; omega⟩ ⟨5, by omega⟩ = b ⟨t + 1, by omega⟩ :=
      rect6_bot_col_eq v hc01 hc02 hc11 hc12 hc21 (by dsimp [c3]; omega) hv.1
        (b ⟨t, by omega⟩) (b ⟨t + 1, by omega⟩) (hgoodAlt t (by omega))
        h30 h40 h31 h41 h32 h42 h33 hb2_diff
    ext i
    fin_cases i
    · exact ht0
    · exact h11
    · exact h21
    · exact h31
    · exact h41
    · exact hb5
  -- Finally midCol1, midCol2, and inArc conditions
  have hmid1_raw : ∀ (t : ℕ) (ht : t < m),
      colsOfRect v ⟨jL + 3 * t + 1, by omega⟩ =
        midCol1 (b ⟨t, by omega⟩) (b ⟨t + 1, by omega⟩)
          (colsOfRect v ⟨jL + 3 * t + 1, by omega⟩ 0)
          (colsOfRect v ⟨jL + 3 * t + 1, by omega⟩ 5) := by
    intro t ht
    have h1 := hd_eq 1 (jL + 3 * t + 1) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) _
      (hband_lo t (by omega) (1 + (jL + 3 * t + 1)) (by omega) (by omega))
    have h2 := hd_eq 2 (jL + 3 * t + 1) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) _
      (hband_hi t (by omega) (2 + (jL + 3 * t + 1)) (by omega) (by omega))
    have h3 := hd_eq 3 (jL + 3 * t + 1) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) _
      (hband_hi t (by omega) (3 + (jL + 3 * t + 1)) (by omega) (by omega))
    have h4 := hd_eq 4 (jL + 3 * t + 1) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) _
      (hband_hi t (by omega) (4 + (jL + 3 * t + 1)) (by omega) (by omega))
    ext i
    fin_cases i
    · rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · rfl
  have hmid2_raw : ∀ (t : ℕ) (ht : t < m),
      colsOfRect v ⟨jL + 3 * t + 2, by omega⟩ =
        midCol2 (b ⟨t + 1, by omega⟩) (b ⟨t + 2, by omega⟩)
          (colsOfRect v ⟨jL + 3 * t + 2, by omega⟩ 0)
          (colsOfRect v ⟨jL + 3 * t + 2, by omega⟩ 5) := by
    intro t ht
    have h1 := hd_eq 1 (jL + 3 * t + 2) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) _
      (hband_hi t (by omega) (1 + (jL + 3 * t + 2)) (by omega) (by omega))
    have h2 := hd_eq 2 (jL + 3 * t + 2) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) _
      (hband_hi t (by omega) (2 + (jL + 3 * t + 2)) (by omega) (by omega))
    have h3 := hd_eq 3 (jL + 3 * t + 2) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) _
      (hband_hi t (by omega) (3 + (jL + 3 * t + 2)) (by omega) (by omega))
    have h4 := hd_eq 4 (jL + 3 * t + 2) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) _
      (hband_hi (t + 1) (by omega) (4 + (jL + 3 * t + 2)) (by omega) (by omega))
    ext i
    fin_cases i
    · rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · rfl
  have h4col : ∀ (t : ℕ) (ht : t < m),
      colsOfRect v ⟨jL + 3 * t + 1, by omega⟩ 0 = b ⟨t, by omega⟩ ∧
      colsOfRect v ⟨jL + 3 * t + 2, by omega⟩ 5 = b ⟨t + 2, by omega⟩ ∧
      inArc (colsOfRect v ⟨jL + 3 * t + 1, by omega⟩ 5).toNat
            (b ⟨t + 1, by omega⟩).toNat (b ⟨t + 2, by omega⟩).toNat = true ∧
      inArc (colsOfRect v ⟨jL + 3 * t + 2, by omega⟩ 0).toNat
            (b ⟨t + 1, by omega⟩).toNat (b ⟨t, by omega⟩).toNat = true := by
    intro t ht
    have hgr := (goodR_6_iff_cols v).mp hv.1
    have hc0 := hconst t (by omega)
    have hc1 := hmid1_raw t ht
    have hc2 := hmid2_raw t ht
    have hc3 := hconst (t + 1) (by omega)
    have hp01 := hgr.1 (jL + 3 * t) (by omega)
    have hp12 := hgr.1 (jL + 3 * t + 1) (by omega)
    have hp23 := hgr.1 (jL + 3 * t + 2) (by omega)
    have ht012 := hgr.2 (jL + 3 * t) (by omega)
    have ht123 := hgr.2 (jL + 3 * t + 1) (by omega)
    rw [hc0, hc1] at hp01
    rw [hc1, hc2] at hp12
    rw [hc2, show (⟨jL + 3 * t + 2 + 1, _⟩ : Fin C) = ⟨jL + 3 * (t + 1), by omega⟩ from Fin.ext (by simp; omega), hc3] at hp23
    rw [hc0, hc1, hc2] at ht012
    rw [hc1, hc2, show (⟨jL + 3 * t + 1 + 2, _⟩ : Fin C) = ⟨jL + 3 * (t + 1), by omega⟩ from Fin.ext (by simp; omega), hc3] at ht123
    exact (mid_4col_iff (b ⟨t, by omega⟩) (b ⟨t + 1, by omega⟩) (b ⟨t + 2, by omega⟩)
      _ _ _ _ (hgoodAlt t (by omega)) (hgoodAlt (t + 1) (by omega))).mp
      ⟨hp01, hp12, hp23, ht012, ht123⟩
  refine ⟨hgoodAlt, hconst, ?_, ?_, ?_⟩
  · intro t ht
    exact Eq.trans (hmid1_raw t ht) (congrArg (fun x => midCol1 _ _ x _) (h4col t ht).1)
  · intro t ht
    exact Eq.trans (hmid2_raw t ht) (congrArg (fun y => midCol2 _ _ _ y) (h4col t ht).2.1)
  · intro t ht
    refine ⟨?_, ?_⟩
    · simp only [← D4_toNat_eq_toFin4]; exact (h4col t ht).2.2.2
    · simp only [← D4_toNat_eq_toFin4]; exact (h4col t ht).2.2.1

abbrev Pack6 (C : ℕ) (p : Fin 3) : Type :=
  Σ (b : { b : Fin (mSteps6 C p + 2) → D4 // GoodAlt (mSteps6 C p + 2) b }),
    (Σ (k0 : D4), { gL : Fin (jL6 p + 1) → Fin 6 → D4 //
      GoodCols6 1 (jL6 p) gL ∧
      gL ⟨jL6 p, by omega⟩ = constCol (k0.sub4 (b.1 0)) (k0.sub4 (b.1 1)) }) ×
    (∀ t : Fin (mSteps6 C p),
      { x2 : Fin 4 // inArc x2.val (b.1 ⟨t.val + 1, by omega⟩).toFin4.val (b.1 ⟨t.val, by omega⟩).toFin4.val = true } ×
      { y1 : Fin 4 // inArc y1.val (b.1 ⟨t.val + 1, by omega⟩).toFin4.val (b.1 ⟨t.val + 2, by omega⟩).toFin4.val = true }) ×
    (Σ (kR : D4), { gR : Fin (jR6 C p + 1) → Fin 6 → D4 //
      GoodCols6 1 (jR6 C p) gR ∧
      gR ⟨jR6 C p, by omega⟩ =
        constCol (kR.sub4 (b.1 ⟨mSteps6 C p + 1, by omega⟩)) (kR.sub4 (b.1 ⟨mSteps6 C p, by omega⟩)) })

structure Pack6Data (C : ℕ) (p : Fin 3) where
  b : Fin (mSteps6 C p + 2) → D4
  k0 : D4
  gL : Fin (jL6 p + 1) → Fin 6 → D4
  xy : Fin (mSteps6 C p) → Fin 4 × Fin 4
  kR : D4
  gR : Fin (jR6 C p + 1) → Fin 6 → D4

def Pack6Ok {C : ℕ} (p : Fin 3) (d : Pack6Data C p) : Prop :=
  GoodAlt (mSteps6 C p + 2) d.b ∧
  GoodCols6 1 (jL6 p) d.gL ∧
  d.gL ⟨jL6 p, by omega⟩ = constCol (d.k0.sub4 (d.b 0)) (d.k0.sub4 (d.b 1)) ∧
  (∀ t : Fin (mSteps6 C p),
    inArc (d.xy t).1.val (d.b ⟨t.val + 1, by omega⟩).toFin4.val (d.b ⟨t.val, by omega⟩).toFin4.val = true ∧
    inArc (d.xy t).2.val (d.b ⟨t.val + 1, by omega⟩).toFin4.val (d.b ⟨t.val + 2, by omega⟩).toFin4.val = true) ∧
  GoodCols6 1 (jR6 C p) d.gR ∧
  d.gR ⟨jR6 C p, by omega⟩ =
    constCol (d.kR.sub4 (d.b ⟨mSteps6 C p + 1, by omega⟩)) (d.kR.sub4 (d.b ⟨mSteps6 C p, by omega⟩))

open Classical in
instance instFintypePack6Data (C : ℕ) (p : Fin 3) : Fintype (Pack6Data C p) :=
  Fintype.ofEquiv
    ((Fin (mSteps6 C p + 2) → D4) × D4 × (Fin (jL6 p + 1) → Fin 6 → D4) ×
     (Fin (mSteps6 C p) → Fin 4 × Fin 4) × D4 × (Fin (jR6 C p + 1) → Fin 6 → D4))
    { toFun := fun ⟨b, k0, gL, xy, kR, gR⟩ => ⟨b, k0, gL, xy, kR, gR⟩
      invFun := fun d => ⟨d.b, d.k0, d.gL, d.xy, d.kR, d.gR⟩
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

open Classical in
lemma card_pack6 {C : ℕ} (hC : 14 ≤ C) (p : Fin 3) :
    Fintype.card { d : Pack6Data C p // Pack6Ok p d } =
      4 * sumLeftEnd (dpAD_of (jL6 p)) * sumLeftEnd (dpAD_of (jR6 C p)) * 10 ^ (mSteps6 C p - 1) := by
  let E : { d : Pack6Data C p // Pack6Ok p d } ≃ Pack6 C p :=
    { toFun := fun ⟨d, hd⟩ =>
        ⟨⟨d.b, hd.1⟩, ⟨d.k0, ⟨d.gL, hd.2.1, hd.2.2.1⟩⟩,
         fun t => (⟨(d.xy t).1, (hd.2.2.2.1 t).1⟩, ⟨(d.xy t).2, (hd.2.2.2.1 t).2⟩),
         ⟨d.kR, ⟨d.gR, hd.2.2.2.2.1, hd.2.2.2.2.2⟩⟩⟩
      invFun := fun P =>
        ⟨⟨P.1.1, P.2.1.1, P.2.1.2.1, fun t => ((P.2.2.1 t).1.1, (P.2.2.1 t).2.1),
          P.2.2.2.1, P.2.2.2.2.1⟩,
         P.1.2, P.2.1.2.2.1, P.2.1.2.2.2,
         fun t => ⟨(P.2.2.1 t).1.2, (P.2.2.1 t).2.2⟩,
         P.2.2.2.2.2.1, P.2.2.2.2.2.2⟩
      left_inv := fun ⟨⟨_, _, _, _, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩, _, ⟨_, ⟨_, _⟩⟩⟩ => rfl }
  rw [Fintype.card_congr E]
  have hjL4 := jL6_ge4 p
  have hjL6 := jL6_le6 p
  have hjR4 := jR6_ge4 C p
  have hjR6 := jR6_le6 C p
  have hm1 := mSteps6_ge1 hC p
  unfold Pack6
  rw [Fintype.card_sigma]
  have hterm : ∀ b : { b : Fin (mSteps6 C p + 2) → D4 // GoodAlt (mSteps6 C p + 2) b },
      Fintype.card
        ((Σ (k0 : D4), { gL : Fin (jL6 p + 1) → Fin 6 → D4 //
            GoodCols6 1 (jL6 p) gL ∧
            gL ⟨jL6 p, by omega⟩ = constCol (k0.sub4 (b.1 0)) (k0.sub4 (b.1 1)) }) ×
         (∀ t : Fin (mSteps6 C p),
            { x2 : Fin 4 // inArc x2.val (b.1 ⟨t.val + 1, by omega⟩).toFin4.val (b.1 ⟨t.val, by omega⟩).toFin4.val = true } ×
            { y1 : Fin 4 // inArc y1.val (b.1 ⟨t.val + 1, by omega⟩).toFin4.val (b.1 ⟨t.val + 2, by omega⟩).toFin4.val = true }) ×
         (Σ (kR : D4), { gR : Fin (jR6 C p + 1) → Fin 6 → D4 //
            GoodCols6 1 (jR6 C p) gR ∧
            gR ⟨jR6 C p, by omega⟩ =
              constCol (kR.sub4 (b.1 ⟨mSteps6 C p + 1, by omega⟩)) (kR.sub4 (b.1 ⟨mSteps6 C p, by omega⟩)) })) =
      LTot (dpAD_of (jL6 p)) (b.1 0) (b.1 1) *
      (∏ t : Fin (mSteps6 C p),
        top_k (b.1 ⟨t.val, by omega⟩).toFin4 (b.1 ⟨t.val + 1, by omega⟩).toFin4 *
        bot_k (b.1 ⟨t.val + 1, by omega⟩).toFin4 (b.1 ⟨t.val + 2, by omega⟩).toFin4) *
      LTot (dpAD_of (jR6 C p)) (b.1 ⟨mSteps6 C p + 1, by omega⟩) (b.1 ⟨mSteps6 C p, by omega⟩) := by
    intro b
    rw [Fintype.card_prod, Fintype.card_prod,
        card_leftPiece (jL6 p) hjL4 hjL6 (b.1 0) (b.1 1),
        card_leftPiece (jR6 C p) hjR4 hjR6 (b.1 ⟨mSteps6 C p + 1, by omega⟩) (b.1 ⟨mSteps6 C p, by omega⟩),
        Fintype.card_pi]
    have hmid : (∏ t : Fin (mSteps6 C p),
        Fintype.card
          ({ x2 : Fin 4 // inArc x2.val (b.1 ⟨t.val + 1, by omega⟩).toFin4.val (b.1 ⟨t.val, by omega⟩).toFin4.val = true } ×
           { y1 : Fin 4 // inArc y1.val (b.1 ⟨t.val + 1, by omega⟩).toFin4.val (b.1 ⟨t.val + 2, by omega⟩).toFin4.val = true })) =
        ∏ t : Fin (mSteps6 C p),
          top_k (b.1 ⟨t.val, by omega⟩).toFin4 (b.1 ⟨t.val + 1, by omega⟩).toFin4 *
          bot_k (b.1 ⟨t.val + 1, by omega⟩).toFin4 (b.1 ⟨t.val + 2, by omega⟩).toFin4 := by
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [Fintype.card_prod]
      have hne01 : (b.1 ⟨t.val, by omega⟩).toFin4 ≠ (b.1 ⟨t.val + 1, by omega⟩).toFin4 := fun h =>
        b.2 t.val (by omega) (d4EquivFin4.injective h)
      have hne12 : (b.1 ⟨t.val + 1, by omega⟩).toFin4 ≠ (b.1 ⟨t.val + 2, by omega⟩).toFin4 := fun h =>
        b.2 (t.val + 1) (by omega) (d4EquivFin4.injective h)
      rw [card_inArc_top _ _ hne01, card_inArc_bot _ _ hne12]
    rw [hmid, mul_assoc]
  simp_rw [hterm]
  exact sum_pack_eq (mSteps6 C p) hm1 (dpAD_of (jL6 p)) (dpAD_of (jR6 C p))
    (dpAD_of_depth (jL6 p) hjL4 hjL6) (dpAD_of_depth (jR6 C p) hjR4 hjR6)

def colOfPack6 {C : ℕ} (hC : 14 ≤ C) (p : Fin 3) (d : Pack6Data C p) (j : Fin C) : Fin 6 → D4 :=
  if hjL : j.val ≤ jL6 p then
    fun i => d.k0.neg4.sub4 (d.gL ⟨j.val, by omega⟩ i)
  else if hj' : jL6 p + 3 * mSteps6 C p ≤ j.val then
    revSub d.kR.neg4
      (d.gR ⟨C - 1 - j.val, by have := mSteps6_eq hC p; omega⟩)
  else
    let t := (j.val - jL6 p) / 3
    let r := (j.val - jL6 p) % 3
    if r = 0 then
      constCol (d.b ⟨t, by have := mSteps6_eq hC p; omega⟩)
               (d.b ⟨t + 1, by have := mSteps6_eq hC p; omega⟩)
    else if r = 1 then
      midCol1 (d.b ⟨t, by have := mSteps6_eq hC p; omega⟩)
              (d.b ⟨t + 1, by have := mSteps6_eq hC p; omega⟩)
              (d.b ⟨t, by have := mSteps6_eq hC p; omega⟩)
              (D4.ofFin4 (d.xy ⟨t, by have := mSteps6_eq hC p; omega⟩).2)
    else
      midCol2 (d.b ⟨t + 1, by have := mSteps6_eq hC p; omega⟩)
              (d.b ⟨t + 2, by have := mSteps6_eq hC p; omega⟩)
              (D4.ofFin4 (d.xy ⟨t, by have := mSteps6_eq hC p; omega⟩).1)
              (d.b ⟨t + 2, by have := mSteps6_eq hC p; omega⟩)

lemma colOfPack6_left {C : ℕ} (hC : 14 ≤ C) (p : Fin 3) (d : Pack6Data C p)
    {j : ℕ} (hj : j ≤ jL6 p) (hjC : j < C) :
    colOfPack6 hC p d ⟨j, hjC⟩ = fun i => d.k0.neg4.sub4 (d.gL ⟨j, by omega⟩ i) := by
  dsimp only [colOfPack6]
  rw [dif_pos hj]

lemma colOfPack6_right {C : ℕ} (hC : 14 ≤ C) (p : Fin 3) (d : Pack6Data C p)
    {j : ℕ} (hj : jL6 p + 3 * mSteps6 C p ≤ j) (hjC : j < C) :
    colOfPack6 hC p d ⟨j, hjC⟩ =
      revSub d.kR.neg4 (d.gR ⟨C - 1 - j, by have := mSteps6_eq hC p; omega⟩) := by
  have hm1 := mSteps6_ge1 hC p
  dsimp only [colOfPack6]
  rw [dif_neg (by omega), dif_pos hj]

lemma colOfPack6_const {C : ℕ} (hC : 14 ≤ C) (p : Fin 3) (d : Pack6Data C p) (hd : Pack6Ok p d)
    {t : ℕ} (ht : t ≤ mSteps6 C p) :
    colOfPack6 hC p d ⟨jL6 p + 3 * t, by have := jL6_col_lt hC p ht; omega⟩ =
      constCol (d.b ⟨t, by omega⟩) (d.b ⟨t + 1, by omega⟩) := by
  have hm1 := mSteps6_ge1 hC p
  have hmeq := mSteps6_eq hC p
  by_cases ht0 : t = 0
  · subst ht0
    rw [colOfPack6_left hC p d (by omega)]
    ext i
    have hg := congrFun hd.2.2.1 i
    dsimp only [constCol] at hg ⊢
    rw [show (⟨jL6 p + 3 * 0, by omega⟩ : Fin (jL6 p + 1)) = ⟨jL6 p, by omega⟩ from Fin.ext (by simp), hg]
    split_ifs <;> simp [D4.neg4_sub4]
  · by_cases htm : t = mSteps6 C p
    · subst htm
      rw [colOfPack6_right hC p d (by omega)]
      ext i
      have hi_lt : 5 - i.val < 6 := by omega
      have hg := congrFun hd.2.2.2.2.2 ⟨5 - i.val, hi_lt⟩
      dsimp only [revSub, constCol] at hg ⊢
      have heq_idx : (⟨C - 1 - (jL6 p + 3 * mSteps6 C p), by omega⟩ : Fin (jR6 C p + 1)) =
          ⟨jR6 C p, by omega⟩ := Fin.ext (by simp; omega)
      rw [heq_idx, hg]
      by_cases hi3 : i.val < 3
      · have h5 : ¬(5 - i.val < 3) := by omega
        simp [hi3, h5, D4.neg4_sub4]
      · have h5 : 5 - i.val < 3 := by omega
        simp [hi3, h5, D4.neg4_sub4]
    · dsimp only [colOfPack6]
      rw [dif_neg (by omega), dif_neg (by omega)]
      have hdiv : (jL6 p + 3 * t - jL6 p) / 3 = t := by omega
      have hmod : (jL6 p + 3 * t - jL6 p) % 3 = 0 := by omega
      simp only [hmod, ↓reduceIte]
      have hfin : (⟨(jL6 p + 3 * t - jL6 p) / 3, by omega⟩ : Fin (mSteps6 C p + 2)) = ⟨t, by omega⟩ :=
        Fin.ext (by simp [hdiv])
      have hfin1 : (⟨(jL6 p + 3 * t - jL6 p) / 3 + 1, by omega⟩ : Fin (mSteps6 C p + 2)) = ⟨t + 1, by omega⟩ :=
        Fin.ext (by simp [hdiv])
      rw [hfin, hfin1]

lemma colOfPack6_const_mid {C : ℕ} (hC : 14 ≤ C) (p : Fin 3) (d : Pack6Data C p)
    {t : ℕ} (ht0 : 0 < t) (ht : t < mSteps6 C p) :
    colOfPack6 hC p d ⟨jL6 p + 3 * t, by have := jL6_col_lt hC p (Nat.le_of_lt ht); omega⟩ =
      constCol (d.b ⟨t, by omega⟩) (d.b ⟨t + 1, by omega⟩) := by
  have hmeq := mSteps6_eq hC p
  dsimp only [colOfPack6]
  rw [dif_neg (by omega), dif_neg (by omega)]
  have hdiv : (jL6 p + 3 * t - jL6 p) / 3 = t := by omega
  have hmod : (jL6 p + 3 * t - jL6 p) % 3 = 0 := by omega
  simp only [hmod, ↓reduceIte]
  have hfin : (⟨(jL6 p + 3 * t - jL6 p) / 3, by omega⟩ : Fin (mSteps6 C p + 2)) = ⟨t, by omega⟩ :=
    Fin.ext (by simp [hdiv])
  have hfin1 : (⟨(jL6 p + 3 * t - jL6 p) / 3 + 1, by omega⟩ : Fin (mSteps6 C p + 2)) = ⟨t + 1, by omega⟩ :=
    Fin.ext (by simp [hdiv])
  rw [hfin, hfin1]

lemma colOfPack6_mid1 {C : ℕ} (hC : 14 ≤ C) (p : Fin 3) (d : Pack6Data C p)
    {t : ℕ} (ht : t < mSteps6 C p) :
    colOfPack6 hC p d ⟨jL6 p + 3 * t + 1, by have := jL6_col_lt hC p (Nat.le_of_lt ht); omega⟩ =
      midCol1 (d.b ⟨t, by omega⟩) (d.b ⟨t + 1, by omega⟩) (d.b ⟨t, by omega⟩)
        (D4.ofFin4 (d.xy ⟨t, ht⟩).2) := by
  dsimp only [colOfPack6]
  rw [dif_neg (by omega), dif_neg (by omega)]
  have hdiv : (jL6 p + 3 * t + 1 - jL6 p) / 3 = t := by omega
  have hmod : (jL6 p + 3 * t + 1 - jL6 p) % 3 = 1 := by omega
  simp only [hmod, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
  have hft : (⟨(jL6 p + 3 * t + 1 - jL6 p) / 3, by omega⟩ : Fin (mSteps6 C p)) = ⟨t, ht⟩ :=
    Fin.ext (by simp [hdiv])
  have hfb0 : (⟨(jL6 p + 3 * t + 1 - jL6 p) / 3, by omega⟩ : Fin (mSteps6 C p + 2)) = ⟨t, by omega⟩ :=
    Fin.ext (by simp [hdiv])
  have hfb1 : (⟨(jL6 p + 3 * t + 1 - jL6 p) / 3 + 1, by omega⟩ : Fin (mSteps6 C p + 2)) = ⟨t + 1, by omega⟩ :=
    Fin.ext (by simp [hdiv])
  rw [hft, hfb0, hfb1]

lemma colOfPack6_mid2 {C : ℕ} (hC : 14 ≤ C) (p : Fin 3) (d : Pack6Data C p)
    {t : ℕ} (ht : t < mSteps6 C p) :
    colOfPack6 hC p d ⟨jL6 p + 3 * t + 2, by have := jL6_col_lt hC p (Nat.le_of_lt ht); omega⟩ =
      midCol2 (d.b ⟨t + 1, by omega⟩) (d.b ⟨t + 2, by omega⟩)
        (D4.ofFin4 (d.xy ⟨t, ht⟩).1) (d.b ⟨t + 2, by omega⟩) := by
  dsimp only [colOfPack6]
  rw [dif_neg (by omega), dif_neg (by omega)]
  have hdiv : (jL6 p + 3 * t + 2 - jL6 p) / 3 = t := by omega
  have hmod : (jL6 p + 3 * t + 2 - jL6 p) % 3 = 2 := by omega
  simp only [hmod, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  have hft : (⟨(jL6 p + 3 * t + 2 - jL6 p) / 3, by omega⟩ : Fin (mSteps6 C p)) = ⟨t, ht⟩ :=
    Fin.ext (by simp [hdiv])
  have hfb1 : (⟨(jL6 p + 3 * t + 2 - jL6 p) / 3 + 1, by omega⟩ : Fin (mSteps6 C p + 2)) = ⟨t + 1, by omega⟩ :=
    Fin.ext (by simp [hdiv])
  have hfb2 : (⟨(jL6 p + 3 * t + 2 - jL6 p) / 3 + 2, by omega⟩ : Fin (mSteps6 C p + 2)) = ⟨t + 2, by omega⟩ :=
    Fin.ext (by simp [hdiv])
  rw [hft, hfb1, hfb2]

private lemma pack6_htriple_Rjoin {C : ℕ} (hC : 14 ≤ C) (p : Fin 3) (d : Pack6Data C p) (hd : Pack6Ok p d) :
    let jL := jL6 p
    let jR := jR6 C p
    let m := mSteps6 C p
    let j' := jL + 3 * m
    okTriple6 (colOfPack6 hC p d ⟨j' - 1, by have := mSteps6_ge1 hC p; have := mSteps6_eq hC p; have := jR6_ge4 C p; omega⟩)
              (colOfPack6 hC p d ⟨j', by have := mSteps6_eq hC p; have := jR6_ge4 C p; omega⟩)
              (colOfPack6 hC p d ⟨j' + 1, by have := mSteps6_eq hC p; have := jR6_ge4 C p; omega⟩) = true := by
  intro jL jR m j'
  have hm1 : 1 ≤ m := mSteps6_ge1 hC p
  have hmeq : j' = C - 1 - jR := mSteps6_eq hC p
  have hjR4 : 4 ≤ jR := jR6_ge4 C p
  have hjR6 : jR ≤ 6 := jR6_le6 C p
  have hm_lt : m - 1 < m := by omega
  have hj0 : j' - 1 = jL6 p + 3 * (m - 1) + 2 := by dsimp [j', jL, m]; omega
  have hj1 : j' = jL6 p + 3 * mSteps6 C p := rfl
  rw [show (⟨j' - 1, by omega⟩ : Fin C) = ⟨jL6 p + 3 * (m - 1) + 2, by omega⟩ from Fin.ext hj0,
      show (⟨j', by omega⟩ : Fin C) = ⟨jL6 p + 3 * mSteps6 C p, by omega⟩ from Fin.ext hj1,
      colOfPack6_mid2 hC p d hm_lt,
      colOfPack6_const hC p d hd (le_refl _),
      colOfPack6_right hC p d (by omega) (by omega)]
  have hidx_eq : (⟨m - 1 + 1, by omega⟩ : Fin (mSteps6 C p + 2)) = ⟨mSteps6 C p, by omega⟩ :=
    Fin.ext (by dsimp [m]; omega)
  have hidx_eq2 : (⟨m - 1 + 2, by omega⟩ : Fin (mSteps6 C p + 2)) = ⟨mSteps6 C p + 1, by omega⟩ :=
    Fin.ext (by dsimp [m]; omega)
  rw [hidx_eq, hidx_eq2]
  have hp_d : okPair6 (constCol (d.b ⟨mSteps6 C p, by omega⟩) (d.b ⟨mSteps6 C p + 1, by omega⟩))
      (revSub d.kR.neg4 (d.gR ⟨C - 1 - (j' + 1), by omega⟩)) = true := by
    have hconst_rev : constCol (d.b ⟨mSteps6 C p, by omega⟩) (d.b ⟨mSteps6 C p + 1, by omega⟩) =
        revSub d.kR.neg4 (d.gR ⟨jR6 C p, by omega⟩) := by
      rw [hd.2.2.2.2.2]
      ext i
      dsimp only [revSub, constCol]
      by_cases hi3 : i.val < 3
      · have h5 : ¬(5 - i.val < 3) := by omega
        simp [hi3, h5, D4.neg4_sub4]
      · have h5 : 5 - i.val < 3 := by omega
        simp [hi3, h5, D4.neg4_sub4]
    rw [hconst_rev, okPair6_revSub]
    have hidx_r : (⟨jR6 C p, by omega⟩ : Fin (jR6 C p + 1)) = ⟨(C - 1 - (j' + 1)) + 1, by omega⟩ :=
      Fin.ext (by dsimp [jR]; omega)
    rw [hidx_r]
    exact hd.2.2.2.2.1.2.1 (C - 1 - (j' + 1)) (by omega)
  have had_R := hd.2.2.2.2.1.2.2.2 (jR - 1) (by omega)
  unfold adStepCond at had_R
  simp only [show ¬(1 = 0 ∨ jR - 1 = 0) by omega, show ¬(jR - 1 = 1) by omega,
    show ¬(jR - 1 = 2) by omega, ↓reduceIte] at had_R
  have hstep_idx : (⟨jR - 1 + 1, by omega⟩ : Fin (jR6 C p + 1)) = ⟨jR6 C p, by omega⟩ :=
    Fin.ext (by dsimp [jR]; omega)
  have hprev_idx : (⟨C - 1 - (j' + 1), by omega⟩ : Fin (jR6 C p + 1)) = ⟨jR - 1, by omega⟩ :=
    Fin.ext (by dsimp [jR]; omega)
  rw [hstep_idx, hd.2.2.2.2.2] at had_R
  rw [hprev_idx] at hp_d ⊢
  have hd1 : revSub d.kR.neg4 (d.gR ⟨jR - 1, by omega⟩) 1 = d.b ⟨mSteps6 C p, by omega⟩ := by
    dsimp only [revSub]
    have h4 : (⟨5 - (1 : Fin 6).val, by omega⟩ : Fin 6) = 4 := rfl
    rw [h4, ← had_R.2]; simp [constCol, D4.neg4_sub4]
  have hd2 : revSub d.kR.neg4 (d.gR ⟨jR - 1, by omega⟩) 2 = d.b ⟨mSteps6 C p + 1, by omega⟩ := by
    dsimp only [revSub]
    have h3 : (⟨5 - (2 : Fin 6).val, by omega⟩ : Fin 6) = 3 := rfl
    rw [h3, ← had_R.1]; simp [constCol, D4.neg4_sub4]
  have hx2 : inArc (D4.ofFin4 (d.xy ⟨m - 1, hm_lt⟩).1).toNat
      (d.b ⟨mSteps6 C p, by omega⟩).toNat (d.b ⟨m - 1, by omega⟩).toNat = true := by
    have h1 := (hd.2.2.2.1 ⟨m - 1, hm_lt⟩).1
    have hidxm1 : (⟨(m - 1) + 1, by omega⟩ : Fin (mSteps6 C p + 2)) = ⟨mSteps6 C p, by omega⟩ :=
      Fin.ext (by dsimp [m]; omega)
    simp only [D4_toNat_eq_toFin4, D4.toFin4_ofFin4]
    rw [← hidxm1]
    exact h1
  have hne_prev : d.b ⟨m - 1, by omega⟩ ≠ d.b ⟨mSteps6 C p, by omega⟩ := by
    have h0 := hd.1 (m - 1) (by omega)
    have hidxm1 : (⟨(m - 1) + 1, by omega⟩ : Fin (mSteps6 C p + 2)) = ⟨mSteps6 C p, by omega⟩ :=
      Fin.ext (by dsimp [m]; omega)
    rwa [hidxm1] at h0
  have hne_last : d.b ⟨mSteps6 C p, by omega⟩ ≠ d.b ⟨mSteps6 C p + 1, by omega⟩ := hd.1 m (by omega)
  exact (right_triple_auto (d.b ⟨m - 1, by omega⟩) (d.b ⟨mSteps6 C p, by omega⟩)
    (d.b ⟨mSteps6 C p + 1, by omega⟩) _ _ hne_prev hne_last hd1 hd2 hp_d hx2).2.2

lemma pack6_goodAD {C : ℕ} (hC : 14 ≤ C) (p : Fin 3) (d : Pack6Data C p) (hd : Pack6Ok p d)
    (hdiam : ∀ {v : Rect 6 C}, Good_AD 6 C v → ∀ {i j : ℕ}, InDm 6 C i j → ent v i j = fDiag v (i + j))
    (hfdiff : ∀ {v : Rect 6 C}, Good_AD 6 C v → ∃! q : Fin 3, HasPhase v q) :
    let v := rectOfCols (colOfPack6 hC p d)
    Good_AD 6 C v ∧ HasPhase v p := by
  intro v
  set jL := jL6 p
  set jR := jR6 C p
  set m := mSteps6 C p
  set j' := jL + 3 * m
  have hm1 : 1 ≤ m := mSteps6_ge1 hC p
  have hmeq : j' = C - 1 - jR := mSteps6_eq hC p
  have hjL4 : 4 ≤ jL := jL6_ge4 p
  have hjL6 : jL ≤ 6 := jL6_le6 p
  have hjR4 : 4 ≤ jR := jR6_ge4 C p
  have hjR6 : jR ≤ 6 := jR6_le6 C p
  have hcols : colsOfRect v = colOfPack6 hC p d := colsOfRect_rectOfCols _
  have hpair : ∀ j : ℕ, (hj : j + 1 < C) →
      okPair6 (colsOfRect v ⟨j, by omega⟩) (colsOfRect v ⟨j + 1, hj⟩) = true := by
    intro j hj
    rw [hcols]
    by_cases hj_left : j < jL
    · rw [colOfPack6_left hC p d (by omega) (by omega),
          colOfPack6_left hC p d (by omega) hj, okPair6_sub4]
      exact hd.2.1.2.1 j (by omega)
    · by_cases hj_mid : j < j'
      · let t := (j - jL) / 3
        let r := (j - jL) % 3
        have ht : t < m := by dsimp [t]; omega
        have hj_eq : j = jL + 3 * t + r := by dsimp [t, r]; omega
        have h4 := fun ht' => (mid_4col_iff (d.b ⟨t, by omega⟩) (d.b ⟨t + 1, by omega⟩)
          (d.b ⟨t + 2, by omega⟩) (d.b ⟨t, by omega⟩) (D4.ofFin4 (d.xy ⟨t, ht'⟩).2)
          (D4.ofFin4 (d.xy ⟨t, ht'⟩).1) (d.b ⟨t + 2, by omega⟩)
          (hd.1 t (by omega)) (hd.1 (t + 1) (by omega))).mpr
          ⟨rfl, rfl,
           by simpa [D4_toNat_eq_toFin4, D4.toFin4_ofFin4] using (hd.2.2.2.1 ⟨t, ht'⟩).2,
           by simpa [D4_toNat_eq_toFin4, D4.toFin4_ofFin4] using (hd.2.2.2.1 ⟨t, ht'⟩).1⟩
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr0 | hr1 | hr2
        · have hj0 : j = jL + 3 * t := by omega
          have hj1 : j + 1 = jL + 3 * t + 1 := by omega
          rw [show (⟨j, by omega⟩ : Fin C) = ⟨jL + 3 * t, by omega⟩ from Fin.ext hj0,
              show (⟨j + 1, hj⟩ : Fin C) = ⟨jL + 3 * t + 1, by omega⟩ from Fin.ext hj1,
              colOfPack6_const hC p d hd (by omega), colOfPack6_mid1 hC p d ht]
          exact (h4 ht).1
        · have hj0 : j = jL + 3 * t + 1 := by omega
          have hj1 : j + 1 = jL + 3 * t + 2 := by omega
          rw [show (⟨j, by omega⟩ : Fin C) = ⟨jL + 3 * t + 1, by omega⟩ from Fin.ext hj0,
              show (⟨j + 1, hj⟩ : Fin C) = ⟨jL + 3 * t + 2, by omega⟩ from Fin.ext hj1,
              colOfPack6_mid1 hC p d ht, colOfPack6_mid2 hC p d ht]
          exact (h4 ht).2.1
        · have hj0 : j = jL + 3 * t + 2 := by omega
          have hj1 : j + 1 = jL + 3 * (t + 1) := by omega
          rw [show (⟨j, by omega⟩ : Fin C) = ⟨jL + 3 * t + 2, by omega⟩ from Fin.ext hj0,
              show (⟨j + 1, hj⟩ : Fin C) = ⟨jL + 3 * (t + 1), by omega⟩ from Fin.ext hj1,
              colOfPack6_mid2 hC p d ht, colOfPack6_const hC p d hd (by omega)]
          exact (h4 ht).2.2.1
      · rw [colOfPack6_right hC p d (by omega) (by omega),
            colOfPack6_right hC p d (by omega) hj, okPair6_revSub]
        have hidx : (⟨C - 1 - j, by omega⟩ : Fin (jR + 1)) = ⟨(C - 1 - (j + 1)) + 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hidx]
        exact hd.2.2.2.2.1.2.1 (C - 1 - (j + 1)) (by omega)
  have htriple : ∀ j : ℕ, (hj : j + 2 < C) →
      okTriple6 (colsOfRect v ⟨j, by omega⟩) (colsOfRect v ⟨j + 1, by omega⟩)
        (colsOfRect v ⟨j + 2, hj⟩) = true := by
    intro j hj
    rw [hcols]
    by_cases hj_left : j + 2 ≤ jL
    · rw [colOfPack6_left hC p d (by omega) (by omega),
          colOfPack6_left hC p d (by omega) (by omega),
          colOfPack6_left hC p d (by omega) hj, okTriple6_sub4]
      exact hd.2.1.2.2.1 j (by omega)
    · by_cases hj_Ljoin : j + 1 = jL
      · have hj_eq : j = jL - 1 := by omega
        have hj2_eq : j + 2 = jL + 3 * 0 + 1 := by omega
        rw [show (⟨j, by omega⟩ : Fin C) = ⟨jL - 1, by omega⟩ from Fin.ext hj_eq,
            show (⟨j + 1, by omega⟩ : Fin C) = ⟨jL + 3 * 0, by omega⟩ from Fin.ext (by simp [hj_Ljoin]),
            show (⟨j + 2, hj⟩ : Fin C) = ⟨jL + 3 * 0 + 1, by omega⟩ from Fin.ext hj2_eq,
            colOfPack6_left hC p d (by omega) (by omega),
            colOfPack6_const hC p d hd (by omega),
            colOfPack6_mid1 hC p d hm1]
        have hp_a : okPair6 (fun i => d.k0.neg4.sub4 (d.gL ⟨jL - 1, by omega⟩ i))
            (constCol (d.b 0) (d.b 1)) = true := by
          have hpair0 := hpair (jL - 1) (by omega)
          rw [hcols, colOfPack6_left hC p d (by omega) (by omega),
              show (⟨jL - 1 + 1, _⟩ : Fin C) = ⟨jL + 3 * 0, by omega⟩ from Fin.ext (by simp; omega),
              colOfPack6_const hC p d hd (by omega)] at hpair0
          exact hpair0
        have had_L := hd.2.1.2.2.2 (jL - 1) (by omega)
        unfold adStepCond at had_L
        simp only [show ¬(1 = 0 ∨ jL - 1 = 0) by omega, show ¬(jL - 1 = 1) by omega,
          show ¬(jL - 1 = 2) by omega, ↓reduceIte] at had_L
        have hstep_idx : (⟨jL - 1 + 1, by omega⟩ : Fin (jL + 1)) = ⟨jL, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hstep_idx, hd.2.2.1] at had_L
        have ha3 : d.k0.neg4.sub4 (d.gL ⟨jL - 1, by omega⟩ 3) = d.b 0 := by
          rw [← had_L.1]; simp [constCol, D4.neg4_sub4]
        have ha4 : d.k0.neg4.sub4 (d.gL ⟨jL - 1, by omega⟩ 4) = d.b 1 := by
          rw [← had_L.2]; simp [constCol, D4.neg4_sub4]
        have hy1 : inArc (D4.ofFin4 (d.xy ⟨0, hm1⟩).2).toNat
            (d.b 1).toNat (d.b 2).toNat = true := by
          have h0 := (hd.2.2.2.1 ⟨0, hm1⟩).2
          have h1_idx : (1 : Fin (m + 2)) = ⟨0 + 1, by dsimp [m]; omega⟩ :=
            Fin.ext (by change 1 % (m + 2) = 1; dsimp [m]; rw [Nat.mod_eq_of_lt (by omega)])
          have h2_idx : (2 : Fin (m + 2)) = ⟨0 + 2, by dsimp [m]; omega⟩ :=
            Fin.ext (by change 2 % (m + 2) = 2; dsimp [m]; rw [Nat.mod_eq_of_lt (by omega)])
          simp only [D4_toNat_eq_toFin4, D4.toFin4_ofFin4]
          rw [h1_idx, h2_idx]; exact h0
        have hb01 : d.b 0 ≠ d.b 1 := hd.1 0 (by omega)
        have hb12 : d.b 1 ≠ d.b 2 := by
          have h2_idx : (2 : Fin (m + 2)) = ⟨1 + 1, by dsimp [m]; omega⟩ :=
            Fin.ext (by change 2 % (m + 2) = 2; dsimp [m]; rw [Nat.mod_eq_of_lt (by omega)])
          rw [h2_idx]; exact hd.1 1 (by omega)
        exact (left_triple_auto (d.b 0) (d.b 1) (d.b 2) _ _
          hb01 hb12 ha3 ha4 hp_a hy1).2.2
      · by_cases hj_mid : j + 2 ≤ j'
        · let t := (j - jL) / 3
          let r := (j - jL) % 3
          have ht : t < m := by dsimp [t]; omega
          have hj_eq : j = jL + 3 * t + r := by dsimp [t, r]; omega
          have h4 := fun ht' => (mid_4col_iff (d.b ⟨t, by omega⟩) (d.b ⟨t + 1, by omega⟩)
            (d.b ⟨t + 2, by omega⟩) (d.b ⟨t, by omega⟩) (D4.ofFin4 (d.xy ⟨t, ht'⟩).2)
            (D4.ofFin4 (d.xy ⟨t, ht'⟩).1) (d.b ⟨t + 2, by omega⟩)
            (hd.1 t (by omega)) (hd.1 (t + 1) (by omega))).mpr
            ⟨rfl, rfl,
             by simpa [D4_toNat_eq_toFin4, D4.toFin4_ofFin4] using (hd.2.2.2.1 ⟨t, ht'⟩).2,
             by simpa [D4_toNat_eq_toFin4, D4.toFin4_ofFin4] using (hd.2.2.2.1 ⟨t, ht'⟩).1⟩
          rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr0 | hr1 | hr2
          · have hj0 : j = jL + 3 * t := by omega
            have hj1 : j + 1 = jL + 3 * t + 1 := by omega
            have hj2 : j + 2 = jL + 3 * t + 2 := by omega
            rw [show (⟨j, by omega⟩ : Fin C) = ⟨jL + 3 * t, by omega⟩ from Fin.ext hj0,
                show (⟨j + 1, by omega⟩ : Fin C) = ⟨jL + 3 * t + 1, by omega⟩ from Fin.ext hj1,
                show (⟨j + 2, hj⟩ : Fin C) = ⟨jL + 3 * t + 2, by omega⟩ from Fin.ext hj2,
                colOfPack6_const hC p d hd (by omega), colOfPack6_mid1 hC p d ht, colOfPack6_mid2 hC p d ht]
            exact (h4 ht).2.2.2.1
          · have hj0 : j = jL + 3 * t + 1 := by omega
            have hj1 : j + 1 = jL + 3 * t + 2 := by omega
            have hj2 : j + 2 = jL + 3 * (t + 1) := by omega
            rw [show (⟨j, by omega⟩ : Fin C) = ⟨jL + 3 * t + 1, by omega⟩ from Fin.ext hj0,
                show (⟨j + 1, by omega⟩ : Fin C) = ⟨jL + 3 * t + 2, by omega⟩ from Fin.ext hj1,
                show (⟨j + 2, hj⟩ : Fin C) = ⟨jL + 3 * (t + 1), by omega⟩ from Fin.ext hj2,
                colOfPack6_mid1 hC p d ht, colOfPack6_mid2 hC p d ht, colOfPack6_const hC p d hd (by omega)]
            exact (h4 ht).2.2.2.2
          · have ht1 : t + 1 < m := by dsimp [t] at *; omega
            have hj0 : j = jL + 3 * t + 2 := by omega
            have hj1 : j + 1 = jL + 3 * (t + 1) := by omega
            have hj2 : j + 2 = jL + 3 * (t + 1) + 1 := by omega
            rw [show (⟨j, by omega⟩ : Fin C) = ⟨jL + 3 * t + 2, by omega⟩ from Fin.ext hj0,
                show (⟨j + 1, by omega⟩ : Fin C) = ⟨jL + 3 * (t + 1), by omega⟩ from Fin.ext hj1,
                show (⟨j + 2, hj⟩ : Fin C) = ⟨jL + 3 * (t + 1) + 1, by omega⟩ from Fin.ext hj2,
                colOfPack6_mid2 hC p d ht, colOfPack6_const hC p d hd (by omega), colOfPack6_mid1 hC p d ht1]
            have hx2 : inArc (D4.ofFin4 (d.xy ⟨t, ht⟩).1).toNat
                (d.b ⟨t + 1, by omega⟩).toNat (d.b ⟨t, by omega⟩).toNat = true := by
              simpa [D4_toNat_eq_toFin4, D4.toFin4_ofFin4] using (hd.2.2.2.1 ⟨t, ht⟩).1
            have hy1 : inArc (D4.ofFin4 (d.xy ⟨t + 1, ht1⟩).2).toNat
                (d.b ⟨t + 2, by omega⟩).toNat (d.b ⟨t + 3, by omega⟩).toNat = true := by
              simpa [D4_toNat_eq_toFin4, D4.toFin4_ofFin4] using (hd.2.2.2.1 ⟨t + 1, ht1⟩).2
            exact mid_join_triple _ _ _ _ _ _
              (hd.1 t (by omega)) (hd.1 (t + 1) (by omega)) (hd.1 (t + 2) (by omega)) hx2 hy1
        · by_cases hj_Rjoin : j + 1 = j'
          · rw [show (⟨j, by omega⟩ : Fin C) = ⟨j' - 1, by dsimp [j', jL, m] at *; omega⟩ from
                  Fin.ext (by dsimp [j', jL, m] at *; omega),
                show (⟨j + 1, by omega⟩ : Fin C) = ⟨j', by dsimp [j', jL, m] at *; omega⟩ from
                  Fin.ext hj_Rjoin,
                show (⟨j + 2, hj⟩ : Fin C) = ⟨j' + 1, by dsimp [j', jL, m] at *; omega⟩ from
                  Fin.ext (by dsimp [j', jL, m] at *; omega)]
            exact pack6_htriple_Rjoin hC p d hd
          · rw [colOfPack6_right hC p d (by omega) (by omega),
                colOfPack6_right hC p d (by omega) (by omega),
                colOfPack6_right hC p d (by omega) hj, okTriple6_revSub]
            have hi1 : (⟨C - 1 - (j + 1), by omega⟩ : Fin (jR + 1)) = ⟨(C - 1 - (j + 2)) + 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            have hi2 : (⟨C - 1 - j, by omega⟩ : Fin (jR + 1)) = ⟨(C - 1 - (j + 2)) + 2, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hi1, hi2]
            exact hd.2.2.2.2.1.2.2.1 (C - 1 - (j + 2)) (by omega)
  have had2 : ∀ r c : ℕ, 2 ≤ r → r + 4 ≤ 6 → 2 ≤ c → c + 4 ≤ C → AD (ent v) r c := by
    intro r c hr1 hr2 hc1 hc2
    have hreq : r = 2 := by omega
    subst hreq
    simp only [AD, ent_val _ (by omega : 3 < 6) (by omega : c < C),
      ent_val _ (by omega : 2 < 6) (by omega : c + 1 < C)]
    have had_col : colOfPack6 hC p d ⟨c + 1, by omega⟩ 2 = colOfPack6 hC p d ⟨c, by omega⟩ 3 →
        (v ⟨3, by omega⟩ ⟨c, by omega⟩).val = (v ⟨2, by omega⟩ ⟨c + 1, by omega⟩).val := by
      intro h
      rw [← hcols] at h
      have h' := congrArg (fun x => x.toFin4.val) h
      simp only [colsOfRect, D4.toFin4_ofFin4] at h'
      exact h'.symm
    apply had_col
    by_cases hcL : c < jL
    · rw [colOfPack6_left hC p d (by omega) (by omega), colOfPack6_left hC p d (by omega) (by omega),
          D4.sub4_inj]
      have hadL := hd.2.1.2.2.2 c (by omega)
      unfold adStepCond at hadL
      by_cases hc2' : c = 2
      · have hadL2 := hd.2.1.2.2.2 2 (by omega)
        unfold adStepCond at hadL2
        simp only [show ¬(1 = 0 ∨ 2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at hadL2
        rw [show (⟨c + 1, by omega⟩ : Fin (jL + 1)) = ⟨2 + 1, by omega⟩ from Fin.ext (by simp [hc2']),
            show (⟨c, by omega⟩ : Fin (jL + 1)) = ⟨2, by omega⟩ from Fin.ext hc2']
        exact hadL2.2
      · simp only [show ¬(1 = 0 ∨ c = 0) by omega, show ¬(c = 1) by omega, hc2', ↓reduceIte] at hadL
        exact hadL.1
    · by_cases hcM : c < j'
      · let t := (c - jL) / 3
        let r := (c - jL) % 3
        have ht : t < m := by dsimp [t]; omega
        have hc_eq : c = jL + 3 * t + r := by dsimp [t, r]; omega
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr0 | hr1 | hr2
        · have hc0 : c = jL + 3 * t := by omega
          have hc1' : c + 1 = jL + 3 * t + 1 := by omega
          rw [show (⟨c, by omega⟩ : Fin C) = ⟨jL + 3 * t, by omega⟩ from Fin.ext hc0,
              show (⟨c + 1, by omega⟩ : Fin C) = ⟨jL + 3 * t + 1, by omega⟩ from Fin.ext hc1',
              colOfPack6_const hC p d hd (by omega), colOfPack6_mid1 hC p d ht]; rfl
        · have hc0 : c = jL + 3 * t + 1 := by omega
          have hc1' : c + 1 = jL + 3 * t + 2 := by omega
          rw [show (⟨c, by omega⟩ : Fin C) = ⟨jL + 3 * t + 1, by omega⟩ from Fin.ext hc0,
              show (⟨c + 1, by omega⟩ : Fin C) = ⟨jL + 3 * t + 2, by omega⟩ from Fin.ext hc1',
              colOfPack6_mid1 hC p d ht, colOfPack6_mid2 hC p d ht]; rfl
        · have hc0 : c = jL + 3 * t + 2 := by omega
          have hc1' : c + 1 = jL + 3 * (t + 1) := by omega
          rw [show (⟨c, by omega⟩ : Fin C) = ⟨jL + 3 * t + 2, by omega⟩ from Fin.ext hc0,
              show (⟨c + 1, by omega⟩ : Fin C) = ⟨jL + 3 * (t + 1), by omega⟩ from Fin.ext hc1',
              colOfPack6_mid2 hC p d ht, colOfPack6_const hC p d hd (by omega)]; rfl
      · rw [colOfPack6_right hC p d (by omega) (by omega), colOfPack6_right hC p d (by omega) (by omega)]
        dsimp only [revSub]
        rw [D4.sub4_inj]
        let jr := C - 2 - c
        have hjr2 : 2 ≤ jr := by dsimp [jr]; omega
        have hjr_lt : jr < jR := by dsimp [jr]; omega
        have hadR := hd.2.2.2.2.1.2.2.2 jr hjr_lt
        unfold adStepCond at hadR
        have ec0 : (⟨C - 1 - (c + 1), by omega⟩ : Fin (jR + 1)) = ⟨jr, by omega⟩ :=
          Fin.ext (by simp [jr]; omega)
        have ec1 : (⟨C - 1 - c, by omega⟩ : Fin (jR + 1)) = ⟨jr + 1, by omega⟩ :=
          Fin.ext (by simp [jr]; omega)
        rw [ec0, ec1]
        by_cases hjr2' : jr = 2
        · have hadR2 := hd.2.2.2.2.1.2.2.2 2 (by omega)
          unfold adStepCond at hadR2
          simp only [show ¬(1 = 0 ∨ 2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at hadR2
          rw [show (⟨jr, by omega⟩ : Fin (jR + 1)) = ⟨2, by omega⟩ from Fin.ext hjr2',
              show (⟨jr + 1, by omega⟩ : Fin (jR + 1)) = ⟨2 + 1, by omega⟩ from Fin.ext (by simp [hjr2'])]
          exact hadR2.2.symm
        · simp only [show ¬(1 = 0 ∨ jr = 0) by omega, show ¬(jr = 1) by omega, hjr2', ↓reduceIte] at hadR
          exact hadR.1.symm
  have hv_AD : Good_AD 6 C v := ⟨(goodR_6_iff_cols v).mpr ⟨hpair, htriple⟩, had2⟩
  refine ⟨hv_AD, ?_⟩
  obtain ⟨q, hq, _⟩ := hfdiff hv_AD
  have h2_dm : InDm 6 C 2 jL := ⟨by decide, by decide, by omega, by omega, by omega, by omega⟩
  have h3_dm : InDm 6 C 3 jL := ⟨by decide, by decide, by omega, by omega, by omega, by omega⟩
  have hcol0 : colsOfRect v ⟨jL, by omega⟩ = constCol (d.b 0) (d.b 1) := by
    rw [hcols]
    exact colOfPack6_const hC p d hd (Nat.zero_le _)
  have hfd2 : fDiag v (jL + 2) = (d.b 0).toNat := by
    rw [show jL + 2 = 2 + jL by omega, ← hdiam hv_AD h2_dm, ent_val v (by decide) (by omega)]
    have hc2 := congrFun hcol0 2
    simp only [colsOfRect, constCol] at hc2
    have h' := congrArg (fun x => x.toFin4.val) hc2
    simp only [D4.toFin4_ofFin4] at h'
    rwa [← D4_toNat_eq_toFin4] at h'
  have hfd3 : fDiag v (jL + 3) = (d.b 1).toNat := by
    rw [show jL + 3 = 3 + jL by omega, ← hdiam hv_AD h3_dm, ent_val v (by decide) (by omega)]
    have hc3 := congrFun hcol0 3
    simp only [colsOfRect, constCol] at hc3
    have h' := congrArg (fun x => x.toFin4.val) hc3
    simp only [D4.toFin4_ofFin4] at h'
    rwa [← D4_toNat_eq_toFin4] at h'
  have hne : fDiag v (jL + 2) ≠ fDiag v (jL + 2 + 1) := by
    rw [show jL + 2 + 1 = jL + 3 by omega, hfd2, hfd3]
    intro heq
    exact hd.1 0 (by omega) (D4_toNat_inj heq)
  have hmod : (jL + 2) % 3 = q.val := (hq (jL + 2) (by omega) (by omega)).1 hne
  have hqp : q = p := Fin.ext (by dsimp [jL, jL6] at hmod; omega)
  rwa [← hqp]

open Classical in
lemma card_phase_p {C : ℕ} (hC : 14 ≤ C) (p : Fin 3)
    (had1 : ∀ {v : Rect 6 C}, Good_AD 6 C v → ∀ {j : ℕ}, 1 ≤ j → j + 5 ≤ C → AD (ent v) 1 j)
    (had3 : ∀ {v : Rect 6 C}, Good_AD 6 C v → ∀ {j : ℕ}, 3 ≤ j → j + 3 ≤ C → AD (ent v) 3 j)
    (hdiam : ∀ {v : Rect 6 C}, Good_AD 6 C v → ∀ {i j : ℕ}, InDm 6 C i j → ent v i j = fDiag v (i + j))
    (hfdiff : ∀ {v : Rect 6 C}, Good_AD 6 C v → ∃! q : Fin 3, HasPhase v q) :
    Fintype.card { v : Rect 6 C // Good_AD 6 C v ∧ HasPhase v p } =
      4 * sumLeftEnd (dpAD_of (jL6 p)) * sumLeftEnd (dpAD_of (jR6 C p)) * 10 ^ (mSteps6 C p - 1) := by
  rw [← card_pack6 hC p]
  have hjL4 := jL6_ge4 p
  have hjL6 := jL6_le6 p
  have hjR4 := jR6_ge4 C p
  have hjR6 := jR6_le6 C p
  have hm1 := mSteps6_ge1 hC p
  have hmeq := mSteps6_eq hC p
  let E : { v : Rect 6 C // Good_AD 6 C v ∧ HasPhase v p } ≃ { d : Pack6Data C p // Pack6Ok p d } :=
    { toFun := fun ⟨v, hv, hp⟩ =>
        let res := rect6_phase_cols hC p v hv hp (hdiam hv)
        let b := bOfRect hC p v
        let k0 := colsOfRect v ⟨0, by omega⟩ 0
        let gL : Fin (jL6 p + 1) → Fin 6 → D4 :=
          fun j i => k0.sub4 (colsOfRect v ⟨j.val, by omega⟩ i)
        let xy : Fin (mSteps6 C p) → Fin 4 × Fin 4 :=
          fun t =>
            ((colsOfRect v ⟨jL6 p + 3 * t.val + 2, by have := jL6_col_lt hC p (Nat.le_of_lt t.isLt); omega⟩ 0).toFin4,
             (colsOfRect v ⟨jL6 p + 3 * t.val + 1, by have := jL6_col_lt hC p (Nat.le_of_lt t.isLt); omega⟩ 5).toFin4)
        let kR := colsOfRect v ⟨C - 1, by omega⟩ 5
        let gR : Fin (jR6 C p + 1) → Fin 6 → D4 :=
          fun j => revSub kR (colsOfRect v ⟨C - 1 - j.val, by omega⟩)
        have hgr := (goodR_6_iff_cols v).mp hv.1
        have had_conv : ∀ (r c : ℕ) (hr : r + 1 < 6) (hc : c + 1 < C),
            AD (ent v) r c ↔
              colsOfRect v ⟨c + 1, by omega⟩ ⟨r, by omega⟩ =
                colsOfRect v ⟨c, by omega⟩ ⟨r + 1, by omega⟩ := fun r c hr hc => by
          simp only [AD, ent_val _ (by omega : r + 1 < 6) (by omega : c < C),
            ent_val _ (by omega : r < 6) (by omega : c + 1 < C), colsOfRect]
          constructor
          · intro h; exact congrArg D4.ofFin4 (Fin.ext h.symm)
          · intro h
            have h' := congrArg D4.toFin4 h
            simp only [D4.toFin4_ofFin4] at h'
            exact congrArg Fin.val h'.symm
        have hgL_good : GoodCols6 1 (jL6 p) gL := by
          refine ⟨D4.sub4_self k0, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
          · dsimp only [gL]; rw [okPair6_sub4]; exact hgr.1 j (by omega)
          · dsimp only [gL]; rw [okTriple6_sub4]; exact hgr.2 j (by omega)
          · dsimp only [gL]; rw [adStepCond_sub4]
            unfold adStepCond
            by_cases hj0 : j = 0
            · simp [hj0]
            · by_cases hj1 : j = 1
              · subst hj1; simp only [show ¬(1 = 0 ∨ 1 = 0) by decide, ↓reduceIte]
                exact (had_conv 1 1 (by decide) (by omega)).mp (had1 hv (by decide) (by omega))
              · by_cases hj2 : j = 2
                · subst hj2; simp only [show ¬(1 = 0 ∨ 2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte]
                  exact ⟨(had_conv 1 2 (by decide) (by omega)).mp (had1 hv (by decide) (by omega)),
                         (had_conv 2 2 (by decide) (by omega)).mp (hv.2 2 2 (by decide) (by decide) (by decide) (by omega))⟩
                · simp only [hj0, hj1, hj2, ↓reduceIte]
                  exact ⟨(had_conv 2 j (by decide) (by omega)).mp (hv.2 2 j (by decide) (by decide) (by omega) (by omega)),
                         (had_conv 3 j (by decide) (by omega)).mp (had3 hv (by omega) (by omega))⟩
        have hgL_end : gL ⟨jL6 p, by omega⟩ = constCol (k0.sub4 (b 0)) (k0.sub4 (b 1)) := by
          ext i
          have hc0 := res.2.1 0 (Nat.zero_le _)
          have hidx0 : (⟨jL6 p + 3 * 0, by have := jL6_col_lt hC p (Nat.zero_le _); omega⟩ : Fin C) =
              ⟨jL6 p, by omega⟩ := Fin.ext (by simp)
          rw [hidx0] at hc0
          dsimp only [gL, b]; rw [hc0]
          dsimp only [constCol]; split_ifs <;> rfl
        have hgR_good : GoodCols6 1 (jR6 C p) gR := by
          refine ⟨D4.sub4_self kR, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
          · dsimp only [gR]; rw [okPair6_revSub]
            have hidx : (⟨C - 1 - j, by omega⟩ : Fin C) =
                ⟨(C - 1 - (j + 1)) + 1, by omega⟩ := Fin.ext (by simp; omega)
            rw [hidx]; exact hgr.1 (C - 1 - (j + 1)) (by omega)
          · dsimp only [gR]; rw [okTriple6_revSub]
            have hidx1 : (⟨C - 1 - (j + 1), by omega⟩ : Fin C) =
                ⟨(C - 1 - (j + 2)) + 1, by omega⟩ := Fin.ext (by simp; omega)
            have hidx2 : (⟨C - 1 - j, by omega⟩ : Fin C) =
                ⟨(C - 1 - (j + 2)) + 2, by omega⟩ := Fin.ext (by simp; omega)
            rw [hidx1, hidx2]; exact hgr.2 (C - 1 - (j + 2)) (by omega)
          · unfold adStepCond
            simp only [show ¬(1 = 0) by decide, false_or]
            have hrev_eq : ∀ (r c : ℕ) (hr : r + 1 < 6) (hc : c + 1 < jR6 C p + 1),
                (gR ⟨c + 1, by omega⟩ ⟨r, by omega⟩ = gR ⟨c, by omega⟩ ⟨r + 1, by omega⟩) ↔
                AD (ent v) (4 - r) (C - 2 - c) := fun r c hr hc => by
              dsimp only [gR, revSub]
              rw [D4.sub4_inj]
              have er0 : (⟨5 - r, by omega⟩ : Fin 6) = ⟨(4 - r) + 1, by omega⟩ := Fin.ext (by simp; omega)
              have er1 : (⟨5 - (r + 1), by omega⟩ : Fin 6) = ⟨4 - r, by omega⟩ := Fin.ext (by simp)
              have ec0 : (⟨C - 1 - (c + 1), by omega⟩ : Fin C) = ⟨C - 2 - c, by omega⟩ :=
                Fin.ext (by simp; omega)
              have ec1 : (⟨C - 1 - c, by omega⟩ : Fin C) = ⟨(C - 2 - c) + 1, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [er0, er1, ec0, ec1]
              exact eq_comm.trans (had_conv (4 - r) (C - 2 - c) (by omega) (by omega)).symm
            by_cases hj0 : j = 0
            · simp [hj0]
            · by_cases hj1 : j = 1
              · subst hj1; simp only [show ¬(1 = 0) by decide, ↓reduceIte]
                exact (hrev_eq 1 1 (by decide) (by omega)).mpr (had3 hv (by omega) (by omega))
              · by_cases hj2 : j = 2
                · subst hj2; simp only [↓reduceIte]
                  exact ⟨(hrev_eq 1 2 (by decide) (by omega)).mpr (had3 hv (by omega) (by omega)),
                         (hrev_eq 2 2 (by decide) (by omega)).mpr (hv.2 2 (C - 4) (by decide) (by decide) (by omega) (by omega))⟩
                · simp only [hj0, hj1, hj2, ↓reduceIte]
                  exact ⟨(hrev_eq 2 j (by decide) (by omega)).mpr (hv.2 2 (C - 2 - j) (by decide) (by decide) (by omega) (by omega)),
                         (hrev_eq 3 j (by decide) (by omega)).mpr (had1 hv (by omega) (by omega))⟩
        have hgR_end : gR ⟨jR6 C p, by omega⟩ =
            constCol (kR.sub4 (b ⟨mSteps6 C p + 1, by omega⟩)) (kR.sub4 (b ⟨mSteps6 C p, by omega⟩)) := by
          ext i
          have hcm := res.2.1 (mSteps6 C p) (le_refl _)
          have hidxm : (⟨jL6 p + 3 * mSteps6 C p, by have := jL6_col_lt hC p (le_refl _); omega⟩ : Fin C) =
              ⟨C - 1 - jR6 C p, by omega⟩ := Fin.ext hmeq
          rw [hidxm] at hcm
          dsimp only [gR, revSub, b]; rw [hcm]
          dsimp only [constCol]
          by_cases hi3 : i.val < 3
          · have h5 : ¬(5 - i.val < 3) := by omega
            simp [hi3, h5]
          · have h5 : 5 - i.val < 3 := by omega
            simp [hi3, h5]
        ⟨⟨b, k0, gL, xy, kR, gR⟩,
         res.1, hgL_good, hgL_end,
         fun t => ⟨(res.2.2.2.2 t.val t.isLt).1, (res.2.2.2.2 t.val t.isLt).2⟩,
         hgR_good, hgR_end⟩
      invFun := fun ⟨d, hd⟩ =>
        let res := pack6_goodAD hC p d hd hdiam hfdiff
        ⟨rectOfCols (colOfPack6 hC p d), res.1, res.2⟩
      left_inv := fun ⟨v, hv, hp⟩ => by
        apply Subtype.ext
        dsimp only
        conv_rhs => rw [← rectOfCols_colsOfRect v]
        congr 1
        funext j
        have res := rect6_phase_cols hC p v hv hp (hdiam hv)
        by_cases hjL : j.val ≤ jL6 p
        · rw [colOfPack6_left hC p _ hjL j.isLt]
          ext i; dsimp only; rw [D4.neg4_sub4]
        · by_cases hj' : jL6 p + 3 * mSteps6 C p ≤ j.val
          · rw [colOfPack6_right hC p _ hj' j.isLt]
            have hcol_eq : colsOfRect v ⟨C - 1 - (C - 1 - j.val), by omega⟩ =
                colsOfRect v j :=
              congrArg (colsOfRect v) (Fin.ext (by simp; omega))
            have hinv := revSub_inv (colsOfRect v ⟨C - 1, by omega⟩ 5)
              (colsOfRect v ⟨C - 1 - (C - 1 - j.val), by omega⟩)
            dsimp only
            rw [hinv, hcol_eq]
          · let t := (j.val - jL6 p) / 3
            let r := (j.val - jL6 p) % 3
            have ht : t < mSteps6 C p := by dsimp [t]; omega
            rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr0 | hr1 | hr2
            · have hj0 : j = ⟨jL6 p + 3 * t, by have := jL6_col_lt hC p (Nat.le_of_lt ht); omega⟩ :=
                Fin.ext (by dsimp [t, r] at *; omega)
              rw [congrArg (colOfPack6 hC p _) hj0, colOfPack6_const_mid hC p _ (by dsimp [t, r] at *; omega) ht]
              exact Eq.trans (res.2.1 t (Nat.le_of_lt ht)).symm (congrArg (colsOfRect v) hj0.symm)
            · have hj1 : j = ⟨jL6 p + 3 * t + 1, by have := jL6_col_lt hC p (Nat.le_of_lt ht); omega⟩ :=
                Fin.ext (by dsimp [t, r] at *; omega)
              rw [congrArg (colOfPack6 hC p _) hj1, colOfPack6_mid1 hC p _ ht]
              dsimp only; rw [D4.ofFin4_toFin4]
              exact Eq.trans (res.2.2.1 t ht).symm (congrArg (colsOfRect v) hj1.symm)
            · have hj2 : j = ⟨jL6 p + 3 * t + 2, by have := jL6_col_lt hC p (Nat.le_of_lt ht); omega⟩ :=
                Fin.ext (by dsimp [t, r] at *; omega)
              rw [congrArg (colOfPack6 hC p _) hj2, colOfPack6_mid2 hC p _ ht]
              dsimp only; rw [D4.ofFin4_toFin4]
              exact Eq.trans (res.2.2.2.1 t ht).symm (congrArg (colsOfRect v) hj2.symm)
      right_inv := fun ⟨⟨b, k0, gL, xy, kR, gR⟩, hd⟩ => by
        let d : Pack6Data C p := ⟨b, k0, gL, xy, kR, gR⟩
        have hcols : colsOfRect (rectOfCols (colOfPack6 hC p d)) = colOfPack6 hC p d :=
          colsOfRect_rectOfCols _
        apply Subtype.ext
        dsimp only
        rw [Pack6Data.mk.injEq]
        have hb_eq : bOfRect hC p (rectOfCols (colOfPack6 hC p d)) = b := by
          funext t
          dsimp only [bOfRect]; rw [hcols]
          by_cases htm : t.val ≤ mSteps6 C p
          · rw [dif_pos htm, colOfPack6_const hC p d hd htm]; simp [constCol]; rfl
          · rw [dif_neg htm, colOfPack6_const hC p d hd (le_refl _)]
            have hteq : t = ⟨mSteps6 C p + 1, by omega⟩ :=
              Fin.ext (by change t.val = mSteps6 C p + 1; omega)
            rw [hteq]; simp [constCol]; rfl
        have hk0_eq_col : colOfPack6 hC p d ⟨0, by omega⟩ 0 = k0 := by
          rw [colOfPack6_left hC p d (Nat.zero_le _) (by omega)]
          have hg0 : gL 0 0 = .d0 := hd.2.1.1
          change k0.neg4.sub4 (gL 0 0) = k0
          rw [hg0]; cases k0 <;> rfl
        have hkR_eq_col : colOfPack6 hC p d ⟨C - 1, by omega⟩ 5 = kR := by
          rw [colOfPack6_right hC p d (by omega) (by omega)]
          dsimp only [revSub]
          have hg0 : gR 0 0 = .d0 := hd.2.2.2.2.1.1
          change kR.neg4.sub4 (gR ⟨C - 1 - (C - 1), _⟩ ⟨5 - 5, _⟩) = kR
          have hidx0 : (⟨C - 1 - (C - 1), by omega⟩ : Fin (jR6 C p + 1)) = 0 := Fin.ext (by simp)
          have h5 : (⟨5 - 5, by omega⟩ : Fin 6) = 0 := rfl
          rw [hidx0, h5, hg0]; cases kR <;> rfl
        have hk0_eq : colsOfRect (rectOfCols (colOfPack6 hC p d)) ⟨0, by omega⟩ 0 = k0 := by
          rw [hcols]; exact hk0_eq_col
        have hkR_eq : colsOfRect (rectOfCols (colOfPack6 hC p d)) ⟨C - 1, by omega⟩ 5 = kR := by
          rw [hcols]; exact hkR_eq_col
        refine ⟨hb_eq, hk0_eq, ?_, ?_, hkR_eq, ?_⟩
        · funext j i
          rw [hcols, hk0_eq_col, colOfPack6_left hC p d (by omega) (by omega)]
          dsimp only
          rw [show (⟨j.val, by omega⟩ : Fin (jL6 p + 1)) = j from Fin.ext rfl, D4.sub4_neg4]
        · funext t
          rw [hcols]
          ext1
          · rw [colOfPack6_mid2 hC p d t.isLt]
            simp [midCol2, D4.toFin4_ofFin4]; rfl
          · rw [colOfPack6_mid1 hC p d t.isLt]
            simp [midCol1, D4.toFin4_ofFin4]; rfl
        · funext j
          rw [hcols, hkR_eq_col, colOfPack6_right hC p d (by omega) (by omega)]
          have hinv := revSub_inv' kR (gR j)
          have hidx : (⟨C - 1 - (C - 1 - j.val), by omega⟩ : Fin (jR6 C p + 1)) = j :=
            Fin.ext (by change C - 1 - (C - 1 - j.val) = j.val; omega)
          rw [hidx]; exact hinv }
  exact Fintype.card_congr E

open Classical in
lemma card_goodAD_6_ge14 {C : ℕ} (hC : 14 ≤ C)
    (had1 : ∀ {v : Rect 6 C}, Good_AD 6 C v → ∀ {j : ℕ}, 1 ≤ j → j + 5 ≤ C → AD (ent v) 1 j)
    (had3 : ∀ {v : Rect 6 C}, Good_AD 6 C v → ∀ {j : ℕ}, 3 ≤ j → j + 3 ≤ C → AD (ent v) 3 j)
    (hdiam : ∀ {v : Rect 6 C}, Good_AD 6 C v → ∀ {i j : ℕ}, InDm 6 C i j → ent v i j = fDiag v (i + j))
    (hfdiff : ∀ {v : Rect 6 C}, Good_AD 6 C v → ∃! q : Fin 3, HasPhase v q) :
    Fintype.card { v : Rect 6 C // Good_AD 6 C v } =
      ∑ p : Fin 3,
        4 * sumLeftEnd (dpAD_of (jL6 p)) * sumLeftEnd (dpAD_of (jR6 C p)) * 10 ^ (mSteps6 C p - 1) := by
  let E : { v : Rect 6 C // Good_AD 6 C v } ≃
      Σ p : Fin 3, { v : Rect 6 C // Good_AD 6 C v ∧ HasPhase v p } :=
    { toFun := fun ⟨v, hv⟩ =>
        ⟨Classical.choose (hfdiff hv).exists, ⟨v, hv, Classical.choose_spec (hfdiff hv).exists⟩⟩
      invFun := fun ⟨_, ⟨v, hv, _⟩⟩ => ⟨v, hv⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨p, ⟨v, hv, hp⟩⟩ => by
        have huniq : Classical.choose (hfdiff hv).exists = p :=
          (hfdiff hv).unique (Classical.choose_spec (hfdiff hv).exists) hp
        refine Sigma.ext huniq ?_
        subst huniq; rfl }
  rw [Fintype.card_congr E, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun p _ => card_phase_p hC p had1 had3 hdiam hfdiff

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma c6_eq : join6 dpNoAD_3 dpNoAD_3 = 118936 := by rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma c7_eq : join6 dpAD_4 dpAD_3 = 118244 := by rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma c8_eq : join6 dpAD_4 dpAD_4 = 356704 := by rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma c9_eq : join6 dpAD_5 dpAD_4 = 613192 := by rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma c10_eq : join6 dpAD_5 dpAD_5 = 1237664 := by rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma c11_eq : join6 dpAD_6 dpAD_5 = 3643264 := by rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma c12_eq : join6 dpAD_6 dpAD_6 = 6231952 := by rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma c13_eq : join6 dpAD_7 dpAD_6 = 12457632 := by rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma sumLeftEnd_dpAD_4_eq : sumLeftEnd dpAD_4 = 474 := by rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma sumLeftEnd_dpAD_5_eq : sumLeftEnd dpAD_5 = 2582 := by rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma sumLeftEnd_dpAD_6_eq : sumLeftEnd dpAD_6 = 2582 := by rfl

lemma sum_phase_r6_eval {C : ℕ} (hC : 14 ≤ C) :
    10 * (2 * ∑ p : Fin 3,
      4 * sumLeftEnd (dpAD_of (jL6 p)) * sumLeftEnd (dpAD_of (jR6 C p)) * 10 ^ (mSteps6 C p - 1)) =
      10 ^ (6 / 3 + C / 3 - 6) *
        (match C % 3 with | 0 => 124641664 | 1 => 249152672 | _ => 729156800) := by
  rw [Fin.sum_univ_three]
  have hL0 : jL6 0 = 4 := rfl
  have hL1 : jL6 1 = 5 := rfl
  have hL2 : jL6 2 = 6 := rfl
  have h4 : sumLeftEnd (dpAD_of 4) = 474 := sumLeftEnd_dpAD_4_eq
  have h5 : sumLeftEnd (dpAD_of 5) = 2582 := sumLeftEnd_dpAD_5_eq
  have h6 : sumLeftEnd (dpAD_of 6) = 2582 := sumLeftEnd_dpAD_6_eq
  rcases (by omega : C % 3 = 0 ∨ C % 3 = 1 ∨ C % 3 = 2) with hmod | hmod | hmod
  · have hq : 5 ≤ C / 3 := by omega
    have hR0 : jR6 C 0 = 4 := by dsimp [jR6]; omega
    have hR1 : jR6 C 1 = 6 := by dsimp [jR6]; omega
    have hR2 : jR6 C 2 = 5 := by dsimp [jR6]; omega
    have hm0 : mSteps6 C 0 - 1 = (C / 3 - 5) + 1 := by
      dsimp [mSteps6]; rw [hL0, hR0]; omega
    have hm1 : mSteps6 C 1 - 1 = C / 3 - 5 := by
      dsimp [mSteps6]; rw [hL1, hR1]; omega
    have hm2 : mSteps6 C 2 - 1 = C / 3 - 5 := by
      dsimp [mSteps6]; rw [hL2, hR2]; omega
    have hex : 6 / 3 + C / 3 - 6 = (C / 3 - 5) + 1 := by omega
    rw [hL0, hL1, hL2, hR0, hR1, hR2, h4, h5, h6, hmod, hm0, hm1, hm2, hex, pow_succ]
    simp only [mul_add, mul_assoc]; omega
  · have hq : 5 ≤ C / 3 := by omega
    have hR0 : jR6 C 0 = 5 := by dsimp [jR6]; omega
    have hR1 : jR6 C 1 = 4 := by dsimp [jR6]; omega
    have hR2 : jR6 C 2 = 6 := by dsimp [jR6]; omega
    have hm0 : mSteps6 C 0 - 1 = (C / 3 - 5) + 1 := by
      dsimp [mSteps6]; rw [hL0, hR0]; omega
    have hm1 : mSteps6 C 1 - 1 = (C / 3 - 5) + 1 := by
      dsimp [mSteps6]; rw [hL1, hR1]; omega
    have hm2 : mSteps6 C 2 - 1 = C / 3 - 5 := by
      dsimp [mSteps6]; rw [hL2, hR2]; omega
    have hex : 6 / 3 + C / 3 - 6 = (C / 3 - 5) + 1 := by omega
    rw [hL0, hL1, hL2, hR0, hR1, hR2, h4, h5, h6, hmod, hm0, hm1, hm2, hex, pow_succ]
    simp only [mul_add, mul_assoc]; omega
  · have hq : 4 ≤ C / 3 := by omega
    have hR0 : jR6 C 0 = 6 := by dsimp [jR6]; omega
    have hR1 : jR6 C 1 = 5 := by dsimp [jR6]; omega
    have hR2 : jR6 C 2 = 4 := by dsimp [jR6]; omega
    have hm0 : mSteps6 C 0 - 1 = C / 3 - 4 := by
      dsimp [mSteps6]; rw [hL0, hR0]; omega
    have hm1 : mSteps6 C 1 - 1 = C / 3 - 4 := by
      dsimp [mSteps6]; rw [hL1, hR1]; omega
    have hm2 : mSteps6 C 2 - 1 = C / 3 - 4 := by
      dsimp [mSteps6]; rw [hL2, hR2]; omega
    have hex : 6 / 3 + C / 3 - 6 = C / 3 - 4 := by omega
    rw [hL0, hL1, hL2, hR0, hR1, hR2, h4, h5, h6, hmod, hm0, hm1, hm2, hex]
    simp only [mul_add, mul_assoc]; omega

lemma sum_phase_r6_eval_ge15 {C : ℕ} (hC : 15 ≤ C) :
    2 * ∑ p : Fin 3,
      4 * sumLeftEnd (dpAD_of (jL6 p)) * sumLeftEnd (dpAD_of (jR6 C p)) * 10 ^ (mSteps6 C p - 1) =
      10 ^ (6 / 3 + C / 3 - 7) *
        (match C % 3 with | 0 => 124641664 | 1 => 249152672 | _ => 729156800) := by
  have h10 := sum_phase_r6_eval (by omega : 14 ≤ C)
  have hpow : 10 ^ (6 / 3 + C / 3 - 6) = 10 * 10 ^ (6 / 3 + C / 3 - 7) := by
    have : 6 / 3 + C / 3 - 6 = (6 / 3 + C / 3 - 7) + 1 := by omega
    rw [this, pow_succ']
  rw [hpow, mul_assoc] at h10
  exact Nat.mul_left_cancel (by decide : 0 < 10) h10


open Classical in
lemma card_goodAD_6_7
    (h1 : ∀ (v : Rect 6 7), Good_AD 6 7 v → ∀ j, 1 ≤ j → j + 5 ≤ 7 → AD (ent v) 1 j)
    (h3 : ∀ (v : Rect 6 7), Good_AD 6 7 v → ∀ j, 3 ≤ j → j + 3 ≤ 7 → AD (ent v) 3 j) :
    Fintype.card { v : Rect 6 7 // Good_AD 6 7 v } = 118244 := by
  rw [card_goodAD_6_split 4 3 (by omega) (by omega) dpAD_4 dpAD_3
    dpAD_4_card_eq.1 dpAD_4_card_eq.2 dpAD_3_card_eq.2 h1 h3, c7_eq]

open Classical in
lemma card_goodAD_6_8
    (h1 : ∀ (v : Rect 6 8), Good_AD 6 8 v → ∀ j, 1 ≤ j → j + 5 ≤ 8 → AD (ent v) 1 j)
    (h3 : ∀ (v : Rect 6 8), Good_AD 6 8 v → ∀ j, 3 ≤ j → j + 3 ≤ 8 → AD (ent v) 3 j) :
    Fintype.card { v : Rect 6 8 // Good_AD 6 8 v } = 356704 := by
  rw [card_goodAD_6_split 4 4 (by omega) (by omega) dpAD_4 dpAD_4
    dpAD_4_card_eq.1 dpAD_4_card_eq.2 dpAD_4_card_eq.2 h1 h3, c8_eq]

open Classical in
lemma card_goodAD_6_9
    (h1 : ∀ (v : Rect 6 9), Good_AD 6 9 v → ∀ j, 1 ≤ j → j + 5 ≤ 9 → AD (ent v) 1 j)
    (h3 : ∀ (v : Rect 6 9), Good_AD 6 9 v → ∀ j, 3 ≤ j → j + 3 ≤ 9 → AD (ent v) 3 j) :
    Fintype.card { v : Rect 6 9 // Good_AD 6 9 v } = 613192 := by
  rw [card_goodAD_6_split 5 4 (by omega) (by omega) dpAD_5 dpAD_4
    dpAD_5_card_eq.1 dpAD_5_card_eq.2 dpAD_4_card_eq.2 h1 h3, c9_eq]

open Classical in
lemma card_goodAD_6_10
    (h1 : ∀ (v : Rect 6 10), Good_AD 6 10 v → ∀ j, 1 ≤ j → j + 5 ≤ 10 → AD (ent v) 1 j)
    (h3 : ∀ (v : Rect 6 10), Good_AD 6 10 v → ∀ j, 3 ≤ j → j + 3 ≤ 10 → AD (ent v) 3 j) :
    Fintype.card { v : Rect 6 10 // Good_AD 6 10 v } = 1237664 := by
  rw [card_goodAD_6_split 5 5 (by omega) (by omega) dpAD_5 dpAD_5
    dpAD_5_card_eq.1 dpAD_5_card_eq.2 dpAD_5_card_eq.2 h1 h3, c10_eq]

open Classical in
lemma card_goodAD_6_11
    (h1 : ∀ (v : Rect 6 11), Good_AD 6 11 v → ∀ j, 1 ≤ j → j + 5 ≤ 11 → AD (ent v) 1 j)
    (h3 : ∀ (v : Rect 6 11), Good_AD 6 11 v → ∀ j, 3 ≤ j → j + 3 ≤ 11 → AD (ent v) 3 j) :
    Fintype.card { v : Rect 6 11 // Good_AD 6 11 v } = 3643264 := by
  rw [card_goodAD_6_split 6 5 (by omega) (by omega) dpAD_6 dpAD_5
    dpAD_6_card_eq.1 dpAD_6_card_eq.2 dpAD_5_card_eq.2 h1 h3, c11_eq]

open Classical in
lemma card_goodAD_6_12
    (h1 : ∀ (v : Rect 6 12), Good_AD 6 12 v → ∀ j, 1 ≤ j → j + 5 ≤ 12 → AD (ent v) 1 j)
    (h3 : ∀ (v : Rect 6 12), Good_AD 6 12 v → ∀ j, 3 ≤ j → j + 3 ≤ 12 → AD (ent v) 3 j) :
    Fintype.card { v : Rect 6 12 // Good_AD 6 12 v } = 6231952 := by
  rw [card_goodAD_6_split 6 6 (by omega) (by omega) dpAD_6 dpAD_6
    dpAD_6_card_eq.1 dpAD_6_card_eq.2 dpAD_6_card_eq.2 h1 h3, c12_eq]

open Classical in
lemma card_goodAD_6_13
    (h1 : ∀ (v : Rect 6 13), Good_AD 6 13 v → ∀ j, 1 ≤ j → j + 5 ≤ 13 → AD (ent v) 1 j)
    (h3 : ∀ (v : Rect 6 13), Good_AD 6 13 v → ∀ j, 3 ≤ j → j + 3 ≤ 13 → AD (ent v) 3 j) :
    Fintype.card { v : Rect 6 13 // Good_AD 6 13 v } = 12457632 := by
  rw [card_goodAD_6_split 7 6 (by omega) (by omega) dpAD_7 dpAD_6
    dpAD_7_card_eq.1 dpAD_7_card_eq.2 dpAD_6_card_eq.2 h1 h3, c13_eq]

end R6DP

section
open Classical

lemma T_R6_C6 : T 6 6 = 118936 := by
  rw [T_eq_card_goodR, R6DP.card_goodR_6_6, R6DP.c6_eq]

lemma T_R6_C7 : T 6 7 = 2 * 118244 := by
  rw [T_eq_two_F_AD (by omega) (by omega), F_AD_rect,
    R6DP.card_goodAD_6_7
      (fun v hv j hj1 hj2 => AD_row1 (by omega) (by omega) hv hj1 hj2)
      (fun v hv j hj1 hj2 => by simpa using AD_row_R3 (by omega) (by omega) hv hj1 hj2)]

lemma T_R6_C8 : T 6 8 = 2 * 356704 := by
  rw [T_eq_two_F_AD (by omega) (by omega), F_AD_rect,
    R6DP.card_goodAD_6_8
      (fun v hv j hj1 hj2 => AD_row1 (by omega) (by omega) hv hj1 hj2)
      (fun v hv j hj1 hj2 => by simpa using AD_row_R3 (by omega) (by omega) hv hj1 hj2)]

lemma T_R6_C9 : T 6 9 = 2 * 613192 := by
  rw [T_eq_two_F_AD (by omega) (by omega), F_AD_rect,
    R6DP.card_goodAD_6_9
      (fun v hv j hj1 hj2 => AD_row1 (by omega) (by omega) hv hj1 hj2)
      (fun v hv j hj1 hj2 => by simpa using AD_row_R3 (by omega) (by omega) hv hj1 hj2)]

lemma T_R6_C10 : T 6 10 = 2 * 1237664 := by
  rw [T_eq_two_F_AD (by omega) (by omega), F_AD_rect,
    R6DP.card_goodAD_6_10
      (fun v hv j hj1 hj2 => AD_row1 (by omega) (by omega) hv hj1 hj2)
      (fun v hv j hj1 hj2 => by simpa using AD_row_R3 (by omega) (by omega) hv hj1 hj2)]

lemma T_R6_C11 : T 6 11 = 2 * 3643264 := by
  rw [T_eq_two_F_AD (by omega) (by omega), F_AD_rect,
    R6DP.card_goodAD_6_11
      (fun v hv j hj1 hj2 => AD_row1 (by omega) (by omega) hv hj1 hj2)
      (fun v hv j hj1 hj2 => by simpa using AD_row_R3 (by omega) (by omega) hv hj1 hj2)]

lemma T_R6_C12 : T 6 12 = 2 * 6231952 := by
  rw [T_eq_two_F_AD (by omega) (by omega), F_AD_rect,
    R6DP.card_goodAD_6_12
      (fun v hv j hj1 hj2 => AD_row1 (by omega) (by omega) hv hj1 hj2)
      (fun v hv j hj1 hj2 => by simpa using AD_row_R3 (by omega) (by omega) hv hj1 hj2)]

lemma T_R6_C13 : T 6 13 = 2 * 12457632 := by
  rw [T_eq_two_F_AD (by omega) (by omega), F_AD_rect,
    R6DP.card_goodAD_6_13
      (fun v hv j hj1 hj2 => AD_row1 (by omega) (by omega) hv hj1 hj2)
      (fun v hv j hj1 hj2 => by simpa using AD_row_R3 (by omega) (by omega) hv hj1 hj2)]

lemma T_R6_ge14_mul10 {C : ℕ} (hC : 14 ≤ C) :
    10 * T 6 C = 10 ^ (6 / 3 + C / 3 - 6) * K2 (6 % 3) (C % 3) := by
  rw [T_eq_two_F_AD (by omega) (by omega), F_AD_rect]
  rw [R6DP.card_goodAD_6_ge14 hC
    (fun hv j hj1 hj2 => AD_row1 (by omega) (by omega) hv hj1 hj2)
    (fun hv j hj1 hj2 => by simpa using AD_row_R3 (by omega) (by omega) hv hj1 hj2)
    (fun hv i j hij => diamond_diag (by omega) (by omega) (by omega) hv hij)
    (fun hv => fDiag_period3_diff (by omega) (by omega) (by omega) hv)]
  rw [R6DP.sum_phase_r6_eval hC]
  have h6 : 6 % 3 = 0 := rfl
  rw [h6]
  rcases (by omega : C % 3 = 0 ∨ C % 3 = 1 ∨ C % 3 = 2) with hmod | hmod | hmod
  · rw [hmod]; exact congrArg _ (by rfl)
  · rw [hmod]; exact congrArg _ (by rfl)
  · rw [hmod]; exact congrArg _ (by rfl)

lemma T_R6_ge15 {C : ℕ} (hC : 15 ≤ C) :
    T 6 C = 10 ^ (6 / 3 + C / 3 - 7) * K2 (6 % 3) (C % 3) := by
  have h10 := T_R6_ge14_mul10 (by omega : 14 ≤ C)
  have hex : 6 / 3 + C / 3 - 6 = (6 / 3 + C / 3 - 7) + 1 := by omega
  rw [hex, pow_succ', mul_assoc] at h10
  exact Nat.mul_left_cancel (by decide : 0 < 10) h10

lemma T_R6_C14 : T 6 14 = 72915680 := by
  have h10 := T_R6_ge14_mul10 (C := 14) (by omega)
  have hK : K2 (6 % 3) (14 % 3) = 729156800 := rfl
  have hex : 6 / 3 + 14 / 3 - 6 = 0 := rfl
  rw [hK, hex, pow_zero, one_mul] at h10
  omega

lemma diff10_R6 : (T 6 16 : ℤ) - 10 * T 6 13 = 32 * (w' (6 - 5) : ℤ) ^ 2 := by
  have h16 : T 6 16 = 249152672 := by
    rw [T_R6_ge15 (C := 16) (by omega)]
    have hK : K2 (6 % 3) (16 % 3) = 249152672 := rfl
    have hex : 6 / 3 + 16 / 3 - 7 = 0 := rfl
    rw [hK, hex, pow_zero, one_mul]
  have h13 : T 6 13 = 2 * 12457632 := T_R6_C13
  have hw1 : w' (6 - 5) = 1 := rfl
  rw [h16, h13, hw1]
  norm_num

lemma diff_pos_6_to_10_R6 {s : ℕ} (hs1 : 6 ≤ s) (hs2 : s ≤ 10) :
    0 < (T 6 (6 + s) : ℤ) - 10 * T 6 (6 + s - 3) := by
  have hs3 : 6 + s - 3 = 6 + (s - 3) := by omega
  rw [hs3]
  interval_cases s
  · rw [T_R6_C12, T_R6_C9]; norm_num
  · rw [T_R6_C13, T_R6_C10]; norm_num
  · rw [T_R6_C14, T_R6_C11]; norm_num
  · have h15 : T 6 15 = 124641664 := by
      rw [T_R6_ge15 (C := 15) (by omega)]
      have hK : K2 (6 % 3) (15 % 3) = 124641664 := rfl
      have hex : 6 / 3 + 15 / 3 - 7 = 0 := rfl
      rw [hK, hex, pow_zero, one_mul]
    rw [h15, T_R6_C12]; norm_num
  · rw [show 6 + 10 = 16 from rfl, show 6 + (10 - 3) = 13 from rfl, diff10_R6]
    have hp : (0 : ℤ) < w' (6 - 5) := Int.natCast_pos.mpr (w'_pos _)
    positivity

/-- Unified `R ≥ 6, C ≥ R + 8` closed form (multiplied by `10` to avoid division for `(R,C)=(6,14)`). -/
theorem closed_form_ge6_mul10 {R C : ℕ} (hR : 6 ≤ R) (hC : R + 8 ≤ C) :
    10 * T R C = 10 ^ (R / 3 + C / 3 - 6) * K2 (R % 3) (C % 3) := by
  by_cases hR6 : R = 6
  · subst hR6; exact T_R6_ge14_mul10 (by omega)
  · exact T_ge7_ge_R8_mul10 (by omega) hC

/-- Unified `R ≥ 6, C ≥ R + 8` exact closed form whenever `7 ≤ R / 3 + C / 3` (all `(R,C) ≠ (6,14)`). -/
theorem closed_form_ge6 {R C : ℕ} (hR : 6 ≤ R) (hC : R + 8 ≤ C) (h7 : 7 ≤ R / 3 + C / 3) :
    T R C = 10 ^ (R / 3 + C / 3 - 7) * K2 (R % 3) (C % 3) := by
  have h10 := closed_form_ge6_mul10 hR hC
  have hex : R / 3 + C / 3 - 6 = (R / 3 + C / 3 - 7) + 1 := by omega
  rw [hex, pow_succ', mul_assoc] at h10
  exact Nat.mul_left_cancel (by decide : 0 < 10) h10

/-- Exact `T(R, C) = 10 * T(R, C - 3)` recurrence for ALL `R ≥ 6` and `C ≥ R + 11`. -/
theorem recurrence_ge6 {R C : ℕ} (hR : 6 ≤ R) (hC : R + 11 ≤ C) :
    T R C = 10 * T R (C - 3) := by
  have h1 := closed_form_ge6_mul10 hR (by omega : R + 8 ≤ C)
  have h2 := closed_form_ge6_mul10 hR (by omega : R + 8 ≤ C - 3)
  have hdiv : C / 3 = (C - 3) / 3 + 1 := by omega
  have hmod : (C - 3) % 3 = C % 3 := by omega
  have hex : R / 3 + C / 3 - 6 = (R / 3 + (C - 3) / 3 - 6) + 1 := by omega
  rw [hex, pow_succ', mul_assoc, ← hmod, ← h2] at h1
  exact Nat.mul_left_cancel (by decide : 0 < 10) h1

lemma K2_symm {rR rC : ℕ} (hrR : rR < 3) (hrC : rC < 3) : K2 rR rC = K2 rC rR := by
  interval_cases rR <;> interval_cases rC <;> rfl

/-- Symmetric `K2` cross-row equalities in the `R ≥ 6, C ≥ R + 8` regime. -/
theorem cross_row_equalities :
    T 6 19 = T 7 18 ∧ T 7 20 = T 8 19 ∧ T 6 20 = T 8 18 ∧ T 8 21 = 100 * T 6 17 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [closed_form_ge6 (by omega) (by omega) (by omega),
        closed_form_ge6 (by omega) (by omega) (by omega)]
    decide
  · rw [closed_form_ge6 (by omega) (by omega) (by omega),
        closed_form_ge6 (by omega) (by omega) (by omega)]
    decide
  · rw [closed_form_ge6 (by omega) (by omega) (by omega),
        closed_form_ge6 (by omega) (by omega) (by omega)]
    decide
  · rw [closed_form_ge6 (by omega) (by omega) (by omega),
        closed_form_ge6 (by omega) (by omega) (by omega)]
    decide

/-- Sharpness at the exact threshold `C = R + 10` for ALL `R ≥ 6`. -/
theorem sharpness_diff10_ge6 {R : ℕ} (hR : 6 ≤ R) :
    (T R (R + 10) : ℤ) - 10 * T R (R + 7) = 32 * (w' (R - 5) : ℤ) ^ 2 := by
  by_cases hR6 : R = 6
  · subst hR6; exact diff10_R6
  · exact diff10_ge7 (by omega)

/-- Strict positivity of `T(R, R + s) - 10 * T(R, R + s - 3)` for ALL `R ≥ 6` and `6 ≤ s ≤ 10`. -/
theorem diff_pos_6_to_10_ge6 {R s : ℕ} (hR : 6 ≤ R) (hs1 : 6 ≤ s) (hs2 : s ≤ 10) :
    0 < (T R (R + s) : ℤ) - 10 * T R (R + s - 3) := by
  by_cases hR6 : R = 6
  · subst hR6; exact diff_pos_6_to_10_R6 hs1 hs2
  · exact diff_pos_6_to_10_ge7 (by omega) hs1 hs2

/-- Symmetric `C < R` (`C ≥ 6, R ≥ C + 8`) closed form via `T_symm` and `K2_symm`. -/
theorem closed_form_col_ge6_mul10 {R C : ℕ} (hC : 6 ≤ C) (hR : C + 8 ≤ R) :
    10 * T R C = 10 ^ (R / 3 + C / 3 - 6) * K2 (R % 3) (C % 3) := by
  rw [T_symm, closed_form_ge6_mul10 hC hR, Nat.add_comm (C / 3) (R / 3),
      K2_symm (Nat.mod_lt C (by decide)) (Nat.mod_lt R (by decide))]

/-- Symmetric `C < R` (`C ≥ 6, R ≥ C + 11`) column recurrence `T(R, C) = 10 * T(R - 3, C)`. -/
theorem recurrence_col_ge6 {R C : ℕ} (hC : 6 ≤ C) (hR : C + 11 ≤ R) :
    T R C = 10 * T (R - 3) C := by
  rw [T_symm R C, recurrence_ge6 hC hR, T_symm (R - 3) C]

/-- Symmetric `C < R` small-gap closed form for `7 ≤ C`, `0 ≤ s ≤ 7`. -/
theorem closed_form_col_ge7_le7 {C s : ℕ} (hC : 7 ≤ C) (hs : s ≤ 7) :
    T (C + s) C = 2 * (A_coeff s * alpha_val C s + B_coeff s * beta_val C s) := by
  rw [T_symm, T_ge7_le7 hC hs]

end


/-! ## Section 5: Exact Obstructions for `1 ≤ R ≤ 5` (Non-Existence of `T(R, C) = 10 * T(R, C - 3)`) -/

namespace ObstructionLe5



def colGet (code r : ℕ) : ℕ := (code / (4 ^ r)) % 4

def okPairN (R a b : ℕ) : Bool :=
  (List.range (R - 2)).all fun r =>
    ups6 (colGet a r) (colGet b r) (colGet b (r+1)) (colGet b (r+2)) (colGet a (r+2)) (colGet a (r+1))

def okTripleN (R a b c : ℕ) : Bool :=
  (List.range (R - 1)).all fun r =>
    ups6 (colGet a r) (colGet b r) (colGet c r) (colGet c (r+1)) (colGet b (r+1)) (colGet a (r+1))

def shiftCode (R c k : ℕ) : ℕ :=
  (List.range R).foldl (fun acc r => acc + ((colGet c r + k) % 4) * (4 ^ r)) 0

def getNth {α : Type} (d : α) : ℕ → List α → α
  | 0, x :: _ => x
  | n + 1, _ :: xs => getNth d n xs
  | _, [] => d

def stepMat (adj : List (List Nat)) (v : List Nat) : List Nat :=
  adj.map fun nbrs => nbrs.foldl (fun acc j => acc + getNth 0 j v) 0

def allPairs {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | a :: as, b :: bs => f a b && allPairs f as bs
  | [], [] => true
  | _, _ => false

def checkStep3 (R boost base : ℕ) (states : List (Nat × Nat)) (adj : List (List Nat)) (w : List Nat) : Bool :=
  let v1 := stepMat adj w
  let v2 := stepMat adj v1
  let v3 := stepMat adj v2
  let bound := 4 ^ R
  let n := states.length
  let okS := allPairs (fun (a, b) nbrs =>
    a < bound && b < bound && okPairN R a b &&
    (nbrs.map (fun j => (getNth (0, 0) j states).2)).Nodup &&
    nbrs.all fun j =>
      j < n &&
      let (a2, b2) := getNth (0, 0) j states
      let k := colGet b 0
      a2 == shiftCode R b ((4 - k) % 4) &&
      okTripleN R a b (shiftCode R b2 k)) states adj
  let okW := allPairs (fun x y => base * x >= boost * y) v3 w
  okS && okW && (getNth 0 0 w > 0) && states.length == adj.length && states.length == w.length

def st2 : List (Nat × Nat) := [(0, 0), (0, 4), (0, 8), (0, 12), (0, 1), (0, 5), (0, 2), (0, 6), (0, 10), (0, 3), (0, 7), (0, 11), (0, 15), (4, 0), (4, 4), (4, 8), (4, 12), (4, 5), (4, 6), (4, 10), (4, 7), (4, 11), (4, 15), (8, 0), (8, 8), (8, 12), (8, 10), (8, 11), (8, 15), (12, 0), (12, 12), (12, 15)]
def adj2 : List (List Nat) := [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [23, 24, 25, 26, 27, 28], [29, 30, 31], [31, 30, 29], [0], [26, 27, 28, 24, 25, 23], [31, 30, 29], [0], [17, 18, 19, 20, 21, 22, 14, 15, 16, 13], [26, 27, 28, 24, 25, 23], [31, 30, 29], [0], [0], [13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [23, 24, 25, 26, 27, 28], [29, 30, 31], [0], [31, 30, 29], [0], [26, 27, 28, 24, 25, 23], [31, 30, 29], [0], [0], [23, 24, 25, 26, 27, 28], [29, 30, 31], [0], [31, 30, 29], [0], [0], [29, 30, 31], [0]]
def w2 : List Nat := [100, 74, 36, 17, 17, 25, 36, 17, 25, 74, 36, 17, 25, 25, 74, 36, 17, 25, 17, 25, 36, 17, 25, 25, 36, 17, 25, 17, 25, 25, 17, 25]
def st3 : List (Nat × Nat) := [(0, 16), (0, 32), (0, 48), (0, 20), (0, 40), (0, 60), (0, 1), (0, 5), (0, 2), (0, 22), (0, 10), (0, 26), (0, 3), (0, 23), (0, 43), (0, 15), (0, 31), (0, 47), (16, 0), (16, 16), (16, 32), (16, 48), (16, 20), (16, 40), (16, 60), (16, 22), (16, 26), (16, 23), (16, 43), (16, 31), (16, 47), (32, 0), (32, 32), (32, 48), (32, 40), (32, 60), (32, 43), (32, 47), (48, 0), (48, 48), (48, 60), (20, 16), (20, 32), (20, 48), (20, 20), (20, 40), (20, 60), (20, 21), (20, 22), (20, 26), (20, 23), (20, 43), (20, 31), (20, 47), (36, 32), (36, 48), (36, 40), (36, 60), (36, 43), (36, 47), (52, 48), (52, 60), (40, 32), (40, 48), (40, 40), (40, 60), (40, 42), (40, 43), (40, 47), (56, 48), (56, 60), (60, 48), (60, 60), (60, 63)]
def adj3 : List (List Nat) := [[22, 23, 24, 25, 26, 27, 28, 29, 30], [34, 35, 36, 37], [40], [44, 47, 48, 50], [64, 66, 67], [72, 73], [71], [39, 38], [68, 65, 62, 63], [73, 72], [32, 33, 31], [39, 38], [49, 51, 52, 53, 45, 46, 41, 42, 43], [66, 67, 64], [73, 72], [19, 20, 21, 18], [32, 33, 31], [39, 38], [6, 8, 12], [22, 23, 24, 25, 26, 27, 28, 29, 30], [34, 35, 36, 37], [40], [44, 47, 48, 50], [64, 66, 67], [72, 73], [73, 72], [39, 38], [66, 67, 64], [73, 72], [32, 33, 31], [39, 38], [6, 8, 12], [34, 35, 36, 37], [40], [64, 66, 67], [72, 73], [73, 72], [39, 38], [6, 8, 12], [40], [72, 73], [18, 19, 20, 21], [31, 32, 33], [38, 39], [41, 42, 43, 45, 46, 49, 51, 52, 53], [64, 66, 67], [72, 73], [2, 0, 1], [71], [39, 38], [68, 65, 62, 63], [73, 72], [32, 33, 31], [39, 38], [31, 32, 33], [38, 39], [64, 66, 67], [72, 73], [73, 72], [39, 38], [38, 39], [72, 73], [31, 32, 33], [38, 39], [62, 63, 65, 68], [72, 73], [1, 2, 0], [71], [39, 38], [38, 39], [72, 73], [38, 39], [71], [0, 1, 2]]
def w3 : List Nat := [100, 35, 8, 70, 34, 21, 8, 21, 35, 21, 34, 21, 100, 34, 21, 70, 34, 21, 51, 100, 35, 8, 70, 34, 21, 21, 21, 34, 21, 34, 21, 51, 35, 8, 34, 21, 21, 21, 51, 8, 21, 70, 34, 21, 100, 34, 21, 51, 8, 21, 35, 21, 34, 21, 34, 21, 34, 21, 21, 21, 21, 21, 34, 21, 35, 21, 51, 8, 21, 21, 21, 21, 8, 51]
def st4 : List (Nat × Nat) := [(0, 80), (0, 160), (0, 240), (0, 20), (0, 40), (0, 104), (0, 60), (0, 124), (0, 188), (0, 5), (0, 22), (0, 10), (0, 67), (0, 23), (0, 43), (0, 107), (0, 15), (0, 95), (64, 80), (64, 160), (64, 240), (64, 104), (64, 124), (64, 188), (64, 1), (64, 2), (64, 3), (64, 67), (64, 107), (64, 95), (128, 160), (128, 240), (128, 188), (128, 1), (128, 2), (128, 3), (192, 240), (192, 1), (192, 2), (192, 3), (80, 64), (80, 128), (80, 192), (80, 80), (80, 160), (80, 240), (80, 84), (80, 104), (80, 124), (80, 188), (80, 86), (80, 90), (80, 87), (80, 107), (80, 95), (144, 128), (144, 192), (144, 160), (144, 240), (144, 188), (208, 192), (208, 240), (160, 128), (160, 192), (160, 160), (160, 240), (160, 168), (160, 188), (160, 171), (160, 175), (224, 192), (224, 240), (240, 192), (240, 252), (20, 84), (20, 21), (20, 86), (20, 87), (84, 80), (84, 160), (84, 148), (84, 104), (84, 124), (84, 188), (84, 21), (84, 149), (84, 213), (84, 90), (84, 107), (84, 95), (148, 160), (148, 84), (148, 148), (148, 188), (148, 21), (148, 149), (148, 213), (148, 86), (148, 87), (212, 84), (212, 21), (212, 213), (212, 86), (212, 87), (164, 160), (164, 168), (164, 188), (164, 171), (164, 175), (244, 240), (244, 252), (40, 168), (40, 42), (40, 106), (40, 171), (104, 168), (104, 106), (104, 171), (168, 160), (168, 188), (168, 42), (168, 106), (168, 234), (168, 175), (232, 168), (232, 42), (232, 106), (232, 234), (232, 171), (248, 240), (248, 252), (60, 252), (60, 63), (60, 127), (60, 191), (124, 252), (124, 127), (124, 191), (188, 252), (188, 191), (252, 240), (252, 63), (252, 127), (252, 191)]
def adj4 : List (List Nat) := [[46, 50, 51, 52, 54], [66, 68, 69], [73], [74, 75, 76, 77], [111, 112, 113, 114], [115, 116, 117], [131, 132, 133, 134], [135, 136, 137], [138, 139], [72], [139, 138], [65, 62, 63], [93, 90], [116, 117, 115], [136, 137, 135], [139, 138], [44, 45, 40, 41, 42], [64], [46, 50, 51, 52, 54], [66, 68, 69], [73], [115, 116, 117], [135, 136, 137], [138, 139], [140], [123, 118], [87, 89, 78], [93, 90], [139, 138], [64], [66, 68, 69], [73], [138, 139], [140], [123, 118], [87, 89, 78], [73], [140], [123, 118], [87, 89, 78], [24, 25, 26, 27], [33, 34, 35], [37, 38, 39], [47, 48, 49, 53], [66, 68, 69], [73], [80, 84, 85, 86], [115, 116, 117], [135, 136, 137], [138, 139], [143, 141, 142], [72], [121, 122, 120], [139, 138], [65, 62, 63], [33, 34, 35], [37, 38, 39], [66, 68, 69], [73], [138, 139], [37, 38, 39], [73], [33, 34, 35], [37, 38, 39], [67], [73], [120, 121, 122], [138, 139], [142, 143, 141], [72], [37, 38, 39], [73], [37, 38, 39], [141, 142, 143], [78, 87, 89], [36], [140], [123, 118], [40, 41, 42, 44, 45], [64], [90, 93], [115, 116, 117], [135, 136, 137], [138, 139], [36], [20, 18, 19], [31, 30], [72], [139, 138], [65, 62, 63], [64], [78, 87, 89], [90, 93], [138, 139], [36], [20, 18, 19], [31, 30], [140], [123, 118], [78, 87, 89], [36], [31, 30], [140], [123, 118], [62, 63, 65], [120, 121, 122], [138, 139], [142, 143, 141], [72], [72], [141, 142, 143], [118, 123], [30, 31], [36], [140], [118, 123], [36], [140], [62, 63, 65], [138, 139], [30, 31], [36], [19, 20, 18], [72], [118, 123], [30, 31], [36], [19, 20, 18], [140], [72], [141, 142, 143], [140], [18, 19, 20], [30, 31], [36], [140], [30, 31], [36], [140], [36], [72], [18, 19, 20], [30, 31], [36]]
def w4 : List Nat := [1000, 538, 221, 553, 366, 225, 553, 225, 83, 221, 83, 538, 42, 225, 225, 83, 1000, 15, 1000, 538, 221, 225, 225, 83, 96, 328, 760, 42, 83, 15, 538, 221, 83, 96, 328, 760, 221, 96, 328, 760, 530, 512, 512, 266, 538, 221, 530, 225, 225, 83, 512, 221, 512, 83, 538, 512, 512, 538, 221, 83, 512, 221, 512, 512, 36, 221, 512, 83, 512, 221, 512, 221, 512, 512, 760, 96, 96, 328, 1000, 15, 42, 225, 225, 83, 96, 760, 328, 221, 83, 538, 15, 760, 42, 83, 96, 760, 328, 96, 328, 760, 96, 328, 96, 328, 538, 512, 83, 512, 221, 221, 512, 328, 328, 96, 96, 328, 96, 96, 538, 83, 328, 96, 760, 221, 328, 328, 96, 760, 96, 221, 512, 96, 760, 328, 96, 96, 328, 96, 96, 96, 221, 760, 328, 96]
def st5 : List (Nat × Nat) := [(0, 80), (0, 160), (0, 416), (0, 240), (0, 496), (0, 752), (0, 20), (0, 40), (0, 60), (0, 380), (0, 22), (0, 323), (0, 23), (0, 43), (0, 271), (0, 95), (256, 416), (256, 496), (256, 752), (256, 380), (256, 5), (256, 10), (256, 323), (256, 15), (256, 271), (512, 752), (512, 5), (512, 10), (512, 15), (768, 5), (768, 10), (768, 15), (320, 336), (320, 416), (320, 496), (320, 752), (320, 360), (320, 380), (320, 257), (320, 513), (320, 769), (320, 258), (320, 514), (320, 770), (320, 259), (320, 515), (320, 771), (320, 363), (576, 752), (576, 513), (576, 769), (576, 514), (576, 770), (576, 515), (576, 771), (832, 769), (832, 770), (832, 771), (640, 672), (640, 752), (640, 700), (640, 513), (640, 769), (640, 514), (640, 770), (640, 515), (640, 771), (896, 769), (896, 770), (896, 771), (960, 1008), (960, 769), (960, 770), (960, 771), (80, 336), (80, 84), (80, 86), (80, 346), (80, 87), (80, 351), (336, 320), (336, 416), (336, 496), (336, 752), (336, 84), (336, 596), (336, 852), (336, 360), (336, 380), (336, 86), (336, 598), (336, 854), (336, 87), (336, 599), (336, 855), (336, 363), (592, 336), (592, 752), (592, 84), (592, 596), (592, 852), (592, 86), (592, 598), (592, 854), (592, 346), (592, 87), (592, 599), (592, 855), (592, 351), (848, 336), (848, 84), (848, 852), (848, 86), (848, 854), (848, 346), (848, 87), (848, 855), (848, 351), (656, 640), (656, 672), (656, 752), (656, 700), (976, 960), (976, 1008), (160, 672), (160, 168), (160, 424), (160, 171), (160, 427), (160, 687), (416, 672), (416, 424), (416, 427), (416, 687), (672, 640), (672, 752), (672, 168), (672, 424), (672, 936), (672, 700), (672, 171), (672, 427), (672, 939), (928, 672), (928, 168), (928, 424), (928, 936), (928, 171), (928, 427), (928, 939), (928, 687), (992, 960), (992, 1008), (240, 252), (240, 508), (240, 764), (496, 508), (496, 764), (752, 764), (1008, 960), (1008, 252), (1008, 508), (1008, 764), (20, 84), (20, 86), (20, 87), (84, 336), (84, 21), (84, 346), (84, 351), (340, 592), (340, 416), (340, 660), (340, 360), (340, 380), (340, 21), (340, 661), (340, 981), (340, 363), (596, 336), (596, 592), (596, 660), (596, 21), (596, 661), (596, 981), (596, 346), (596, 351), (852, 336), (852, 21), (852, 981), (852, 346), (852, 351), (148, 84), (148, 21), (148, 86), (148, 87), (660, 84), (660, 596), (660, 852), (660, 700), (660, 21), (660, 661), (660, 981), (660, 86), (660, 598), (660, 854), (660, 87), (660, 599), (660, 855), (916, 84), (916, 852), (916, 21), (916, 981), (916, 86), (916, 854), (916, 87), (916, 855), (212, 84), (212, 21), (212, 86), (212, 87), (980, 84), (980, 852), (980, 21), (980, 981), (980, 86), (980, 854), (980, 87), (980, 855), (164, 672), (164, 168), (164, 424), (164, 171), (164, 427), (164, 687), (420, 672), (420, 424), (420, 427), (420, 687), (676, 168), (676, 424), (676, 936), (676, 700), (676, 171), (676, 427), (676, 939), (932, 672), (932, 168), (932, 424), (932, 936), (932, 171), (932, 427), (932, 939), (932, 687), (244, 1008), (244, 252), (244, 508), (244, 764), (500, 1008), (500, 508), (500, 764), (756, 1008), (756, 764), (1012, 252), (1012, 508), (1012, 764), (40, 168), (40, 424), (40, 42), (40, 362), (40, 171), (40, 427), (296, 424), (296, 362), (296, 427), (360, 424), (360, 427), (168, 672), (168, 42), (168, 362), (168, 687), (424, 672), (424, 362), (424, 687), (680, 700), (680, 42), (680, 362), (680, 1002), (936, 672), (936, 42), (936, 362), (936, 1002), (936, 687), (232, 168), (232, 424), (232, 42), (232, 362), (232, 171), (232, 427), (488, 424), (488, 362), (488, 427), (1000, 168), (1000, 424), (1000, 936), (1000, 42), (1000, 362), (1000, 1002), (1000, 171), (1000, 427), (1000, 939), (248, 1008), (248, 252), (248, 508), (248, 764), (504, 1008), (504, 508), (504, 764), (760, 1008), (760, 764), (1016, 252), (1016, 508), (1016, 764), (60, 252), (60, 508), (60, 764), (60, 63), (60, 383), (60, 703), (316, 508), (316, 764), (316, 383), (316, 703), (572, 764), (572, 703), (380, 508), (380, 764), (380, 383), (380, 703), (636, 764), (636, 703), (700, 764), (252, 1008), (252, 63), (252, 383), (252, 703), (508, 1008), (508, 383), (508, 703), (764, 1008), (764, 703), (1020, 63), (1020, 383), (1020, 703)]
def adj5 : List (List Nat) := [[75, 76, 77, 78, 79], [125, 126, 127, 128, 129], [131, 132, 133], [153, 154, 155], [156, 157], [158], [163, 164, 165], [266, 267, 269, 270, 271], [323, 324, 325, 327, 328], [337], [341], [199], [276, 275], [338, 335, 336], [97], [130], [131, 132, 133], [156, 157], [158], [337], [159], [134], [199], [80], [97], [158], [159], [134], [80], [159], [134], [80], [84, 85, 86, 89, 90, 91, 92, 93, 94], [131, 132, 133], [156, 157], [158], [275, 276], [335, 336, 338], [342], [346], [349], [292, 288], [280, 277], [283, 281], [185, 186, 179, 180], [190, 191, 187], [168, 169, 166], [341], [158], [346], [349], [280, 277], [283, 281], [190, 191, 187], [168, 169, 166], [349], [283, 281], [168, 169, 166], [136, 137, 138, 140, 141, 142], [158], [341], [346], [349], [280, 277], [283, 281], [190, 191, 187], [168, 169, 166], [349], [283, 281], [168, 169, 166], [160, 161, 162], [349], [283, 281], [168, 169, 166], [87, 88, 95], [167], [350], [159], [282], [134], [38, 39, 40, 41, 42, 43, 44, 45, 46], [131, 132, 133], [156, 157], [158], [167], [181, 182, 183, 184], [188, 189], [275, 276], [335, 336, 338], [350], [345, 343, 344], [348, 347], [282], [290, 291, 289], [279, 278], [341], [87, 88, 95], [158], [167], [181, 182, 183, 184], [188, 189], [350], [345, 343, 344], [348, 347], [159], [282], [290, 291, 289], [279, 278], [134], [87, 88, 95], [167], [188, 189], [350], [348, 347], [159], [282], [279, 278], [134], [61, 62, 63, 64, 65, 66], [136, 137, 138, 140, 141, 142], [158], [341], [71, 72, 73], [160, 161, 162], [139], [278, 279], [282], [347, 348], [350], [159], [139], [282], [350], [159], [61, 62, 63, 64, 65, 66], [158], [278, 279], [282], [289, 290, 291], [341], [347, 348], [350], [344, 345, 343], [139], [278, 279], [282], [289, 290, 291], [347, 348], [350], [344, 345, 343], [159], [71, 72, 73], [160, 161, 162], [343, 344, 345], [347, 348], [350], [347, 348], [350], [350], [71, 72, 73], [343, 344, 345], [347, 348], [350], [166, 168, 169], [349], [283, 281], [80], [70], [159], [134], [97], [130], [199], [275, 276], [335, 336, 338], [70], [32], [58], [341], [80], [97], [199], [70], [32], [58], [159], [134], [80], [70], [58], [159], [134], [166, 168, 169], [70], [349], [283, 281], [166, 168, 169], [179, 180, 185, 186], [187, 190, 191], [341], [70], [34, 35, 33], [58], [349], [342], [346], [283, 281], [292, 288], [280, 277], [166, 168, 169], [187, 190, 191], [70], [58], [349], [346], [283, 281], [280, 277], [166, 168, 169], [70], [349], [283, 281], [166, 168, 169], [187, 190, 191], [70], [59], [349], [346], [283, 281], [280, 277], [134], [278, 279], [282], [347, 348], [350], [159], [134], [282], [350], [159], [278, 279], [282], [289, 290, 291], [341], [347, 348], [350], [344, 345, 343], [134], [278, 279], [282], [289, 290, 291], [347, 348], [350], [344, 345, 343], [159], [159], [343, 344, 345], [347, 348], [350], [159], [347, 348], [350], [159], [350], [343, 344, 345], [347, 348], [350], [277, 280], [281, 283], [59], [70], [346], [349], [281, 283], [70], [349], [281, 283], [349], [134], [58], [70], [159], [134], [70], [159], [341], [58], [70], [32], [134], [58], [70], [32], [159], [277, 280], [281, 283], [58], [70], [346], [349], [281, 283], [70], [349], [277, 280], [281, 283], [288, 292], [58], [70], [33, 35, 34], [346], [349], [342], [159], [343, 344, 345], [347, 348], [350], [159], [347, 348], [350], [159], [350], [343, 344, 345], [347, 348], [350], [342], [346], [349], [33, 34, 35], [58], [70], [346], [349], [58], [70], [349], [70], [346], [349], [59], [70], [349], [70], [349], [159], [32], [58], [70], [159], [58], [70], [159], [70], [32], [58], [70]]
def w5 : List Nat := [36099, 26247, 14064, 20326, 8122, 2031, 20326, 26247, 36099, 999, 2031, 3319, 8122, 14064, 3319, 999, 14064, 8122, 2031, 999, 33223, 66446, 3319, 100000, 3319, 2031, 33223, 66446, 100000, 33223, 66446, 100000, 61179, 14064, 8122, 2031, 8122, 14064, 10002, 10002, 10002, 30007, 30007, 30007, 61114, 60115, 60115, 2031, 2031, 10002, 10002, 30007, 30007, 60115, 60115, 10002, 30007, 60115, 40651, 2031, 2031, 10002, 10002, 30007, 30007, 60115, 60115, 10002, 30007, 60115, 20326, 10002, 30007, 60115, 25263, 10002, 10002, 33223, 10002, 66446, 61179, 14064, 8122, 2031, 10002, 61114, 30007, 8122, 14064, 10002, 60115, 30007, 10002, 60115, 30007, 2031, 25263, 2031, 10002, 61114, 30007, 10002, 60115, 30007, 33223, 10002, 60115, 30007, 66446, 25263, 10002, 30007, 10002, 30007, 33223, 10002, 30007, 66446, 40651, 40651, 2031, 2031, 20326, 20326, 3319, 30007, 10002, 30007, 10002, 33223, 3319, 10002, 10002, 33223, 40651, 2031, 30007, 10002, 60115, 2031, 30007, 10002, 60115, 3319, 30007, 10002, 60115, 30007, 10002, 60115, 33223, 20326, 20326, 60115, 30007, 10002, 30007, 10002, 10002, 20326, 60115, 30007, 10002, 60115, 10002, 30007, 100000, 33223, 33223, 66446, 3319, 999, 3319, 8122, 14064, 33223, 100000, 66446, 2031, 100000, 3319, 3319, 33223, 100000, 66446, 33223, 66446, 100000, 33223, 66446, 33223, 66446, 60115, 33223, 10002, 30007, 60115, 61114, 60115, 2031, 33223, 25263, 66446, 10002, 10002, 10002, 30007, 30007, 30007, 60115, 60115, 33223, 66446, 10002, 10002, 30007, 30007, 60115, 33223, 10002, 30007, 60115, 60115, 33223, 3319, 10002, 10002, 30007, 30007, 66446, 30007, 10002, 30007, 10002, 33223, 66446, 10002, 10002, 33223, 30007, 10002, 60115, 2031, 30007, 10002, 60115, 66446, 30007, 10002, 60115, 30007, 10002, 60115, 33223, 33223, 60115, 30007, 10002, 33223, 30007, 10002, 33223, 10002, 60115, 30007, 10002, 30007, 30007, 3319, 33223, 10002, 10002, 30007, 33223, 10002, 30007, 10002, 66446, 66446, 33223, 33223, 66446, 33223, 33223, 2031, 66446, 33223, 100000, 66446, 66446, 33223, 100000, 33223, 30007, 30007, 66446, 33223, 10002, 10002, 30007, 33223, 10002, 30007, 30007, 30007, 66446, 33223, 25263, 10002, 10002, 10002, 33223, 60115, 30007, 10002, 33223, 30007, 10002, 33223, 10002, 60115, 30007, 10002, 10002, 10002, 10002, 25263, 66446, 33223, 10002, 10002, 66446, 33223, 10002, 33223, 10002, 10002, 3319, 33223, 10002, 33223, 10002, 33223, 100000, 66446, 33223, 33223, 66446, 33223, 33223, 33223, 100000, 66446, 33223]

set_option maxRecDepth 16384 in
theorem chk2 : checkStep3 2 11 1 st2 adj2 w2 = true := by decide

set_option maxRecDepth 16384 in
theorem chk3 : checkStep3 3 11 1 st3 adj3 w3 = true := by decide

set_option maxRecDepth 16384 in
theorem chk4 : checkStep3 4 11 1 st4 adj4 w4 = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem chk5 : checkStep3 5 10005 1000 st5 adj5 w5 = true := by decide

-- Base-4 column encoding and shiftCode bridge
def encodeCol (R : ℕ) (c : Fin R → Fin 4) : ℕ :=
  ∑ r : Fin R, (c r).val * 4 ^ r.val

def decodeCol (R code : ℕ) (r : Fin R) : Fin 4 :=
  ⟨colGet code r.val, Nat.mod_lt _ (by decide)⟩

lemma encodeCol_succ {R : ℕ} (c : Fin (R + 1) → Fin 4) :
    encodeCol (R + 1) c = encodeCol R (Fin.init c) + (c (Fin.last R)).val * 4 ^ R := by
  simp [encodeCol, Fin.sum_univ_castSucc, Fin.init]

lemma encodeCol_lt {R : ℕ} (c : Fin R → Fin 4) : encodeCol R c < 4 ^ R := by
  induction R with
  | zero => simp [encodeCol]
  | succ R ih =>
    rw [encodeCol_succ]
    have h1 := ih (Fin.init c)
    have h2 : (c (Fin.last R)).val ≤ 3 := Nat.le_of_lt_succ (c (Fin.last R)).isLt
    have hp : 4 ^ (R + 1) = 4 ^ R + 3 * 4 ^ R := by rw [pow_succ]; ring
    nlinarith

lemma colGet_encodeCol {R : ℕ} (c : Fin R → Fin 4) (r : Fin R) :
    colGet (encodeCol R c) r.val = (c r).val := by
  induction R with
  | zero => exact r.elim0
  | succ R ih =>
    rw [encodeCol_succ]
    by_cases hr : r.val < R
    · have hpow : 4 ^ R = 4 ^ r.val * (4 * 4 ^ (R - r.val - 1)) := by
        have h1 : R = r.val + (1 + (R - r.val - 1)) := by omega
        conv_lhs => rw [h1, pow_add, pow_add, pow_one]
      have hdiv : (encodeCol R (Fin.init c) + (c (Fin.last R)).val * 4 ^ R) / 4 ^ r.val =
          encodeCol R (Fin.init c) / 4 ^ r.val + (c (Fin.last R)).val * (4 * 4 ^ (R - r.val - 1)) := by
        rw [hpow, show (c (Fin.last R)).val * (4 ^ r.val * (4 * 4 ^ (R - r.val - 1))) =
              ((c (Fin.last R)).val * (4 * 4 ^ (R - r.val - 1))) * 4 ^ r.val by ring,
            Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
      dsimp [colGet]
      rw [hdiv, show (c (Fin.last R)).val * (4 * 4 ^ (R - r.val - 1)) =
            4 * ((c (Fin.last R)).val * 4 ^ (R - r.val - 1)) by ring, Nat.add_mul_mod_self_left]
      have hir := ih (Fin.init c) ⟨r.val, hr⟩
      simpa [colGet, Fin.init] using hir
    · have hreq : r.val = R := by omega
      have hr_eq : r = Fin.last R := Fin.ext hreq
      subst hr_eq
      dsimp [colGet]
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (encodeCol_lt (Fin.init c)),
          zero_add, Nat.mod_eq_of_lt (c (Fin.last R)).isLt]

lemma encodeCol_inj {R : ℕ} : Function.Injective (encodeCol R) := by
  intro c1 c2 h
  funext r
  apply Fin.ext
  have h1 := colGet_encodeCol c1 r
  have h2 := colGet_encodeCol c2 r
  rw [h] at h1
  omega

lemma foldl_range_add (f : ℕ → ℕ) (n init : ℕ) :
    (List.range n).foldl (fun acc r => acc + f r) init = init + ∑ r ∈ Finset.range n, f r := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    ring

lemma shiftCode_eq_encodeCol (R c k : ℕ) :
    shiftCode R c k = encodeCol R (fun r : Fin R => ⟨(colGet c r.val + k) % 4, Nat.mod_lt _ (by decide)⟩) := by
  dsimp [shiftCode, encodeCol]
  rw [foldl_range_add, zero_add, Fin.sum_univ_eq_sum_range (fun r => ((colGet c r + k) % 4) * 4 ^ r)]

lemma shiftCode_lt (R c k : ℕ) : shiftCode R c k < 4 ^ R := by
  rw [shiftCode_eq_encodeCol]; exact encodeCol_lt _

lemma colGet_shiftCode {R : ℕ} (c k : ℕ) {r : ℕ} (hr : r < R) :
    colGet (shiftCode R c k) r = (colGet c r + k) % 4 := by
  rw [shiftCode_eq_encodeCol]
  simpa using colGet_encodeCol (fun i : Fin R => ⟨(colGet c i.val + k) % 4, Nat.mod_lt _ (by decide)⟩) ⟨r, hr⟩

lemma encodeCol_decodeCol {R code : ℕ} (hc : code < 4 ^ R) :
    encodeCol R (decodeCol R code) = code := by
  induction R generalizing code with
  | zero => simp at hc; simp [encodeCol, hc]
  | succ R ih =>
    rw [encodeCol_succ]
    have hlt : code % 4 ^ R < 4 ^ R := Nat.mod_lt _ (by positivity)
    have hdiv_lt : code / 4 ^ R < 4 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using hc
    have hinit : Fin.init (decodeCol (R + 1) code) = decodeCol R (code % 4 ^ R) := by
      funext r
      apply Fin.ext
      dsimp [Fin.init, decodeCol, colGet]
      have hpow : 4 ^ R = 4 ^ r.val * (4 * 4 ^ (R - r.val - 1)) := by
        have h1 : R = r.val + (1 + (R - r.val - 1)) := by omega
        conv_lhs => rw [h1, pow_add, pow_add, pow_one]
      have hdiv : code % 4 ^ R / 4 ^ r.val = (code / 4 ^ r.val) % (4 * 4 ^ (R - r.val - 1)) := by
        rw [hpow, Nat.mod_mul_right_div_self]
      rw [hdiv]
      have h4 : 4 ∣ 4 * 4 ^ (R - r.val - 1) := dvd_mul_right 4 _
      exact (Nat.mod_mod_of_dvd _ h4).symm
    rw [hinit, ih hlt]
    have hlast : (decodeCol (R + 1) code (Fin.last R)).val = code / 4 ^ R := by
      dsimp [decodeCol, colGet]
      exact Nat.mod_eq_of_lt hdiv_lt
    rw [hlast]
    linarith [Nat.mod_add_div code (4 ^ R)]

lemma shiftCode_inj {R k c1 c2 : ℕ} (h1 : c1 < 4 ^ R) (h2 : c2 < 4 ^ R)
    (heq : shiftCode R c1 k = shiftCode R c2 k) : c1 = c2 := by
  rw [← encodeCol_decodeCol h1, ← encodeCol_decodeCol h2]
  congr 1; funext r; apply Fin.ext
  have hg1 := colGet_shiftCode c1 k r.isLt
  have hg2 := colGet_shiftCode c2 k r.isLt
  rw [heq] at hg1
  have hlt1 : colGet c1 r.val < 4 := Nat.mod_lt _ (by decide)
  have hlt2 : colGet c2 r.val < 4 := Nat.mod_lt _ (by decide)
  dsimp [decodeCol]
  omega

lemma shiftCode_unshift {R c k : ℕ} (hc : c < 4 ^ R) (hk : k < 4) :
    shiftCode R (shiftCode R c ((4 - k) % 4)) k = c := by
  conv_rhs => rw [← encodeCol_decodeCol hc]
  rw [shiftCode_eq_encodeCol]
  congr 1; funext r; apply Fin.ext
  have h2 := colGet_shiftCode c ((4 - k) % 4) r.isLt
  have hlt : colGet c r.val < 4 := Nat.mod_lt _ (by decide)
  dsimp [decodeCol]
  omega

-- Local mirror of GoodRect / GoodR / T for standalone test

lemma ups6_shift1 (a b c d e f : ℕ) (ha : a < 4) (hb : b < 4) (hc : c < 4)
    (hd : d < 4) (he : e < 4) (hf : f < 4) :
    ups6 ((a + 1) % 4) ((b + 1) % 4) ((c + 1) % 4) ((d + 1) % 4) ((e + 1) % 4) ((f + 1) % 4) =
      ups6 a b c d e f := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    interval_cases d <;> interval_cases e <;> interval_cases f <;> rfl

lemma ups6_shiftK (k a b c d e f : ℕ) (ha : a < 4) (hb : b < 4) (hc : c < 4)
    (hd : d < 4) (he : e < 4) (hf : f < 4) :
    ups6 ((a + k) % 4) ((b + k) % 4) ((c + k) % 4) ((d + k) % 4) ((e + k) % 4) ((f + k) % 4) =
      ups6 a b c d e f := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt, ha, hb, hc, hd, he, hf]
  | succ k ih =>
    have h1 := ups6_shift1 ((a + k) % 4) ((b + k) % 4) ((c + k) % 4) ((d + k) % 4) ((e + k) % 4) ((f + k) % 4)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    simp only [Nat.mod_add_mod] at h1
    simpa [← Nat.add_assoc, h1] using ih

lemma allPairs_length {α β : Type} (f : α → β → Bool) :
    ∀ (as : List α) (bs : List β), allPairs f as bs = true → as.length = bs.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [allPairs, Bool.and_eq_true] at h
    exact congrArg Nat.succ (allPairs_length f as bs h.2)

lemma allPairs_forall {α β : Type} (f : α → β → Bool) :
    ∀ (as : List α) (bs : List β) (h : allPairs f as bs = true)
      (i : ℕ) (hi : i < as.length),
      f (as[i]) (bs[i]'(allPairs_length f as bs h ▸ hi)) = true
  | _ :: as, _ :: bs, h, 0, _ => by
    simp only [allPairs, Bool.and_eq_true] at h
    exact h.1
  | _ :: as, _ :: bs, h, i + 1, hi => by
    simp only [allPairs, Bool.and_eq_true] at h
    exact allPairs_forall f as bs h.2 i (Nat.lt_of_succ_lt_succ hi)

lemma getNth_eq_getElem {α : Type} (d : α) (xs : List α) {i : ℕ} (hi : i < xs.length) :
    getNth d i xs = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih => cases i with | zero => rfl | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

lemma allPairs_getNth {α β : Type} (f : α → β → Bool) (da : α) (db : β)
    {as : List α} {bs : List β} (h : allPairs f as bs = true) {i : ℕ} (hi : i < as.length) :
    f (getNth da i as) (getNth db i bs) = true := by
  have hl := allPairs_length f as bs h
  rw [getNth_eq_getElem da as hi, getNth_eq_getElem db bs (by omega)]
  exact allPairs_forall f as bs h i hi

lemma okPairN_iff {R : ℕ} (a b : Fin R → Fin 4) :
    okPairN R (encodeCol R a) (encodeCol R b) = true ↔
      ∀ i : ℕ, (hi : i + 2 < R) →
        ups6 (a ⟨i, by omega⟩).val (b ⟨i, by omega⟩).val (b ⟨i + 1, by omega⟩).val
             (b ⟨i + 2, by omega⟩).val (a ⟨i + 2, by omega⟩).val (a ⟨i + 1, by omega⟩).val = true := by
  simp only [okPairN, List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi
    have h' := h i (by omega)
    rwa [← colGet_encodeCol a ⟨i, by omega⟩, ← colGet_encodeCol b ⟨i, by omega⟩,
         ← colGet_encodeCol b ⟨i + 1, by omega⟩, ← colGet_encodeCol b ⟨i + 2, by omega⟩,
         ← colGet_encodeCol a ⟨i + 2, by omega⟩, ← colGet_encodeCol a ⟨i + 1, by omega⟩]
  · intro h i hi
    have h' := h i (by omega)
    rw [← colGet_encodeCol a ⟨i, by omega⟩, ← colGet_encodeCol b ⟨i, by omega⟩,
        ← colGet_encodeCol b ⟨i + 1, by omega⟩, ← colGet_encodeCol b ⟨i + 2, by omega⟩,
        ← colGet_encodeCol a ⟨i + 2, by omega⟩, ← colGet_encodeCol a ⟨i + 1, by omega⟩] at h'
    exact h'

lemma okTripleN_iff {R : ℕ} (a b c : Fin R → Fin 4) :
    okTripleN R (encodeCol R a) (encodeCol R b) (encodeCol R c) = true ↔
      ∀ i : ℕ, (hi : i + 1 < R) →
        ups6 (a ⟨i, by omega⟩).val (b ⟨i, by omega⟩).val (c ⟨i, by omega⟩).val
             (c ⟨i + 1, by omega⟩).val (b ⟨i + 1, by omega⟩).val (a ⟨i + 1, by omega⟩).val = true := by
  simp only [okTripleN, List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi
    have h' := h i (by omega)
    rwa [← colGet_encodeCol a ⟨i, by omega⟩, ← colGet_encodeCol b ⟨i, by omega⟩,
         ← colGet_encodeCol c ⟨i, by omega⟩, ← colGet_encodeCol c ⟨i + 1, by omega⟩,
         ← colGet_encodeCol b ⟨i + 1, by omega⟩, ← colGet_encodeCol a ⟨i + 1, by omega⟩]
  · intro h i hi
    have h' := h i (by omega)
    rw [← colGet_encodeCol a ⟨i, by omega⟩, ← colGet_encodeCol b ⟨i, by omega⟩,
        ← colGet_encodeCol c ⟨i, by omega⟩, ← colGet_encodeCol c ⟨i + 1, by omega⟩,
        ← colGet_encodeCol b ⟨i + 1, by omega⟩, ← colGet_encodeCol a ⟨i + 1, by omega⟩] at h'
    exact h'

lemma stepMat_length (adj : List (List ℕ)) (v : List ℕ) : (stepMat adj v).length = adj.length := by
  simp [stepMat]

lemma stepMat_getNth (adj : List (List ℕ)) (v : List ℕ) {i : ℕ} (hi : i < adj.length) :
    getNth 0 i (stepMat adj v) = ((getNth [] i adj).map (fun j => getNth 0 j v)).sum := by
  dsimp only [stepMat]
  rw [getNth_eq_getElem 0 _ (by simpa using hi), List.getElem_map, getNth_eq_getElem [] adj hi]
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a j => a + getNth 0 j v) acc = acc + (l.map (fun j => getNth 0 j v)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ring
  rw [hfold, zero_add]

lemma stepMat_mono (adj : List (List ℕ)) {u v : List ℕ}
    (hle : ∀ j, j < u.length → getNth 0 j v ≤ getNth 0 j u)
    (hbounds : ∀ i < adj.length, ∀ j ∈ getNth [] i adj, j < u.length)
    {i : ℕ} (hi : i < adj.length) :
    getNth 0 i (stepMat adj v) ≤ getNth 0 i (stepMat adj u) := by
  rw [stepMat_getNth adj v hi, stepMat_getNth adj u hi]
  have hb := hbounds i hi
  generalize getNth [] i adj = nbrs at hb ⊢
  induction nbrs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hle x (hb x List.mem_cons_self)) (ih fun y hy => hb y (List.mem_cons_of_mem x hy))

lemma stepMat_scale (adj : List (List ℕ)) (c : ℕ) (v : List ℕ) :
    stepMat adj (v.map (c * ·)) = (stepMat adj v).map (c * ·) := by
  dsimp [stepMat]
  rw [List.map_map]
  refine List.map_congr_left fun nbrs _ => ?_
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a j => a + getNth 0 j (v.map (c * ·))) (c * acc) =
        c * l.foldl (fun a j => a + getNth 0 j v) acc := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro acc
      have hg : getNth 0 x (v.map (c * ·)) = c * getNth 0 x v := by
        by_cases hx : x < v.length
        · rw [getNth_eq_getElem 0 _ (by simpa using hx), List.getElem_map, getNth_eq_getElem 0 _ hx]
        · have hx1 : v.length ≤ x := by omega
          have hnil : ∀ {α : Type} (d : α) (ls : List α) (k : ℕ), ls.length ≤ k → getNth d k ls = d := by
            intro α d ls
            induction ls with
            | nil => intro k _; cases k <;> rfl
            | cons a as iha =>
              intro k hk
              cases k with
              | zero => simp at hk
              | succ k => exact iha k (by simpa using hk)
          rw [hnil 0 (v.map (c * ·)) x (by simpa using hx1), hnil 0 v x hx1, mul_zero]
      simp only [List.foldl_cons, hg, ← mul_add, ih]
  simpa [mul_zero] using hfold nbrs 0

def SState (R : ℕ) (states : List (ℕ × ℕ)) (k : ℕ) (i : Fin states.length) :=
  { v : Rect R (k + 2) // GoodR R (k + 2) v ∧
    encodeCol R (fun r => v r 0) = (getNth (0, 0) i.val states).1 ∧
    encodeCol R (fun r => v r 1) = (getNth (0, 0) i.val states).2 }

open Classical in
noncomputable instance (R : ℕ) (states : List (ℕ × ℕ)) (k : ℕ) (i : Fin states.length) :
    Fintype (SState R states k i) := Subtype.fintype _

lemma sstate_base_ge1 {R boost base : ℕ} {states : List (ℕ × ℕ)} {adj : List (List ℕ)} {w : List ℕ}
    (hchk : checkStep3 R boost base states adj w = true) (i : Fin states.length) :
    1 ≤ Fintype.card (SState R states 0 i) := by
  dsimp [checkStep3] at hchk
  simp only [Bool.and_eq_true] at hchk
  have hokS := hchk.1.1.1.1
  have hl := allPairs_length _ states adj hokS
  have hi_adj : i.val < adj.length := by omega
  have hrow := allPairs_getNth _ (0, 0) [] hokS i.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  have ha_lt : (getNth (0, 0) i.val states).1 < 4 ^ R := hrow.1.1.1.1
  have hb_lt : (getNth (0, 0) i.val states).2 < 4 ^ R := hrow.1.1.1.2
  have hpair : okPairN R (getNth (0, 0) i.val states).1 (getNth (0, 0) i.val states).2 = true := hrow.1.1.2
  let a := (getNth (0, 0) i.val states).1
  let b := (getNth (0, 0) i.val states).2
  let v : Rect R 2 := fun r j => if j = 0 then decodeCol R a r else decodeCol R b r
  have hv0 : (fun r => v r 0) = decodeCol R a := rfl
  have hv1 : (fun r => v r 1) = decodeCol R b := rfl
  have hgood : GoodR R 2 v := by
    refine ⟨fun {r j} hr hj => by omega, fun {r j} hr hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    have hpair' : okPairN R (encodeCol R (decodeCol R a)) (encodeCol R (decodeCol R b)) = true := by
      rwa [encodeCol_decodeCol ha_lt, encodeCol_decodeCol hb_lt]
    rw [okPairN_iff] at hpair'
    have hup := hpair' r hr
    simpa [ent, v, show r < R by omega, show r + 1 < R by omega, show r + 2 < R by omega] using hup
  refine Fintype.card_pos_iff.mpr ⟨⟨v, hgood, ?_, ?_⟩⟩
  · rw [hv0, encodeCol_decodeCol ha_lt]
  · rw [hv1, encodeCol_decodeCol hb_lt]

lemma ent_lt4 {R C : ℕ} (v : Rect R C) (i j : ℕ) : ent v i j < 4 := by
  dsimp [ent]
  split_ifs with h
  · exact (v _ _).isLt
  · omega

lemma sstate_step {R boost base : ℕ} {states : List (ℕ × ℕ)} {adj : List (List ℕ)} {w : List ℕ}
    (hchk : checkStep3 R boost base states adj w = true) (k : ℕ) (i : Fin states.length) :
    ((getNth [] i.val adj).map (fun j => if hj : j < states.length then Fintype.card (SState R states k ⟨j, hj⟩) else 0)).sum ≤
      Fintype.card (SState R states (k + 1) i) := by
  dsimp [checkStep3] at hchk
  simp only [Bool.and_eq_true] at hchk
  have hokS := hchk.1.1.1.1
  have hrow := allPairs_getNth _ (0, 0) [] hokS i.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  have ha_lt : (getNth (0, 0) i.val states).1 < 4 ^ R := hrow.1.1.1.1
  have hb_lt : (getNth (0, 0) i.val states).2 < 4 ^ R := hrow.1.1.1.2
  have hpair : okPairN R (getNth (0, 0) i.val states).1 (getNth (0, 0) i.val states).2 = true := hrow.1.1.2
  have hnodup_b : ((getNth [] i.val adj).map (fun j => (getNth (0, 0) j states).2)).Nodup := hrow.1.2
  have hnodup_j : (getNth [] i.val adj).Nodup := List.Nodup.of_map _ hnodup_b
  have hall_j : ∀ j ∈ getNth [] i.val adj,
      j < states.length ∧
      let (a2, b2) := getNth (0, 0) j states
      let s := colGet (getNth (0, 0) i.val states).2 0
      a2 = shiftCode R (getNth (0, 0) i.val states).2 ((4 - s) % 4) ∧
      okTripleN R (getNth (0, 0) i.val states).1 (getNth (0, 0) i.val states).2 (shiftCode R b2 s) = true := by
    intro j hj
    have h' := (List.all_eq_true.mp hrow.2) j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
    exact ⟨h'.1, h'.2.1, h'.2.2⟩
  let a := (getNth (0, 0) i.val states).1
  let b := (getNth (0, 0) i.val states).2
  let s := colGet b 0
  have hs_lt : s < 4 := Nat.mod_lt _ (by decide)
  let ks : Fin 4 := ⟨s, hs_lt⟩
  let f : (Σ (p : { j // j ∈ getNth [] i.val adj }), SState R states k ⟨p.1, (hall_j p.1 p.2).1⟩) →
      SState R states (k + 1) i := fun ⟨⟨j, hj⟩, ⟨u, hu_good, hu0, hu1⟩⟩ => by
    let v : Rect R (k + 3) := fun r c =>
      Fin.cases (decodeCol R a r) (fun c' => u r c' + ks) c
    have hv0 : encodeCol R (fun r => v r 0) = a := by
      have : (fun r => v r 0) = decodeCol R a := by funext r; rfl
      rw [this, encodeCol_decodeCol ha_lt]
    have hv1 : encodeCol R (fun r => v r 1) = b := by
      have hc1 : (fun r => v r 1) = fun r => u r 0 + ks := by funext r; rfl
      rw [hc1]
      have hshift : encodeCol R (fun r => u r 0 + ks) = shiftCode R (encodeCol R (fun r => u r 0)) s := by
        rw [shiftCode_eq_encodeCol]
        congr 1; funext r; apply Fin.ext
        rw [colGet_encodeCol, Fin.val_add]
      rw [hshift, hu0, (hall_j j hj).2.1, shiftCode_unshift hb_lt hs_lt]
    have hv2 : encodeCol R (fun r => v r 2) = shiftCode R (getNth (0, 0) j states).2 s := by
      have hc2 : (fun r => v r 2) = fun r => u r 1 + ks := by funext r; rfl
      rw [hc2]
      have hshift : encodeCol R (fun r => u r 1 + ks) = shiftCode R (encodeCol R (fun r => u r 1)) s := by
        rw [shiftCode_eq_encodeCol]
        congr 1; funext r; apply Fin.ext
        rw [colGet_encodeCol, Fin.val_add]
      rw [hshift, hu1]
    have hv0' : (getNth (0, 0) i.val states).1 = encodeCol R (fun r => v r 0) := hv0.symm
    have hv1' : (getNth (0, 0) i.val states).2 = encodeCol R (fun r => v r 1) := hv1.symm
    have hv2' : shiftCode R (getNth (0, 0) j states).2 (colGet (getNth (0, 0) i.val states).2 0) =
        encodeCol R (fun r => v r 2) := hv2.symm
    have hgood : GoodR R (k + 3) v := by
      refine ⟨fun {r c} hr hc => ?_, fun {r c} hr hc => ?_⟩
      · cases c with
        | zero =>
          have htrip := (hall_j j hj).2.2
          rw [hv2', hv0', hv1', okTripleN_iff] at htrip
          have hup := htrip r hr
          have h0f : (0 : Fin (k + 3)) = ⟨0, by omega⟩ := rfl
          have h1f : (1 : Fin (k + 3)) = ⟨1, by omega⟩ := by apply Fin.ext; simp [Nat.mod_eq_of_lt (show 1 < k + 3 by omega)]
          have h2f : (2 : Fin (k + 3)) = ⟨2, by omega⟩ := by apply Fin.ext; simp [Nat.mod_eq_of_lt (show 2 < k + 3 by omega)]
          simpa [ent, show r < R by omega, show r + 1 < R by omega,
            show (0 : ℕ) < k + 3 by omega, show (1 : ℕ) < k + 3 by omega, show (2 : ℕ) < k + 3 by omega,
            ← h0f, ← h1f, ← h2f] using hup
        | succ c' =>
          have hup := hu_good.ups23 (i := r) (j := c') hr (by omega)
          have hsh := ups6_shiftK s (ent u r c') (ent u r (c' + 1)) (ent u r (c' + 2))
            (ent u (r + 1) (c' + 2)) (ent u (r + 1) (c' + 1)) (ent u (r + 1) c')
            (ent_lt4 u _ _) (ent_lt4 u _ _) (ent_lt4 u _ _)
            (ent_lt4 u _ _) (ent_lt4 u _ _) (ent_lt4 u _ _)
          rw [hup] at hsh
          simpa [ent, v, Fin.val_add, show r < R by omega, show r + 1 < R by omega,
            show c' < k + 2 by omega, show c' + 1 < k + 2 by omega, show c' + 2 < k + 2 by omega,
            show c' + 1 < k + 3 by omega, show c' + 2 < k + 3 by omega, show c' + 3 < k + 3 by omega] using hsh
      · cases c with
        | zero =>
          have hp := hpair
          rw [hv0', hv1', okPairN_iff] at hp
          have hup := hp r hr
          simpa [ent, show r < R by omega, show r + 1 < R by omega, show r + 2 < R by omega,
            show (0 : ℕ) < k + 3 by omega, show (1 : ℕ) < k + 3 by omega] using hup
        | succ c' =>
          have hup := hu_good.ups32 (i := r) (j := c') hr (by omega)
          have hsh := ups6_shiftK s (ent u r c') (ent u r (c' + 1)) (ent u (r + 1) (c' + 1))
            (ent u (r + 2) (c' + 1)) (ent u (r + 2) c') (ent u (r + 1) c')
            (ent_lt4 u _ _) (ent_lt4 u _ _) (ent_lt4 u _ _)
            (ent_lt4 u _ _) (ent_lt4 u _ _) (ent_lt4 u _ _)
          rw [hup] at hsh
          simpa [ent, v, Fin.val_add, show r < R by omega, show r + 1 < R by omega, show r + 2 < R by omega,
            show c' < k + 2 by omega, show c' + 1 < k + 2 by omega,
            show c' + 1 < k + 3 by omega, show c' + 2 < k + 3 by omega] using hsh
    exact ⟨v, hgood, hv0, hv1⟩
  have hfinj : Function.Injective f := by
    rintro ⟨⟨j1, hj1⟩, ⟨u1, hu1_g, hu1_0, hu1_1⟩⟩ ⟨⟨j2, hj2⟩, ⟨u2, hu2_g, hu2_0, hu2_1⟩⟩ heq
    have hv_eq : (f ⟨⟨j1, hj1⟩, ⟨u1, hu1_g, hu1_0, hu1_1⟩⟩).1 = (f ⟨⟨j2, hj2⟩, ⟨u2, hu2_g, hu2_0, hu2_1⟩⟩).1 :=
      congrArg Subtype.val heq
    have hc2 : encodeCol R (fun r => (f ⟨⟨j1, hj1⟩, ⟨u1, hu1_g, hu1_0, hu1_1⟩⟩).1 r 2) =
               encodeCol R (fun r => (f ⟨⟨j2, hj2⟩, ⟨u2, hu2_g, hu2_0, hu2_1⟩⟩).1 r 2) := by
      congr 1; funext r; exact congrFun (congrFun hv_eq r) 2
    have hcol2_1 : encodeCol R (fun r => (f ⟨⟨j1, hj1⟩, ⟨u1, hu1_g, hu1_0, hu1_1⟩⟩).1 r 2) =
        shiftCode R (getNth (0, 0) j1 states).2 s := by
      have : (fun r => (f ⟨⟨j1, hj1⟩, ⟨u1, hu1_g, hu1_0, hu1_1⟩⟩).1 r 2) = fun r => u1 r 1 + ks := rfl
      rw [this, shiftCode_eq_encodeCol, ← hu1_1]
      congr 1; funext r; apply Fin.ext; rw [colGet_encodeCol, Fin.val_add]
    have hcol2_2 : encodeCol R (fun r => (f ⟨⟨j2, hj2⟩, ⟨u2, hu2_g, hu2_0, hu2_1⟩⟩).1 r 2) =
        shiftCode R (getNth (0, 0) j2 states).2 s := by
      have : (fun r => (f ⟨⟨j2, hj2⟩, ⟨u2, hu2_g, hu2_0, hu2_1⟩⟩).1 r 2) = fun r => u2 r 1 + ks := rfl
      rw [this, shiftCode_eq_encodeCol, ← hu2_1]
      congr 1; funext r; apply Fin.ext; rw [colGet_encodeCol, Fin.val_add]
    rw [hcol2_1, hcol2_2] at hc2
    have hrow1 := allPairs_getNth _ (0, 0) [] hokS (hall_j j1 hj1).1
    have hrow2 := allPairs_getNth _ (0, 0) [] hokS (hall_j j2 hj2).1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow1 hrow2
    have hb2_eq : (getNth (0, 0) j1 states).2 = (getNth (0, 0) j2 states).2 :=
      shiftCode_inj hrow1.1.1.1.2 hrow2.1.1.1.2 hc2
    have hj_eq : j1 = j2 := by
      rw [List.nodup_iff_injective_getElem] at hnodup_b
      obtain ⟨k1, hk1, hek1⟩ := List.mem_iff_getElem.mp hj1
      obtain ⟨k2, hk2, hek2⟩ := List.mem_iff_getElem.mp hj2
      have hk_eq : (⟨k1, by simpa using hk1⟩ : Fin (List.map (fun j => (getNth (0, 0) j states).2) (getNth [] i.val adj)).length) =
          ⟨k2, by simpa using hk2⟩ := by
        apply hnodup_b
        simp only [List.getElem_map, hek1, hek2, hb2_eq]
      have hk12 : k1 = k2 := congrArg Fin.val hk_eq
      rw [← hek1, ← hek2]
      subst hk12
      rfl
    subst hj_eq
    have hu_eq : u1 = u2 := by
      funext r c
      have hsucc := congrFun (congrFun hv_eq r) c.succ
      change u1 r c + ks = u2 r c + ks at hsucc
      exact add_right_cancel hsucc
    subst hu_eq
    rfl
  have hcard := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_sigma] at hcard
  have hsum_eq : (∑ p : { j // j ∈ getNth [] i.val adj }, Fintype.card (SState R states k ⟨p.1, (hall_j p.1 p.2).1⟩)) =
      ((getNth [] i.val adj).map (fun j => if hj : j < states.length then Fintype.card (SState R states k ⟨j, hj⟩) else 0)).sum := by
    rw [← List.sum_toFinset _ hnodup_j, ← Finset.sum_coe_sort (getNth [] i.val adj).toFinset]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm)) _ _ ?_
    intro p
    simp [(hall_j p.1 p.2).1]
  omega

lemma pow_gap_contradiction {A B K w0 : ℕ} (hA : 0 < A) (hAB : A < B) (hw0 : 0 < w0)
    (hle : ∀ m : ℕ, B ^ m * w0 ≤ A ^ m * K) : False := by
  have hbin : ∀ m : ℕ, 1 ≤ m → A ^ m + m * A ^ (m - 1) ≤ (A + 1) ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m =>
        have ih' := ih (by omega)
        have h1 : A ^ (m + 1) ≤ (A + 1) ^ (m + 1) := Nat.pow_le_pow_left (by omega) _
        calc A ^ (m + 2) + (m + 2) * A ^ (m + 1)
            = (A ^ (m + 1) + (m + 1) * A ^ m) * A + A ^ (m + 1) := by rw [pow_succ]; ring
          _ ≤ (A + 1) ^ (m + 1) * A + (A + 1) ^ (m + 1) := Nat.add_le_add (Nat.mul_le_mul_right A ih') h1
          _ = (A + 1) ^ (m + 2) := by rw [pow_succ]; ring
  let m := K * A + 1
  have hm1 : 1 ≤ m := by omega
  have h1 := hbin m hm1
  have h2 : (A + 1) ^ m ≤ B ^ m := Nat.pow_le_pow_left hAB _
  have h3 : B ^ m ≤ B ^ m * w0 := Nat.le_mul_of_pos_right _ hw0
  have h4 := hle m
  have h5 : m * A ^ (m - 1) = A ^ m * K + A ^ (m - 1) := by
    have hm_eq : m - 1 = K * A := by omega
    rw [show m = K * A + 1 by rfl, add_mul, one_mul, mul_assoc, ← pow_succ', show K * A + 1 = m by rfl]
    rw [hm_eq, mul_comm K (A ^ m)]
  have hpos : 0 < A ^ (m - 1) := Nat.pow_pos hA
  have hpos2 : 0 < A ^ m := Nat.pow_pos hA
  omega

lemma getNth_le_sum (xs : List ℕ) (i : ℕ) : getNth 0 i xs ≤ xs.sum := by
  induction xs generalizing i with
  | nil => cases i <;> simp [getNth]
  | cons x xs ih =>
    cases i with
    | zero => simp [getNth]
    | succ i =>
      simp only [getNth, List.sum_cons]
      exact Nat.le_add_left_of_le (ih i)

lemma stepMat_iter_scale (adj : List (List ℕ)) (c : ℕ) :
    ∀ (t : ℕ) (v : List ℕ),
      (stepMat adj)^[t] (v.map (c * ·)) = ((stepMat adj)^[t] v).map (c * ·)
  | 0, _ => rfl
  | t + 1, v => by
    simp only [Function.iterate_succ_apply']
    rw [stepMat_iter_scale adj c t v, stepMat_scale]

lemma stepMat_iter_length (adj : List (List ℕ)) (t : ℕ) (v : List ℕ) :
    ((stepMat adj)^[t] v).length = if t = 0 then v.length else adj.length := by
  cases t with
  | zero => simp
  | succ t =>
    simp only [Function.iterate_succ_apply', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact stepMat_length adj _

lemma stepMat_iter_mono {n : ℕ} (adj : List (List ℕ)) (hlen : adj.length = n)
    (hbounds : ∀ i < adj.length, ∀ j ∈ getNth [] i adj, j < n)
    {u v : List ℕ} (hu : u.length = n) (hle : ∀ j, j < n → getNth 0 j v ≤ getNth 0 j u) :
    ∀ t : ℕ, ∀ i < n, getNth 0 i ((stepMat adj)^[t] v) ≤ getNth 0 i ((stepMat adj)^[t] u)
  | 0, i, hi => hle i hi
  | t + 1, i, hi => by
    simp only [Function.iterate_succ_apply']
    refine stepMat_mono adj (fun j hj => ?_) (fun a ha j hj => ?_) (by omega)
    · have hlen_u : ((stepMat adj)^[t] u).length = n := by
        rw [stepMat_iter_length]; split_ifs <;> assumption
      rw [hlen_u] at hj
      exact stepMat_iter_mono adj hlen hbounds hu hle t j hj
    · have hlen_u : ((stepMat adj)^[t] u).length = n := by
        rw [stepMat_iter_length]; split_ifs <;> assumption
      rw [hlen_u]
      exact hbounds a ha j hj

lemma getNth_map (f : ℕ → ℕ) (xs : List ℕ) (j : ℕ) (hj : j < xs.length) :
    getNth 0 j (xs.map f) = f (getNth 0 j xs) := by
  rw [getNth_eq_getElem 0 _ (by simpa using hj), List.getElem_map, getNth_eq_getElem 0 xs hj]

section
open Classical

lemma walkCount_lower_bound {R boost base : ℕ} {states : List (ℕ × ℕ)} {adj : List (List ℕ)} {w : List ℕ}
    (hchk : checkStep3 R boost base states adj w = true) (hpos : 0 < states.length) (m : ℕ) :
    boost ^ m * getNth 0 0 w ≤
      base ^ m * w.sum * Fintype.card { v : Rect R (3 * m + 2) // GoodR R (3 * m + 2) v } := by
  have hchk0 := hchk
  dsimp [checkStep3] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  have hokS : allPairs _ states adj = true := hchk.1.1.1.1
  have hokW : allPairs (fun x y => decide (base * x ≥ boost * y))
      (stepMat adj (stepMat adj (stepMat adj w))) w = true := hchk.1.1.1.2
  have hadj_len : states.length = adj.length := hchk.1.2
  have hw_len : states.length = w.length := hchk.2
  have hbounds : ∀ i < adj.length, ∀ j ∈ getNth [] i adj, j < states.length := by
    intro i hi j hj
    have hrow := allPairs_getNth _ (0, 0) [] hokS (by omega : i < states.length)
    simp only [Bool.and_eq_true] at hrow
    have h' := (List.all_eq_true.mp hrow.2) j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.1
  have hC_step : ∀ (t : ℕ) (i : Fin states.length),
      getNth 0 i.val ((stepMat adj)^[t] w) ≤ w.sum * Fintype.card (SState R states t i) := by
    intro t
    induction t with
    | zero =>
      intro i
      have h1 := sstate_base_ge1 hchk0 i
      have h2 := getNth_le_sum w i.val
      calc getNth 0 i.val w ≤ w.sum := h2
        _ = w.sum * 1 := (mul_one _).symm
        _ ≤ w.sum * Fintype.card (SState R states 0 i) := Nat.mul_le_mul_left _ h1
    | succ t ih =>
      intro i
      simp only [Function.iterate_succ_apply']
      rw [stepMat_getNth adj _ (by omega : i.val < adj.length)]
      have hst := sstate_step hchk0 t i
      have hsum_le : ((getNth [] i.val adj).map (fun j => getNth 0 j ((stepMat adj)^[t] w))).sum ≤
          w.sum * ((getNth [] i.val adj).map (fun j =>
            if hj : j < states.length then Fintype.card (SState R states t ⟨j, hj⟩) else 0)).sum := by
        have hmem : ∀ j ∈ getNth [] i.val adj,
            getNth 0 j ((stepMat adj)^[t] w) ≤
              w.sum * (if hj : j < states.length then Fintype.card (SState R states t ⟨j, hj⟩) else 0) := by
          intro j hj
          have hjlt := hbounds i.val (by omega) j hj
          simp only [hjlt, ↓reduceDIte]
          exact ih ⟨j, hjlt⟩
        have hmul : ∀ l : List ℕ, ∀ f : ℕ → ℕ, (l.map (fun j => w.sum * f j)).sum = w.sum * (l.map f).sum := by
          intro l f
          induction l with
          | nil => simp
          | cons a as ihl => simp [List.map_cons, List.sum_cons, ihl, mul_add]
        rw [← hmul]
        generalize getNth [] i.val adj = nbrs at hmem
        induction nbrs with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hmem x List.mem_cons_self) (ihx fun y hy => hmem y (List.mem_cons_of_mem x hy))
      exact le_trans hsum_le (le_trans (Nat.mul_le_mul_left _ hst) (le_refl _))
  have hboost_step : ∀ (k : ℕ) (i : ℕ), i < states.length →
      boost ^ k * getNth 0 i w ≤ base ^ k * getNth 0 i ((stepMat adj)^[3 * k] w) := by
    intro k
    induction k with
    | zero => intro i _; simp
    | succ k ih =>
      intro i hi
      have hstep1 : boost * getNth 0 i w ≤ base * getNth 0 i ((stepMat adj)^[3] w) := by
        have hv3 := allPairs_getNth (fun x y => decide (base * x ≥ boost * y)) 0 0 hokW
          (by rw [stepMat_length]; omega : i < (stepMat adj (stepMat adj (stepMat adj w))).length)
        simp only [decide_eq_true_eq] at hv3
        exact hv3
      have hmono3 : getNth 0 i ((stepMat adj)^[3] (w.map (boost ^ k * ·))) ≤
          getNth 0 i ((stepMat adj)^[3] (((stepMat adj)^[3 * k] w).map (base ^ k * ·))) := by
        refine stepMat_iter_mono adj hadj_len.symm hbounds ?_ (fun j hj => ?_) 3 i hi
        · simp only [List.length_map, stepMat_iter_length]
          split_ifs <;> omega
        · have hwj : j < w.length := by omega
          have hiterj : j < ((stepMat adj)^[3 * k] w).length := by
            rw [stepMat_iter_length]; split_ifs <;> omega
          rw [getNth_map _ w j hwj, getNth_map _ ((stepMat adj)^[3 * k] w) j hiterj]
          exact ih j hj
      rw [stepMat_iter_scale, stepMat_iter_scale] at hmono3
      have hleft : getNth 0 i (((stepMat adj)^[3] w).map (boost ^ k * ·)) =
          boost ^ k * getNth 0 i ((stepMat adj)^[3] w) :=
        getNth_map _ ((stepMat adj)^[3] w) i (by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, stepMat_length]; omega)
      have hright : getNth 0 i (((stepMat adj)^[3] ((stepMat adj)^[3 * k] w)).map (base ^ k * ·)) =
          base ^ k * getNth 0 i ((stepMat adj)^[3 * (k + 1)] w) := by
        have hli : i < ((stepMat adj)^[3] ((stepMat adj)^[3 * k] w)).length := by
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, stepMat_length]; omega
        rw [getNth_map _ _ i hli, ← Function.iterate_add_apply (stepMat adj) 3 (3 * k) w,
            show 3 + 3 * k = 3 * (k + 1) by omega]
      rw [hleft, hright] at hmono3
      calc boost ^ (k + 1) * getNth 0 i w
          = boost ^ k * (boost * getNth 0 i w) := by rw [pow_succ']; ring
        _ ≤ boost ^ k * (base * getNth 0 i ((stepMat adj)^[3] w)) := Nat.mul_le_mul_left _ hstep1
        _ = base * (boost ^ k * getNth 0 i ((stepMat adj)^[3] w)) := by ring
        _ ≤ base * (base ^ k * getNth 0 i ((stepMat adj)^[3 * (k + 1)] w)) := Nat.mul_le_mul_left _ hmono3
        _ = base ^ (k + 1) * getNth 0 i ((stepMat adj)^[3 * (k + 1)] w) := by rw [pow_succ']; ring
  have hcard_rect : Fintype.card (SState R states (3 * m) ⟨0, hpos⟩) ≤
      Fintype.card { v : Rect R (3 * m + 2) // GoodR R (3 * m + 2) v } := by
    refine Fintype.card_le_of_injective (fun x => ⟨x.1, x.2.1⟩) (fun a b h => ?_)
    exact Subtype.ext (Subtype.mk.inj h)
  have h1 := hboost_step m 0 hpos
  have h2 := hC_step (3 * m) ⟨0, hpos⟩
  calc boost ^ m * getNth 0 0 w
      ≤ base ^ m * getNth 0 0 ((stepMat adj)^[3 * m] w) := h1
    _ ≤ base ^ m * (w.sum * Fintype.card (SState R states (3 * m) ⟨0, hpos⟩)) := Nat.mul_le_mul_left _ h2
    _ = base ^ m * w.sum * Fintype.card (SState R states (3 * m) ⟨0, hpos⟩) := by ring
    _ ≤ base ^ m * w.sum * Fintype.card { v : Rect R (3 * m + 2) // GoodR R (3 * m + 2) v } :=
        Nat.mul_le_mul_left _ hcard_rect

lemma not_recurrence_of_checkStep3 {R boost base : ℕ} {states : List (ℕ × ℕ)} {adj : List (List ℕ)} {w : List ℕ}
    (hchk : checkStep3 R boost base states adj w = true) (hpos : 0 < states.length)
    (hbase : 0 < base) (hgap : 10 * base < boost)
    (hrec : ∃ C0, ∀ C, C0 ≤ C →
      Fintype.card { v : Rect R C // GoodR R C v } =
        10 * Fintype.card { v : Rect R (C - 3) // GoodR R (C - 3) v }) : False := by
  have hw0 : 0 < getNth 0 0 w := by
    have h0 := hchk
    dsimp [checkStep3] at h0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    exact h0.1.1.2
  obtain ⟨C0, hC0⟩ := hrec
  let m0 := C0 / 3 + 1
  have hrec_iter : ∀ k : ℕ,
      Fintype.card { v : Rect R (3 * (m0 + k) + 2) // GoodR R (3 * (m0 + k) + 2) v } =
        10 ^ k * Fintype.card { v : Rect R (3 * m0 + 2) // GoodR R (3 * m0 + 2) v } := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : C0 ≤ 3 * (m0 + (k + 1)) + 2 := by omega
      have hstep := hC0 (3 * (m0 + (k + 1)) + 2) hk
      have hsub : 3 * (m0 + (k + 1)) + 2 - 3 = 3 * (m0 + k) + 2 := by omega
      rw [hsub] at hstep
      rw [hstep, ih, pow_succ']
      ring
  have hle : ∀ k : ℕ, boost ^ k * (boost ^ m0 * getNth 0 0 w) ≤
      (10 * base) ^ k * (base ^ m0 * w.sum * Fintype.card { v : Rect R (3 * m0 + 2) // GoodR R (3 * m0 + 2) v }) := by
    intro k
    have hlb := walkCount_lower_bound hchk hpos (m0 + k)
    rw [hrec_iter k] at hlb
    calc boost ^ k * (boost ^ m0 * getNth 0 0 w)
        = boost ^ (m0 + k) * getNth 0 0 w := by rw [← mul_assoc, ← pow_add, Nat.add_comm k m0]
      _ ≤ base ^ (m0 + k) * w.sum * (10 ^ k * Fintype.card { v : Rect R (3 * m0 + 2) // GoodR R (3 * m0 + 2) v }) := hlb
      _ = (10 * base) ^ k * (base ^ m0 * w.sum * Fintype.card { v : Rect R (3 * m0 + 2) // GoodR R (3 * m0 + 2) v }) := by
          rw [pow_add, mul_pow]; ring
  exact pow_gap_contradiction (by omega) hgap (Nat.mul_pos (Nat.pow_pos (by omega)) hw0) hle

lemma not_recurrence_R1 (hrec : ∃ C0, ∀ C, C0 ≤ C →
    Fintype.card { v : Rect 1 C // GoodR 1 C v } =
      10 * Fintype.card { v : Rect 1 (C - 3) // GoodR 1 (C - 3) v }) : False := by
  have hcard1 : ∀ C : ℕ, Fintype.card { v : Rect 1 C // GoodR 1 C v } = 4 ^ C := by
    intro C
    have heq : ∀ v : Rect 1 C, GoodR 1 C v := fun v =>
      ⟨fun {i} hi => by omega, fun {i} hi => by omega⟩
    let e : { v : Rect 1 C // GoodR 1 C v } ≃ Rect 1 C :=
      ⟨Subtype.val, fun v => ⟨v, heq v⟩, fun _ => rfl, fun _ => rfl⟩
    simp [Fintype.card_congr e]
  obtain ⟨C0, hC0⟩ := hrec
  have h := hC0 (C0 + 3) (by omega)
  simp only [Nat.add_sub_cancel, hcard1] at h
  have hpow : 4 ^ (C0 + 3) = 64 * 4 ^ C0 := by ring
  have hpos : 0 < 4 ^ C0 := by positivity
  omega

end

end ObstructionLe5

section
open Classical

/-- Exact `1 ≤ R ≤ 5` obstruction: no `C0` exists from which `T R C = 10 * T R (C - 3)` holds eventually. -/
theorem recurrence_fails_le5 {R : ℕ} (hR1 : 1 ≤ R) (hR5 : R ≤ 5) :
    ¬ ∃ C0, ∀ C, C0 ≤ C → T R C = 10 * T R (C - 3) := by
  intro ⟨C0, hC0⟩
  have hrec : ∃ C0, ∀ C, C0 ≤ C →
      Fintype.card { v : Rect R C // GoodR R C v } =
        10 * Fintype.card { v : Rect R (C - 3) // GoodR R (C - 3) v } := by
    refine ⟨C0, fun C hC => ?_⟩
    have h := hC0 C hC
    rwa [T_eq_card_goodR, T_eq_card_goodR] at h
  interval_cases R
  · exact ObstructionLe5.not_recurrence_R1 hrec
  · exact ObstructionLe5.not_recurrence_of_checkStep3 ObstructionLe5.chk2
      (List.length_pos_of_ne_nil (by intro h; cases h)) (by decide) (by decide) hrec
  · exact ObstructionLe5.not_recurrence_of_checkStep3 ObstructionLe5.chk3
      (List.length_pos_of_ne_nil (by intro h; cases h)) (by decide) (by decide) hrec
  · exact ObstructionLe5.not_recurrence_of_checkStep3 ObstructionLe5.chk4
      (List.length_pos_of_ne_nil (by intro h; cases h)) (by decide) (by decide) hrec
  · exact ObstructionLe5.not_recurrence_of_checkStep3 ObstructionLe5.chk5
      (List.length_pos_of_ne_nil (by intro h; cases h)) (by decide) (by decide) hrec

end

end OMA.S_oeis_a206206
