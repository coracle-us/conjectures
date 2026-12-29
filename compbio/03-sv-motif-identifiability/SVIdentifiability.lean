/-
  SVIdentifiability.lean
  ======================
  Self-contained, zero-Mathlib Lean 4 (4.33.1 compatible, Prelude/Init only)
  formalization of Problem #3:
    Exact Combinatorial (δ, ε)-SV Identifiability Theory, Inverted-LCR (NAHR)
    Homologous-Breakpoint Symmetry, Cross-SV Confusion (Inversion vs. Paired Indel
    & Tandem Duplication vs. Insertion), and Dichromatic Symmetry Breaking.

  Compliance & Hygiene:
    - 0 imports (pure Lean 4 Init kernel foundations)
    - 0 sorry / admit / axiom / unsafe / native_decide
-/

namespace SVIdentifiability

/-! ## 1. Exact Linear ε-Proximity & Self-Contained Structural List Lemmas -/

/-- Exact integer ε-proximity: `|x - y| ≤ eps` expressed linearly without casts. -/
def epsClose (x y eps : Int) : Prop :=
  x - y ≤ eps ∧ y - x ≤ eps

/-- Absolute value on `Int` for explicit equivalence verification. -/
def absInt (x : Int) : Int :=
  if x < 0 then -x else x

theorem epsClose_iff_abs (x y eps : Int) :
    epsClose x y eps ↔ absInt (x - y) ≤ eps := by
  unfold epsClose absInt
  split <;> omega

theorem epsClose_refl (x eps : Int) (heps : 0 ≤ eps) : epsClose x x eps := by
  unfold epsClose
  exact ⟨by omega, by omega⟩

theorem epsClose_symm (x y eps : Int) (h : epsClose x y eps) : epsClose y x eps := by
  unfold epsClose at *
  exact ⟨h.2, h.1⟩

/-- Structural list reversal (`5' ↔ 3'` reversal on canonical interval/color sequences). -/
def revList : List α → List α
  | [] => []
  | x :: xs => revList xs ++ [x]

theorem list_append_nil : (xs : List α) → xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (list_append_nil xs)

theorem list_append_assoc : (xs ys zs : List α) → (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (list_append_assoc xs ys zs)

theorem revList_append : (xs ys : List α) → revList (xs ++ ys) = revList ys ++ revList xs
  | [], ys => Eq.symm (list_append_nil (revList ys))
  | x :: xs, ys =>
    calc revList (x :: (xs ++ ys))
      _ = revList (xs ++ ys) ++ [x] := rfl
      _ = (revList ys ++ revList xs) ++ [x] := by rw [revList_append xs ys]
      _ = revList ys ++ (revList xs ++ [x]) := list_append_assoc (revList ys) (revList xs) [x]
      _ = revList ys ++ revList (x :: xs) := rfl

theorem revList_involutive : (xs : List α) → revList (revList xs) = xs
  | [] => rfl
  | x :: xs =>
    calc revList (revList xs ++ [x])
      _ = revList [x] ++ revList (revList xs) := revList_append (revList xs) [x]
      _ = x :: revList (revList xs) := rfl
      _ = x :: xs := congrArg (x :: ·) (revList_involutive xs)

theorem length_append : (xs ys : List α) → (xs ++ ys).length = xs.length + ys.length
  | [], _ => by dsimp; omega
  | _ :: xs, ys => by
    have ih := length_append xs ys
    dsimp
    omega

theorem revList_length : (xs : List α) → (revList xs).length = xs.length
  | [] => rfl
  | x :: xs => by
    unfold revList
    rw [length_append, revList_length xs]
    rfl

theorem append_eq_append_of_length_eq :
    (xs1 xs2 ys1 ys2 : List α) →
    xs1.length = xs2.length →
    xs1 ++ ys1 = xs2 ++ ys2 →
    xs1 = xs2 ∧ ys1 = ys2
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, [], _, _, hlen, _ => by dsimp at hlen; omega
  | [], _ :: _, _, _, hlen, _ => by dsimp at hlen; omega
  | _ :: xs1, _ :: xs2, ys1, ys2, hlen, h => by
    injection h with hx htl
    have hlen' : xs1.length = xs2.length := by
      dsimp at hlen
      omega
    have ih := append_eq_append_of_length_eq xs1 xs2 ys1 ys2 hlen' htl
    exact ⟨by rw [hx, ih.1], ih.2⟩

/-! ## 2. Colored Interval Barcodes & Unoriented Molecule Equivalence `≈_ε` -/

/-- Observed colored interval map `(C_0, Δ_1, C_1, ..., Δ_r, C_r)` on a linear DNA molecule. -/
structure Barcode where
  colors : List Nat
  deltas : List Int
  deriving Repr, DecidableEq

/-- `5' ↔ 3'` molecule reversal of a canonical double-stranded colored interval map. -/
def Barcode.rev (B : Barcode) : Barcode :=
  { colors := revList B.colors, deltas := revList B.deltas }

theorem Barcode.rev_involutive (B : Barcode) : B.rev.rev = B := by
  cases B with
  | mk cs ds =>
    unfold Barcode.rev
    dsimp
    rw [revList_involutive, revList_involutive]

/-- Pointwise ε-indistinguishability of interval vectors. -/
def deltasClose (eps : Int) : List Int → List Int → Prop
  | [], [] => True
  | d1 :: ds1, d2 :: ds2 => epsClose d1 d2 eps ∧ deltasClose eps ds1 ds2
  | _, _ => False

theorem deltasClose_refl (eps : Int) (heps : 0 ≤ eps) : (ds : List Int) → deltasClose eps ds ds
  | [] => True.intro
  | d :: ds => ⟨epsClose_refl d eps heps, deltasClose_refl eps heps ds⟩

theorem deltasClose_symm (eps : Int) :
    (ds1 ds2 : List Int) → deltasClose eps ds1 ds2 → deltasClose eps ds2 ds1
  | [], [], _ => True.intro
  | _ :: _, [], h => False.elim h
  | [], _ :: _, h => False.elim h
  | d1 :: ds1, d2 :: ds2, ⟨hd, htl⟩ =>
    ⟨epsClose_symm d1 d2 eps hd, deltasClose_symm eps ds1 ds2 htl⟩

theorem deltasClose_append (eps : Int) :
    (as1 as2 bs1 bs2 : List Int) →
    deltasClose eps as1 as2 →
    deltasClose eps bs1 bs2 →
    deltasClose eps (as1 ++ bs1) (as2 ++ bs2)
  | [], [], _, _, _, hb => hb
  | _ :: _, [], _, _, ha, _ => False.elim ha
  | [], _ :: _, _, _, ha, _ => False.elim ha
  | _ :: as1, _ :: as2, bs1, bs2, ⟨hd, htl⟩, hb =>
    ⟨hd, deltasClose_append eps as1 as2 bs1 bs2 htl hb⟩

theorem deltasClose_append_iff_of_length_eq (eps : Int) :
    (as1 as2 bs1 bs2 : List Int) →
    as1.length = as2.length →
    (deltasClose eps (as1 ++ bs1) (as2 ++ bs2) ↔
     deltasClose eps as1 as2 ∧ deltasClose eps bs1 bs2)
  | [], [], _, _, _ => by
    unfold deltasClose
    exact ⟨fun h => ⟨True.intro, h⟩, fun h => h.2⟩
  | _ :: _, [], _, _, hlen => by dsimp at hlen; omega
  | [], _ :: _, _, _, hlen => by dsimp at hlen; omega
  | _ :: as1, _ :: as2, bs1, bs2, hlen => by
    have hlen' : as1.length = as2.length := by
      dsimp at hlen
      omega
    have ih := deltasClose_append_iff_of_length_eq eps as1 as2 bs1 bs2 hlen'
    constructor
    · intro h
      have ⟨hd, hrest⟩ := h
      have ⟨ha, hb⟩ := ih.mp hrest
      exact ⟨⟨hd, ha⟩, hb⟩
    · intro h
      have ⟨⟨hd, ha⟩, hb⟩ := h
      exact ⟨hd, ih.mpr ⟨ha, hb⟩⟩

theorem deltasClose_rev (eps : Int) :
    (ds1 ds2 : List Int) →
    deltasClose eps ds1 ds2 →
    deltasClose eps (revList ds1) (revList ds2)
  | [], [], _ => True.intro
  | _ :: _, [], h => False.elim h
  | [], _ :: _, h => False.elim h
  | d1 :: ds1, d2 :: ds2, ⟨hd, htl⟩ =>
    deltasClose_append eps (revList ds1) (revList ds2) [d1] [d2]
      (deltasClose_rev eps ds1 ds2 htl)
      ⟨hd, True.intro⟩

/-- Direct-orientation ε-equivalence (`B1 ≈^{dir}_ε B2`). -/
def dirEquiv (eps : Int) (B1 B2 : Barcode) : Prop :=
  B1.colors = B2.colors ∧ deltasClose eps B1.deltas B2.deltas

/-- Unoriented single-molecule ε-indistinguishability (`B1 ≈_ε B2`). -/
def unorientedEquiv (eps : Int) (B1 B2 : Barcode) : Prop :=
  dirEquiv eps B1 B2 ∨ dirEquiv eps B1 B2.rev

theorem dirEquiv_refl (eps : Int) (heps : 0 ≤ eps) (B : Barcode) : dirEquiv eps B B :=
  ⟨rfl, deltasClose_refl eps heps B.deltas⟩

theorem dirEquiv_symm (eps : Int) (B1 B2 : Barcode) (h : dirEquiv eps B1 B2) :
    dirEquiv eps B2 B1 :=
  ⟨Eq.symm h.1, deltasClose_symm eps B1.deltas B2.deltas h.2⟩

theorem dirEquiv_rev (eps : Int) (B1 B2 : Barcode) (h : dirEquiv eps B1 B2) :
    dirEquiv eps B1.rev B2.rev :=
  ⟨congrArg revList h.1, deltasClose_rev eps B1.deltas B2.deltas h.2⟩

/-- Unoriented barcode indistinguishability is reflexive (for `0 ≤ eps`). -/
theorem unorientedEquiv_refl (eps : Int) (heps : 0 ≤ eps) (B : Barcode) :
    unorientedEquiv eps B B :=
  Or.inl (dirEquiv_refl eps heps B)

/-- Unoriented barcode indistinguishability is invariant under `5' ↔ 3'` molecule flip. -/
theorem unorientedEquiv_flip_self (eps : Int) (heps : 0 ≤ eps) (B : Barcode) :
    unorientedEquiv eps B B.rev :=
  Or.inr (by rw [Barcode.rev_involutive]; exact dirEquiv_refl eps heps B)

/-- Unoriented barcode indistinguishability is symmetric. -/
theorem unorientedEquiv_symm (eps : Int) (B1 B2 : Barcode)
    (h : unorientedEquiv eps B1 B2) : unorientedEquiv eps B2 B1 := by
  cases h with
  | inl hdir => exact Or.inl (dirEquiv_symm eps B1 B2 hdir)
  | inr hrev =>
    have hr := dirEquiv_rev eps B1 B2.rev hrev
    rw [Barcode.rev_involutive] at hr
    exact Or.inr (dirEquiv_symm eps B1.rev B2 hr)

/-! ## 3. Theorem A: Exact Inversion Invisibility Criterion (Cases 1, 2, 3 & Boundary Anomalies 4A/4B) -/

/--
  **Theorem A (Case 1 — Zero Internal Clusters):**
  An inversion `Inv(a, b)` containing 0 internal clusters leaves all cluster coordinates
  and colors unchanged, hence is `≈_ε`-invisible for all `eps ≥ 0`.
-/
theorem theoremA_case1_zero_internal
    (eps : Int) (heps : 0 ≤ eps) (B_ref : Barcode) :
    unorientedEquiv eps B_ref B_ref :=
  unorientedEquiv_refl eps heps B_ref

/--
  **Theorem A (Case 2 — Single Internal Cluster Exact Offset Criterion):**
  In the δ-boundary-separated, flank-anchored regime with 1 internal cluster at `zInt ∈ (a, b)`
  (offsets `u = zInt - a` and `v = b - zInt`), `Inv(a, b)` maps `zInt ↦ a + b - zInt`.
  Direct-orientation aliasing holds **if and only if** `|u - v| ≤ ε`.
-/
theorem theoremA_case2_one_internal_iff
    (cLeft cRight : List Nat) (cInt : Nat)
    (dLeft dRight : List Int)
    (zL zInt zR a b eps : Int) (heps : 0 ≤ eps) :
    dirEquiv eps
      { colors := cLeft ++ [cInt] ++ cRight
        deltas := dLeft ++ [(a + b - zInt) - zL, zR - (a + b - zInt)] ++ dRight }
      { colors := cLeft ++ [cInt] ++ cRight
        deltas := dLeft ++ [zInt - zL, zR - zInt] ++ dRight }
    ↔ epsClose (zInt - a) (b - zInt) eps := by
  unfold dirEquiv
  have hL := deltasClose_append_iff_of_length_eq eps dLeft dLeft
    ([(a + b - zInt) - zL, zR - (a + b - zInt)] ++ dRight)
    ([zInt - zL, zR - zInt] ++ dRight) rfl
  have hM := deltasClose_append_iff_of_length_eq eps
    [(a + b - zInt) - zL, zR - (a + b - zInt)]
    [zInt - zL, zR - zInt] dRight dRight rfl
  constructor
  · intro h
    have ⟨_, hdel⟩ := h
    dsimp at hdel
    rw [List.append_assoc, List.append_assoc] at hdel
    have ⟨_, hrest⟩ := hL.mp hdel
    have ⟨hmid, _⟩ := hM.mp hrest
    unfold deltasClose epsClose at hmid
    have ⟨⟨h1a, h1b⟩, _⟩ := hmid
    unfold epsClose
    exact ⟨by omega, by omega⟩
  · intro huv
    unfold epsClose at huv
    refine ⟨rfl, ?_⟩
    dsimp
    rw [List.append_assoc, List.append_assoc]
    apply hL.mpr
    refine ⟨deltasClose_refl eps heps dLeft, ?_⟩
    apply hM.mpr
    refine ⟨?_, deltasClose_refl eps heps dRight⟩
    unfold deltasClose epsClose
    exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, True.intro⟩⟩

/--
  **Theorem A (Case 3 — General `m ≥ 2` Internal Clusters Exact Palindrome & Offset Criterion):**
  For any `m ≥ 2` internal clusters with internal colors `cInt`, internal intervals `dInt`,
  leftmost internal coordinate `zFirst`, rightmost internal coordinate `zLast`, and arbitrary
  flanking chromosome `(cLeft, dLeft, zL)` and `(zR, cRight, dRight)` (`0 ≤ eps`),
  `Inv(a, b)` satisfies `B_inv ≈^{dir}_ε B_ref` **if and only if**:
    1. `revList cInt = cInt` (color palindromicity),
    2. `deltasClose eps (revList dInt) dInt` (internal interval ε-palindromicity), and
    3. `|v_L - v_R| ≤ ε` where `v_L = zFirst - a` and `v_R = b - zLast`.
-/
theorem theoremA_case3_general_m_internal_iff
    (cLeft cInt cRight : List Nat)
    (dLeft dInt dRight : List Int)
    (zL zFirst zLast zR a b eps : Int) (heps : 0 ≤ eps) :
    dirEquiv eps
      { colors := cLeft ++ (revList cInt ++ cRight)
        deltas := dLeft ++ ([(a + b - zLast) - zL] ++ (revList dInt ++ ([zR - (a + b - zFirst)] ++ dRight))) }
      { colors := cLeft ++ (cInt ++ cRight)
        deltas := dLeft ++ ([zFirst - zL] ++ (dInt ++ ([zR - zLast] ++ dRight))) }
    ↔ (revList cInt = cInt ∧
       deltasClose eps (revList dInt) dInt ∧
       epsClose (zFirst - a) (b - zLast) eps) := by
  unfold dirEquiv
  have hlen_cInt : (revList cInt).length = cInt.length := revList_length cInt
  have hlen_dInt : (revList dInt).length = dInt.length := revList_length dInt
  have hD1 := deltasClose_append_iff_of_length_eq eps dLeft dLeft
    ([(a + b - zLast) - zL] ++ (revList dInt ++ ([zR - (a + b - zFirst)] ++ dRight)))
    ([zFirst - zL] ++ (dInt ++ ([zR - zLast] ++ dRight))) rfl
  have hD2 := deltasClose_append_iff_of_length_eq eps
    [(a + b - zLast) - zL] [zFirst - zL]
    (revList dInt ++ ([zR - (a + b - zFirst)] ++ dRight))
    (dInt ++ ([zR - zLast] ++ dRight)) rfl
  have hD3 := deltasClose_append_iff_of_length_eq eps
    (revList dInt) dInt
    ([zR - (a + b - zFirst)] ++ dRight)
    ([zR - zLast] ++ dRight) hlen_dInt
  have hD4 := deltasClose_append_iff_of_length_eq eps
    [zR - (a + b - zFirst)] [zR - zLast] dRight dRight rfl
  constructor
  · intro ⟨hcol, hdel⟩
    have ⟨_, hcol_rest⟩ := append_eq_append_of_length_eq cLeft cLeft
      (revList cInt ++ cRight) (cInt ++ cRight) rfl hcol
    have ⟨hc_pal, _⟩ := append_eq_append_of_length_eq (revList cInt) cInt
      cRight cRight hlen_cInt hcol_rest
    have ⟨_, hd_rest1⟩ := hD1.mp hdel
    have ⟨hbL, hd_rest2⟩ := hD2.mp hd_rest1
    have ⟨hd_pal, _⟩ := hD3.mp hd_rest2
    unfold deltasClose epsClose at hbL
    have ⟨⟨hb1, hb2⟩, _⟩ := hbL
    refine ⟨hc_pal, hd_pal, ?_⟩
    unfold epsClose
    exact ⟨by omega, by omega⟩
  · intro ⟨hc_pal, hd_pal, hv⟩
    unfold epsClose at hv
    refine ⟨by rw [hc_pal], ?_⟩
    apply hD1.mpr
    refine ⟨deltasClose_refl eps heps dLeft, ?_⟩
    apply hD2.mpr
    refine ⟨?_, ?_⟩
    · unfold deltasClose epsClose
      exact ⟨⟨by omega, by omega⟩, True.intro⟩
    · apply hD3.mpr
      refine ⟨hd_pal, ?_⟩
      apply hD4.mpr
      refine ⟨?_, deltasClose_refl eps heps dRight⟩
      unfold deltasClose epsClose
      exact ⟨⟨by omega, by omega⟩, True.intro⟩

/-! ### Case 4A & 4B: Explicit Boundary-Coalescence Anomaly Witnesses -/

/-- Exact 3-channel bitwise OR on `{0..7}` using primitive `Nat` arithmetic. -/
def bitOr3 (a b : Nat) : Nat :=
  (if a % 2 == 1 || b % 2 == 1 then 1 else 0) +
  (if (a / 2) % 2 == 1 || (b / 2) % 2 == 1 then 2 else 0) +
  (if (a / 4) % 2 == 1 || (b / 4) % 2 == 1 then 4 else 0)

/-- Exact integer single-linkage δ-clustering returning `(sum_coords, site_count, bitmask)` per cluster. -/
def coalesceAux (delta : Int) (curPos curSum : Int) (curCnt curMask : Nat) :
    List (Int × Nat) → List (Int × Nat × Nat)
  | [] => [(curSum, curCnt, curMask)]
  | (x, m) :: rest =>
    if x - curPos < delta then
      coalesceAux delta x (curSum + x) (curCnt + 1) (bitOr3 curMask m) rest
    else
      (curSum, curCnt, curMask) :: coalesceAux delta x x 1 m rest

def coalesceRaw (delta : Int) : List (Int × Nat) → List (Int × Nat × Nat)
  | [] => []
  | (x, m) :: rest => coalesceAux delta x x 1 m rest

/--
  **Theorem A (Case 4A — Zero-Observed-Label Boundary-Splitting Witness):**
  For `δ = 1000`, `a = 2500`, `b = 4500`, raw sites `[(2000, 1), (2800, 1), (8000, 1)]`
  coalesce pre-inversion into 2 clusters (at centroids `4800/2 = 2400 < a` and `8000 > b`,
  so **zero** observed cluster centroids lie inside `[a, b]`), yet post-inversion
  `[(2000, 1), (4200, 1), (8000, 1)]` splits into **3** clusters (`2 ≠ 3`).
-/
theorem theoremA_case4A_zero_observed_label_split :
    coalesceRaw 1000 [(2000, 1), (2800, 1), (8000, 1)] = [(4800, 2, 1), (8000, 1, 1)] ∧
    coalesceRaw 1000 [(2000, 1), (4200, 1), (8000, 1)] = [(2000, 1, 1), (4200, 1, 1), (8000, 1, 1)] ∧
    (coalesceRaw 1000 [(2000, 1), (2800, 1), (8000, 1)]).length ≠
      (coalesceRaw 1000 [(2000, 1), (4200, 1), (8000, 1)]).length := by
  decide

/--
  **Theorem A (Case 4B — Exact `ε = 0` Coalescence Hiding of an Asymmetric 2-Color Inversion):**
  For `δ = 1000`, `ε = 0`, `a = 2000`, `b = 3200`, internal sites
  `[(2200, 1), (2500, 1), (3100, 2)]` violate every non-coalescent invisibility condition
  (`v_L = 200 ≠ v_R = 100`, intervals `[300, 600] ≠ [600, 300]`, colors `[1, 1, 2] ≠ [2, 1, 1]`),
  yet boundary bridging with flanking sites `(1900, 1)` and `(3300, 1)` yields the
  **exact same** post-coalescence cluster list `[(13000, 5, 3), (10000, 1, 1)]`!
-/
theorem theoremA_case4B_asymmetric_2color_hidden :
    coalesceRaw 1000 [(1900, 1), (2200, 1), (2500, 1), (3100, 2), (3300, 1), (10000, 1)] =
    coalesceRaw 1000 [(1900, 1), (2100, 2), (2700, 1), (3000, 1), (3300, 1), (10000, 1)] := by
  decide

/-! ## 4. Theorem B: Human Inverted-LCR (NAHR) Symmetry & Dichromatic Separation -/

/-- Nucleotide alphabet for double-stranded DNA sequence-level NAHR proofs. -/
inductive Base where
  | A | C | G | T
  deriving Repr, DecidableEq

/-- Watson-Crick base complement. -/
def wcComp : Base → Base
  | .A => .T
  | .T => .A
  | .C => .G
  | .G => .C

theorem wcComp_involutive : (b : Base) → wcComp (wcComp b) = b
  | .A => rfl
  | .C => rfl
  | .G => rfl
  | .T => rfl

def mapComp : List Base → List Base
  | [] => []
  | b :: bs => wcComp b :: mapComp bs

theorem mapComp_append : (xs ys : List Base) → mapComp (xs ++ ys) = mapComp xs ++ mapComp ys
  | [], _ => rfl
  | b :: xs, ys => congrArg (wcComp b :: ·) (mapComp_append xs ys)

theorem mapComp_revList : (xs : List Base) → mapComp (revList xs) = revList (mapComp xs)
  | [] => rfl
  | b :: xs => by
    show mapComp (revList xs ++ [b]) = revList (mapComp xs) ++ [wcComp b]
    rw [mapComp_append, mapComp_revList xs]
    rfl

theorem mapComp_involutive : (xs : List Base) → mapComp (mapComp xs) = xs
  | [] => rfl
  | b :: xs => by
    show wcComp (wcComp b) :: mapComp (mapComp xs) = b :: xs
    rw [wcComp_involutive b, mapComp_involutive xs]

/-- Exact DNA reverse complement `rc(S)`. -/
def rcSeq (s : List Base) : List Base :=
  revList (mapComp s)

theorem rcSeq_append (xs ys : List Base) : rcSeq (xs ++ ys) = rcSeq ys ++ rcSeq xs := by
  unfold rcSeq
  rw [mapComp_append, revList_append]

theorem rcSeq_involutive (xs : List Base) : rcSeq (rcSeq xs) = xs := by
  unfold rcSeq
  rw [mapComp_revList, revList_involutive, mapComp_involutive]

/--
  **Theorem B.1a (Exact DNA-Sequence NAHR Homologous-Breakpoint `t`-Invariance):**
  Let `G = F_L · R · C · rc(R) · F_R` with `R = R_1 · R_2` split at ANY homologous
  crossover offset `t = |R_1|`. Because `rc(R_1 · R_2) = rc(R_2) · rc(R_1)`, inverting
  the homologous span `R_2 · C · rc(R_2)` yields `F_L · R · rc(C) · rc(R) · F_R`
  **nucleotide-for-nucleotide identically, independent of `t`**!
-/
theorem theoremB_nahr_sequence_invariance
    (FL R1 R2 C FR : List Base) :
    FL ++ (R1 ++ (rcSeq (R2 ++ (C ++ rcSeq R2)) ++ (rcSeq R1 ++ FR))) =
    FL ++ ((R1 ++ R2) ++ (rcSeq C ++ (rcSeq (R1 ++ R2) ++ FR))) := by
  rw [rcSeq_append R2 (C ++ rcSeq R2)]
  rw [rcSeq_append C (rcSeq R2)]
  rw [rcSeq_involutive R2]
  rw [rcSeq_append R1 R2]
  simp only [list_append_assoc]

/--
  **Theorem B.1b (NAHR Zero Breakpoint-Offset Asymmetry `v_L = v_R`):**
  For any canonical motif site at offset `u` inside LCR `R` (`x_L = L0 + u`) and its
  exact Watson-Crick mirror site in `rc(R)` (`x_R = L0 + 2*LR + LC - u`), ANY homologous
  breakpoint pair `a = L0 + t`, `b = L0 + 2*LR + LC - t` satisfies
  `v_L = x_L - a = u - t = b - x_R = v_R` identically (`|v_L - v_R| = 0 ≤ ε`).
-/
theorem theoremB_nahr_zero_offset_asymmetry
    (L0 LR LC u t eps : Int) (heps : 0 ≤ eps) :
    ((L0 + u) - (L0 + t)) = ((L0 + 2 * LR + LC - t) - (L0 + 2 * LR + LC - u)) ∧
    epsClose ((L0 + u) - (L0 + t)) ((L0 + 2 * LR + LC - t) - (L0 + 2 * LR + LC - u)) eps := by
  refine ⟨by omega, ?_⟩
  unfold epsClose
  exact ⟨by omega, by omega⟩

/-! ## 5. Dichromatic Separation Theorem, Cross-SV Confusion (Theorem C) & Pooling Non-Monotonicity -/

/--
  Predicate modeling Theorem C.1: `B_alt` aliases within `ε` (in direct orientation) to
  some unlabeled flanking paired indel `(Del, Ins)` on `B_ref` preserving all internal
  intervals and all colors while modifying only the two core-flanking intervals.
-/
def aliasesFlankingPairedIndel
    (eps : Int) (cLeft cCore cRight : List Nat)
    (dLeft dCore dRight : List Int)
    (B_alt : Barcode) : Prop :=
  ∃ dFlankL' dFlankR' : Int,
    dirEquiv eps B_alt
      { colors := cLeft ++ (cCore ++ cRight)
        deltas := dLeft ++ ([dFlankL'] ++ (dCore ++ ([dFlankR'] ++ dRight))) }

/--
  **Theorem B.2a (Monochromatic 2-Site Universal Blindness at Symmetric Offsets):**
  For EVERY single-color (`c = 1`) panel (color `col`), ANY 2-site core spacing `Δ_1 = y2 - y1`,
  and ANY core with `|v_L - v_R| ≤ ε`, the 2-site inversion is 100% ε-aliased to the reference!
-/
theorem monochromatic_two_site_blind_when_symmetric
    (cLeft cRight : List Nat) (col : Nat)
    (dLeft dRight : List Int)
    (zL y1 y2 zR a b eps : Int)
    (heps : 0 ≤ eps)
    (h_sym : epsClose (y1 - a) (b - y2) eps) :
    unorientedEquiv eps
      { colors := cLeft ++ ([col, col] ++ cRight)
        deltas := dLeft ++ ([(a + b - y2) - zL] ++ ([(a + b - y1) - (a + b - y2)] ++ ([zR - (a + b - y1)] ++ dRight))) }
      { colors := cLeft ++ ([col, col] ++ cRight)
        deltas := dLeft ++ ([y1 - zL] ++ ([y2 - y1] ++ ([zR - y2] ++ dRight))) } := by
  have h_mid : (a + b - y1) - (a + b - y2) = y2 - y1 := by omega
  left
  rw [h_mid]
  have h_gen := theoremA_case3_general_m_internal_iff
    cLeft [col, col] cRight dLeft [y2 - y1] dRight zL y1 y2 zR a b eps heps
  exact h_gen.mpr ⟨rfl, ⟨epsClose_refl (y2 - y1) eps heps, True.intro⟩, h_sym⟩

/--
  **Theorem C.1 & B.2b (Monochromatic 2-Site Universal Indel/Reference Confusion for ALL `(v_L, v_R)`):**
  Even when `|v_L - v_R| > ε` (arbitrary asymmetric breakpoints!), EVERY monochromatic (`c = 1`)
  2-site inversion aliases at **exact `ε = 0` (and all `ε ≥ 0`)** to an unlabeled flanking
  paired indel `(Ins, Del)` on `B_ref`!
-/
theorem monochromatic_two_site_always_confused_with_paired_indel
    (cLeft cRight : List Nat) (col : Nat)
    (dLeft dRight : List Int)
    (zL y1 y2 zR a b eps : Int) (heps : 0 ≤ eps) :
    aliasesFlankingPairedIndel eps cLeft [col, col] cRight dLeft [y2 - y1] dRight
      { colors := cLeft ++ ([col, col] ++ cRight)
        deltas := dLeft ++ ([(a + b - y2) - zL] ++ ([(a + b - y1) - (a + b - y2)] ++ ([zR - (a + b - y1)] ++ dRight))) } := by
  refine ⟨(a + b - y2) - zL, zR - (a + b - y1), ?_⟩
  have h_mid : (a + b - y1) - (a + b - y2) = y2 - y1 := by omega
  unfold dirEquiv
  refine ⟨rfl, ?_⟩
  rw [h_mid]
  exact deltasClose_refl eps heps _

/--
  **Theorem B.2c (The 2-Site Dichromatic Separation Theorem):**
  Let a 2-site core carry distinct colors `col1 ≠ col2` (`c ≥ 2`) on an anchored molecule
  with asymmetric flanking endpoint colors `cAnchorL :: cMidL` and `cMidR ++ [cAnchorR]`
  (`cAnchorL ≠ cAnchorR`, preventing whole-molecule `5' ↔ 3'` flip).
  Then for **ALL** spacings `y1, y2`, **ALL** breakpoints `(a, b)`, and **ALL** `ε ≥ 0`:
    1. `B_inv` is **never** unoriented-ε-aliased to `B_ref`, AND
    2. `B_inv` **never** aliases to ANY unlabeled flanking paired indel `(Del, Ins)`!
-/
theorem dichromatic_two_site_always_identifiable
    (cAnchorL cAnchorR col1 col2 : Nat)
    (cMidL cMidR : List Nat)
    (dLeft dRight : List Int)
    (zL y1 y2 zR a b eps : Int)
    (h_anch : cAnchorL ≠ cAnchorR)
    (h_dichrom : col1 ≠ col2) :
    ¬ unorientedEquiv eps
      { colors := (cAnchorL :: cMidL) ++ ([col2, col1] ++ (cMidR ++ [cAnchorR]))
        deltas := dLeft ++ ([(a + b - y2) - zL] ++ ([(a + b - y1) - (a + b - y2)] ++ ([zR - (a + b - y1)] ++ dRight))) }
      { colors := (cAnchorL :: cMidL) ++ ([col1, col2] ++ (cMidR ++ [cAnchorR]))
        deltas := dLeft ++ ([y1 - zL] ++ ([y2 - y1] ++ ([zR - y2] ++ dRight))) } ∧
    ¬ aliasesFlankingPairedIndel eps (cAnchorL :: cMidL) [col1, col2] (cMidR ++ [cAnchorR])
      dLeft [y2 - y1] dRight
      { colors := (cAnchorL :: cMidL) ++ ([col2, col1] ++ (cMidR ++ [cAnchorR]))
        deltas := dLeft ++ ([(a + b - y2) - zL] ++ ([(a + b - y1) - (a + b - y2)] ++ ([zR - (a + b - y1)] ++ dRight))) } := by
  have h_not_dir_col :
      (cAnchorL :: cMidL) ++ ([col2, col1] ++ (cMidR ++ [cAnchorR])) ≠
      (cAnchorL :: cMidL) ++ ([col1, col2] ++ (cMidR ++ [cAnchorR])) := by
    intro heq
    have ⟨_, hrest⟩ := append_eq_append_of_length_eq
      (cAnchorL :: cMidL) (cAnchorL :: cMidL)
      ([col2, col1] ++ (cMidR ++ [cAnchorR]))
      ([col1, col2] ++ (cMidR ++ [cAnchorR])) rfl heq
    injection hrest with h12 _
    exact h_dichrom (Eq.symm h12)
  have h_not_rev_col :
      (cAnchorL :: cMidL) ++ ([col2, col1] ++ (cMidR ++ [cAnchorR])) ≠
      revList ((cAnchorL :: cMidL) ++ ([col1, col2] ++ (cMidR ++ [cAnchorR]))) := by
    intro heq
    have h_rev_head :
        revList ((cAnchorL :: cMidL) ++ ([col1, col2] ++ (cMidR ++ [cAnchorR]))) =
        cAnchorR :: (revList cMidR ++ ([col2, col1] ++ (revList cMidL ++ [cAnchorL]))) := by
      rw [revList_append (cAnchorL :: cMidL)]
      rw [revList_append [col1, col2]]
      rw [revList_append cMidR [cAnchorR]]
      rw [list_append_assoc (revList [cAnchorR] ++ revList cMidR) (revList [col1, col2]) (revList (cAnchorL :: cMidL))]
      rw [list_append_assoc (revList [cAnchorR]) (revList cMidR) (revList [col1, col2] ++ revList (cAnchorL :: cMidL))]
      rfl
    rw [h_rev_head] at heq
    injection heq with hfirst _
    exact h_anch hfirst
  refine ⟨?_, ?_⟩
  · intro hun
    cases hun with
    | inl hdir => exact h_not_dir_col hdir.1
    | inr hrev => exact h_not_rev_col hrev.1
  · intro ⟨_, _, hdir⟩
    exact h_not_dir_col hdir.1

/--
  **Theorem C.2 (Zero-Site Tandem Duplication vs. Unlabeled Insertion Exact Aliasing):**
  A 0-site tandem duplication `Dup(a, b)` inside interval `Δ_k` (expanding `Δ_k ↦ Δ_k + (b - a)`)
  aliases in direct orientation to an unlabeled insertion of length `L_ins` inside the same
  interval (`Δ_k ↦ Δ_k + L_ins`) **if and only if** `|L_ins - (b - a)| ≤ ε`.
-/
theorem theoremC2_zero_site_dup_vs_unlabeled_ins_iff
    (cAll : List Nat) (dLeft dRight : List Int)
    (deltaK a b L_ins eps : Int) (heps : 0 ≤ eps) :
    dirEquiv eps
      { colors := cAll, deltas := dLeft ++ ([deltaK + (b - a)] ++ dRight) }
      { colors := cAll, deltas := dLeft ++ ([deltaK + L_ins] ++ dRight) }
    ↔ epsClose L_ins (b - a) eps := by
  unfold dirEquiv
  have h1 := deltasClose_append_iff_of_length_eq eps dLeft dLeft
    ([deltaK + (b - a)] ++ dRight) ([deltaK + L_ins] ++ dRight) rfl
  have h2 := deltasClose_append_iff_of_length_eq eps
    [deltaK + (b - a)] [deltaK + L_ins] dRight dRight rfl
  constructor
  · intro ⟨_, hdel⟩
    have ⟨_, hr1⟩ := h1.mp hdel
    have ⟨hmid, _⟩ := h2.mp hr1
    unfold deltasClose epsClose at hmid
    have ⟨⟨ha, hb⟩, _⟩ := hmid
    unfold epsClose
    exact ⟨by omega, by omega⟩
  · intro hL
    unfold epsClose at hL
    refine ⟨rfl, ?_⟩
    apply h1.mpr
    refine ⟨deltasClose_refl eps heps dLeft, ?_⟩
    apply h2.mpr
    refine ⟨?_, deltasClose_refl eps heps dRight⟩
    unfold deltasClose epsClose
    exact ⟨⟨by omega, by omega⟩, True.intro⟩

/--
  **Theorem B.3 (Monochromatic Pooling Non-Monotonicity Theorem):**
  Explicit anchored locus (`zL = 0` color 1, `a = 1000`, `b = 11000`, `zR = 25000` color 1,
  tail label at `27000`, `ε = 50`) with Motif 1 hitting `y1 = 3000` and Motif 2 hitting `y2 = 9000`:
    - Motif 1 alone (`c = 1`) IS detectable against `B_ref`,
    - Motif 2 alone (`c = 1`) IS detectable against `B_ref`,
    - Pooling `{Motif 1, Motif 2}` into **1 color (`c = 1`)** becomes **BLIND (`unorientedEquiv 0`)**,
    - Labeling `{Motif 1, Motif 2}` in **2 colors (`c = 2`)** restores **100% identifiability**!
-/
theorem monochromatic_pooling_non_monotonicity :
    ¬ unorientedEquiv 50
        { colors := [1, 1, 1, 1], deltas := [9000, 16000, 2000] }
        { colors := [1, 1, 1, 1], deltas := [3000, 22000, 2000] } ∧
    ¬ unorientedEquiv 50
        { colors := [1, 1, 1, 1], deltas := [3000, 22000, 2000] }
        { colors := [1, 1, 1, 1], deltas := [9000, 16000, 2000] } ∧
    unorientedEquiv 0
        { colors := [1, 1, 1, 1, 1], deltas := [3000, 6000, 16000, 2000] }
        { colors := [1, 1, 1, 1, 1], deltas := [3000, 6000, 16000, 2000] } ∧
    ¬ unorientedEquiv 50
        { colors := [1, 2, 1, 1, 1], deltas := [3000, 6000, 16000, 2000] }
        { colors := [1, 1, 2, 1, 1], deltas := [3000, 6000, 16000, 2000] } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    cases h with
    | inl hd =>
      have ⟨_, ⟨⟨h1, _⟩, _⟩⟩ := hd
      omega
    | inr hr =>
      change dirEquiv 50
        { colors := [1, 1, 1, 1], deltas := [9000, 16000, 2000] }
        { colors := [1, 1, 1, 1], deltas := [2000, 22000, 3000] } at hr
      have ⟨_, ⟨⟨h1, _⟩, _⟩⟩ := hr
      omega
  · intro h
    cases h with
    | inl hd =>
      have ⟨_, ⟨⟨_, h2⟩, _⟩⟩ := hd
      omega
    | inr hr =>
      change dirEquiv 50
        { colors := [1, 1, 1, 1], deltas := [3000, 22000, 2000] }
        { colors := [1, 1, 1, 1], deltas := [2000, 16000, 9000] } at hr
      have ⟨_, ⟨⟨h1, _⟩, _⟩⟩ := hr
      omega
  · exact unorientedEquiv_refl 0 (by omega) _
  · intro h
    cases h with
    | inl hd =>
      have hcol : ([1, 2, 1, 1, 1] : List Nat) = [1, 1, 2, 1, 1] := hd.1
      nomatch hcol
    | inr hr =>
      have hcol : ([1, 2, 1, 1, 1] : List Nat) = [1, 1, 2, 1, 1] := hr.1
      nomatch hcol

end SVIdentifiability
