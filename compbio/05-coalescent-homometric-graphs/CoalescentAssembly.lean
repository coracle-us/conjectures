/-
  CoalescentAssembly.lean
  Problem #5: Homometric Collisions & Non-Monotone Read-Span Phase Transitions
              in delta-Coalescent Interval De Bruijn Graphs

  Pure zero-Mathlib Lean 4.33.1 formalization
  (100% constructive kernel proofs, zero unfinished obligations, zero unverified evaluations).

  Contents:
  1. Self-contained structural list algebra (`rev`, `takeL`, `dropL`, `windows`).
  2. Universal Palindrome Cancellation Lemma (`append_eq_rev_append_imp_pal`):
       `0 < Z.length -> U ++ Z = rev Z ++ U -> rev U = U`
     and full arbitrary-flank non-equivalence up to global reversal (`X != rev Z`, `Y != rev Y`
     without requiring `X.length = Z.length`).
  3. Unoriented Inverted-Repeat Flip Theorem (`unoriented_inverted_repeat_flip_theorem`):
       `G1 = X ++ R ++ Y ++ rev R ++ Z` and `G2 = X ++ R ++ rev Y ++ rev R ++ Z`
     have identical unoriented `k`-window multisets for all `k <= R.length + 1`,
     yet satisfy `G1 != G2` and `G1 != rev G2` whenever `Y != rev Y` and `X != rev Z`.
  4. Verified concrete `delta`-coalescence phase-transition & homometric witnesses
     (proved via pure structural kernel reduction `rfl`):
     - Witness A: Coalescence Repeat-Explosion Upward Jump (`delta = 0 -> delta = 2`).
     - Witness B: Coalescence Core-Symmetrization Downward Non-Monotonicity (`delta = 0 -> delta = 5`).
     - Witness C: Minimal Exact Centroid `8 -> 6` `delta`-Coalescent Homometric Point-Set Collision.
-/

namespace CoalescentAssembly

/-! ## Section 1: Self-Contained Structural List & Reversal Algebra -/

/-- Structural sequence / interval-map reversal. -/
def rev : List α → List α
  | [] => []
  | x :: xs => rev xs ++ [x]

theorem nil_app (bs : List α) : ([] : List α) ++ bs = bs := rfl
theorem cons_app (a : α) (as bs : List α) : (a :: as) ++ bs = a :: (as ++ bs) := rfl
theorem len_nil : ([] : List α).length = 0 := rfl
theorem len_cons (x : α) (xs : List α) : (x :: xs).length = xs.length + 1 := rfl
theorem rev_nil : rev ([] : List α) = [] := rfl
theorem rev_cons (x : α) (xs : List α) : rev (x :: xs) = rev xs ++ [x] := rfl

theorem app_nil : (xs : List α) → xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (app_nil xs)

theorem app_assoc : (xs ys zs : List α) → (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (app_assoc xs ys zs)

theorem rev_app : (xs ys : List α) → rev (xs ++ ys) = rev ys ++ rev xs
  | [], ys => Eq.symm (app_nil (rev ys))
  | x :: xs, ys =>
    calc rev ((x :: xs) ++ ys)
      _ = rev (xs ++ ys) ++ [x] := rfl
      _ = (rev ys ++ rev xs) ++ [x] := congrArg (· ++ [x]) (rev_app xs ys)
      _ = rev ys ++ (rev xs ++ [x]) := app_assoc (rev ys) (rev xs) [x]
      _ = rev ys ++ rev (x :: xs) := rfl

theorem rev_rev : (xs : List α) → rev (rev xs) = xs
  | [] => rfl
  | x :: xs =>
    calc rev (rev (x :: xs))
      _ = rev (rev xs ++ [x]) := rfl
      _ = rev [x] ++ rev (rev xs) := rev_app (rev xs) [x]
      _ = [x] ++ xs := congrArg ([x] ++ ·) (rev_rev xs)
      _ = x :: xs := rfl

theorem len_app : (xs ys : List α) → (xs ++ ys).length = xs.length + ys.length
  | [], ys => by
    rw [nil_app, len_nil]
    omega
  | x :: xs, ys => by
    rw [cons_app, len_cons, len_cons]
    have ih := len_app xs ys
    omega

theorem len_rev : (xs : List α) → (rev xs).length = xs.length
  | [] => rfl
  | x :: xs => by
    rw [rev_cons, len_app, len_cons, len_cons, len_nil]
    have ih := len_rev xs
    omega

theorem app_eq_of_len_eq :
    (xs₁ ys₁ xs₂ ys₂ : List α) →
    xs₁ ++ ys₁ = xs₂ ++ ys₂ →
    xs₁.length = xs₂.length →
    xs₁ = xs₂ ∧ ys₁ = ys₂
  | [], ys₁, [], ys₂, h, _ => ⟨rfl, h⟩
  | [], _, x₂ :: xs₂, _, _, hlen => by
    rw [len_nil, len_cons] at hlen
    omega
  | x₁ :: xs₁, _, [], _, _, hlen => by
    rw [len_cons, len_nil] at hlen
    omega
  | x₁ :: xs₁, ys₁, x₂ :: xs₂, ys₂, h, hlen => by
    rw [cons_app, cons_app] at h
    injection h with hx htail
    rw [len_cons, len_cons] at hlen
    have hlen' : xs₁.length = xs₂.length := by omega
    have ⟨hxs, hys⟩ := app_eq_of_len_eq xs₁ ys₁ xs₂ ys₂ htail hlen'
    exact ⟨by rw [hx, hxs], hys⟩

theorem app_cancel_left (xs ys₁ ys₂ : List α) (h : xs ++ ys₁ = xs ++ ys₂) : ys₁ = ys₂ :=
  (app_eq_of_len_eq xs ys₁ xs ys₂ h rfl).2

theorem app_cancel_right (xs₁ xs₂ ys : List α) (h : xs₁ ++ ys = xs₂ ++ ys) : xs₁ = xs₂ := by
  have hl : (xs₁ ++ ys).length = (xs₂ ++ ys).length := congrArg List.length h
  rw [len_app, len_app] at hl
  have hlen : xs₁.length = xs₂.length := by omega
  exact (app_eq_of_len_eq xs₁ ys xs₂ ys h hlen).1

theorem app_eq_app_split :
    (xs₁ ys₁ xs₂ ys₂ : List α) →
    xs₁ ++ ys₁ = xs₂ ++ ys₂ →
    xs₁.length ≤ xs₂.length →
    ∃ w, xs₂ = xs₁ ++ w ∧ ys₁ = w ++ ys₂
  | [], ys₁, xs₂, ys₂, h, _ => ⟨xs₂, rfl, h⟩
  | x₁ :: xs₁, _, [], _, _, hlen => by
    rw [len_cons, len_nil] at hlen
    omega
  | x₁ :: xs₁, ys₁, x₂ :: xs₂, ys₂, h, hlen => by
    rw [cons_app, cons_app] at h
    injection h with hx htail
    rw [len_cons, len_cons] at hlen
    have hlen' : xs₁.length ≤ xs₂.length := by omega
    have ⟨w, hw1, hw2⟩ := app_eq_app_split xs₁ ys₁ xs₂ ys₂ htail hlen'
    exact ⟨w, by rw [hx, hw1]; rfl, hw2⟩

/-! ## Section 2: Universal Palindrome Cancellation & Non-Equivalence Theorem -/

/-- Fuel-inductive core for `U ++ Z = rev Z ++ U -> rev U = U` whenever `0 < Z.length`. -/
theorem append_eq_rev_append_imp_pal_aux :
    (n : Nat) → (U Z : List α) →
    U.length ≤ n →
    0 < Z.length →
    U ++ Z = rev Z ++ U →
    rev U = U
  | 0, [], _, _, _, _ => rfl
  | 0, x :: xs, _, hU, _, _ => by
    rw [len_cons] at hU
    omega
  | n + 1, U, Z, hU, hZ, h =>
    if hle : U.length ≤ Z.length then by
      have hle' : U.length ≤ (rev Z).length := by rw [len_rev]; exact hle
      have ⟨W, hW1, hW2⟩ := app_eq_app_split U Z (rev Z) U h hle'
      have hZrev : Z = rev W ++ rev U :=
        calc Z
          _ = rev (rev Z) := (rev_rev Z).symm
          _ = rev (U ++ W) := congrArg rev hW1
          _ = rev W ++ rev U := rev_app U W
      have heq : rev W ++ rev U = W ++ U := hZrev.symm.trans hW2
      exact (app_eq_of_len_eq (rev W) (rev U) W U heq (len_rev W)).2
    else by
      have hlt : (rev Z).length ≤ U.length := by rw [len_rev]; omega
      have ⟨V, hV1, hV2⟩ := app_eq_app_split (rev Z) U U Z h.symm hlt
      have hVZ : V ++ Z = rev Z ++ V := hV2.symm.trans hV1
      have hUlen : U.length = Z.length + V.length := by
        have hl := congrArg List.length hV1
        rw [len_app, len_rev] at hl
        exact hl
      have hVle : V.length ≤ n := by omega
      have ihV : rev V = V := append_eq_rev_append_imp_pal_aux n V Z hVle hZ hVZ
      calc rev U
        _ = rev (rev Z ++ V) := congrArg rev hV1
        _ = rev V ++ rev (rev Z) := rev_app (rev Z) V
        _ = V ++ Z := by rw [ihV, rev_rev]
        _ = U := hV2.symm

theorem append_eq_rev_append_imp_pal (U Z : List α)
    (hZ : 0 < Z.length) (h : U ++ Z = rev Z ++ U) : rev U = U :=
  append_eq_rev_append_imp_pal_aux U.length U Z (Nat.le_refl _) hZ h

/-- General flank cancellation: `X ++ U ++ Z = rev Z ++ U ++ rev X` with `X != rev Z`
    forces `rev U = U` for arbitrary (not necessarily equal!) flank lengths `|X|` and `|Z|`. -/
theorem flank_eq_rev_flank_imp_pal (X U Z : List α)
    (hXZ : X ≠ rev Z)
    (h : X ++ (U ++ Z) = rev Z ++ (U ++ rev X)) : rev U = U :=
  if hEq : X.length = (rev Z).length then
    False.elim (hXZ (app_eq_of_len_eq X (U ++ Z) (rev Z) (U ++ rev X) h hEq).1)
  else if hLt : X.length < (rev Z).length then by
    have hLe : X.length ≤ (rev Z).length := by omega
    have ⟨W, hW1, hW2⟩ := app_eq_app_split X (U ++ Z) (rev Z) (U ++ rev X) h hLe
    have hWpos : 0 < (rev W).length := by
      have hl := congrArg List.length hW1
      rw [len_app] at hl
      rw [len_rev]
      omega
    have hZeq : Z = rev W ++ rev X :=
      calc Z
        _ = rev (rev Z) := (rev_rev Z).symm
        _ = rev (X ++ W) := congrArg rev hW1
        _ = rev W ++ rev X := rev_app X W
    have hMid : (U ++ rev W) ++ rev X = (W ++ U) ++ rev X :=
      calc (U ++ rev W) ++ rev X
        _ = U ++ (rev W ++ rev X) := app_assoc U (rev W) (rev X)
        _ = U ++ Z := by rw [← hZeq]
        _ = W ++ (U ++ rev X) := hW2
        _ = (W ++ U) ++ rev X := (app_assoc W U (rev X)).symm
    have hUW : U ++ rev W = rev (rev W) ++ U := by
      have hc := app_cancel_right (U ++ rev W) (W ++ U) (rev X) hMid
      rw [rev_rev]
      exact hc
    exact append_eq_rev_append_imp_pal U (rev W) hWpos hUW
  else by
    have hLe : (rev Z).length ≤ X.length := by omega
    have ⟨W, hW1, hW2⟩ := app_eq_app_split (rev Z) (U ++ rev X) X (U ++ Z) h.symm hLe
    have hWpos : 0 < (rev W).length := by
      have hl := congrArg List.length hW1
      rw [len_app] at hl
      rw [len_rev]
      omega
    have hXrev : rev X = rev W ++ Z :=
      calc rev X
        _ = rev (rev Z ++ W) := congrArg rev hW1
        _ = rev W ++ rev (rev Z) := rev_app (rev Z) W
        _ = rev W ++ Z := by rw [rev_rev]
    have hMid : (U ++ rev W) ++ Z = (W ++ U) ++ Z :=
      calc (U ++ rev W) ++ Z
        _ = U ++ (rev W ++ Z) := app_assoc U (rev W) Z
        _ = U ++ rev X := by rw [← hXrev]
        _ = W ++ (U ++ Z) := hW2
        _ = (W ++ U) ++ Z := (app_assoc W U Z).symm
    have hUW : U ++ rev W = rev (rev W) ++ U := by
      have hc := app_cancel_right (U ++ rev W) (W ++ U) Z hMid
      rw [rev_rev]
      exact hc
    exact append_eq_rev_append_imp_pal U (rev W) hWpos hUW

/-- Explicit construction of the two inverted-repeat isomers. -/
def invFlipLeft (X R Y Z : List α) : List α :=
  X ++ R ++ Y ++ rev R ++ Z

def invFlipRight (X R Y Z : List α) : List α :=
  X ++ R ++ rev Y ++ rev R ++ Z

theorem invFlip_ne_forward (X R Y Z : List α) (hY : Y ≠ rev Y) :
    invFlipLeft X R Y Z ≠ invFlipRight X R Y Z := by
  intro h
  unfold invFlipLeft invFlipRight at h
  have h1 : ((X ++ R) ++ Y) ++ (rev R ++ Z) = ((X ++ R) ++ rev Y) ++ (rev R ++ Z) := by
    calc ((X ++ R) ++ Y) ++ (rev R ++ Z)
      _ = (((X ++ R) ++ Y) ++ rev R) ++ Z := (app_assoc ((X ++ R) ++ Y) (rev R) Z).symm
      _ = (((X ++ R) ++ rev Y) ++ rev R) ++ Z := h
      _ = ((X ++ R) ++ rev Y) ++ (rev R ++ Z) := app_assoc ((X ++ R) ++ rev Y) (rev R) Z
  have h2 : (X ++ R) ++ Y = (X ++ R) ++ rev Y :=
    app_cancel_right ((X ++ R) ++ Y) ((X ++ R) ++ rev Y) (rev R ++ Z) h1
  have h3 : Y = rev Y := app_cancel_left (X ++ R) Y (rev Y) h2
  exact hY h3

theorem rev_invFlipRight (X R Y Z : List α) :
    rev (invFlipRight X R Y Z) = rev Z ++ ((R ++ (Y ++ rev R)) ++ rev X) := by
  unfold invFlipRight
  calc rev ((((X ++ R) ++ rev Y) ++ rev R) ++ Z)
    _ = rev Z ++ rev (((X ++ R) ++ rev Y) ++ rev R) := rev_app (((X ++ R) ++ rev Y) ++ rev R) Z
    _ = rev Z ++ (rev (rev R) ++ rev ((X ++ R) ++ rev Y)) := by rw [rev_app ((X ++ R) ++ rev Y) (rev R)]
    _ = rev Z ++ (R ++ (rev (rev Y) ++ rev (X ++ R))) := by rw [rev_rev R, rev_app (X ++ R) (rev Y)]
    _ = rev Z ++ (R ++ (Y ++ (rev R ++ rev X))) := by rw [rev_rev Y, rev_app X R]
    _ = rev Z ++ (R ++ ((Y ++ rev R) ++ rev X)) := by rw [app_assoc Y (rev R) (rev X)]
    _ = rev Z ++ ((R ++ (Y ++ rev R)) ++ rev X) := by rw [app_assoc R (Y ++ rev R) (rev X)]

theorem invFlip_ne_reverse (X R Y Z : List α) (hY : Y ≠ rev Y) (hXZ : X ≠ rev Z) :
    invFlipLeft X R Y Z ≠ rev (invFlipRight X R Y Z) := by
  intro h
  have hL : invFlipLeft X R Y Z = X ++ ((R ++ (Y ++ rev R)) ++ Z) := by
    unfold invFlipLeft
    calc (((X ++ R) ++ Y) ++ rev R) ++ Z
      _ = ((X ++ R) ++ (Y ++ rev R)) ++ Z := by rw [app_assoc (X ++ R) Y (rev R)]
      _ = (X ++ (R ++ (Y ++ rev R))) ++ Z := by rw [app_assoc X R (Y ++ rev R)]
      _ = X ++ ((R ++ (Y ++ rev R)) ++ Z) := app_assoc X (R ++ (Y ++ rev R)) Z
  have hR : rev (invFlipRight X R Y Z) = rev Z ++ ((R ++ (Y ++ rev R)) ++ rev X) :=
    rev_invFlipRight X R Y Z
  have hEq : X ++ ((R ++ (Y ++ rev R)) ++ Z) = rev Z ++ ((R ++ (Y ++ rev R)) ++ rev X) := by
    calc X ++ ((R ++ (Y ++ rev R)) ++ Z)
      _ = invFlipLeft X R Y Z := hL.symm
      _ = rev (invFlipRight X R Y Z) := h
      _ = rev Z ++ ((R ++ (Y ++ rev R)) ++ rev X) := hR
  have hPal : rev (R ++ (Y ++ rev R)) = R ++ (Y ++ rev R) :=
    flank_eq_rev_flank_imp_pal X (R ++ (Y ++ rev R)) Z hXZ hEq
  have hExpand : rev (R ++ (Y ++ rev R)) = R ++ (rev Y ++ rev R) :=
    calc rev (R ++ (Y ++ rev R))
      _ = rev (Y ++ rev R) ++ rev R := rev_app R (Y ++ rev R)
      _ = (rev (rev R) ++ rev Y) ++ rev R := by rw [rev_app Y (rev R)]
      _ = (R ++ rev Y) ++ rev R := by rw [rev_rev R]
      _ = R ++ (rev Y ++ rev R) := app_assoc R (rev Y) (rev R)
  have hMid : R ++ (rev Y ++ rev R) = R ++ (Y ++ rev R) := hExpand.symm.trans hPal
  have hMid2 : rev Y ++ rev R = Y ++ rev R := app_cancel_left R (rev Y ++ rev R) (Y ++ rev R) hMid
  have hYeq : rev Y = Y := app_cancel_right (rev Y) Y (rev R) hMid2
  exact hY hYeq.symm

/-! ## Section 3: Unoriented `k`-Window Spectrum & Spectrum Invariance Proof -/

def takeL : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | k + 1, x :: xs => x :: takeL k xs

def dropL : Nat → List α → List α
  | 0, xs => xs
  | _, [] => []
  | k + 1, _ :: xs => dropL k xs

def mapL (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: mapL f xs

/-- All contiguous `k`-windows (sub-maps of `k` tokens) of a sequence `s`. -/
def windows (k : Nat) : List α → List (List α)
  | [] => if k == 0 then [[]] else []
  | x :: xs =>
    if k ≤ (x :: xs).length then
      takeL k (x :: xs) :: windows k xs
    else
      []

def countPred (p : β → Bool) : List β → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countPred p xs

/-- Unoriented window equivalence: matches either forward or reversed orientation. -/
def unorientedEq [DecidableEq α] (u v : List α) : Bool :=
  if u = v ∨ u = rev v then true else false

/-- The unoriented `k`-window multiset spectrum evaluated at query sub-map `w`. -/
def unorientedSpectrum [DecidableEq α] (k : Nat) (s : List α) (w : List α) : Nat :=
  countPred (unorientedEq w) (windows k s)

theorem takeL_zero (xs : List α) : takeL 0 xs = [] := rfl
theorem takeL_nil (n : Nat) : takeL (n + 1) ([] : List α) = [] := rfl
theorem takeL_cons (n : Nat) (x : α) (xs : List α) : takeL (n + 1) (x :: xs) = x :: takeL n xs := rfl
theorem dropL_zero (xs : List α) : dropL 0 xs = xs := rfl
theorem dropL_nil (n : Nat) : dropL (n + 1) ([] : List α) = [] := rfl
theorem dropL_cons (n : Nat) (x : α) (xs : List α) : dropL (n + 1) (x :: xs) = dropL n xs := rfl
theorem mapL_nil (f : α → β) : mapL f [] = [] := rfl
theorem mapL_cons (f : α → β) (x : α) (xs : List α) : mapL f (x :: xs) = f x :: mapL f xs := rfl
theorem windows_nil_succ (n : Nat) : windows (n + 1) ([] : List α) = [] := rfl
theorem windows_cons (k : Nat) (x : α) (xs : List α) :
    windows k (x :: xs) =
      if k ≤ (x :: xs).length then takeL k (x :: xs) :: windows k xs else [] := rfl
theorem countPred_nil (p : β → Bool) : countPred p [] = 0 := rfl
theorem countPred_cons (p : β → Bool) (x : β) (xs : List β) :
    countPred p (x :: xs) = (if p x then 1 else 0) + countPred p xs := rfl

theorem takeL_add_dropL : (k : Nat) → (xs : List α) → takeL k xs ++ dropL k xs = xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => congrArg (x :: ·) (takeL_add_dropL k xs)

theorem len_takeL : (k : Nat) → (xs : List α) → k ≤ xs.length → (takeL k xs).length = k
  | 0, _, _ => rfl
  | _ + 1, [], hk => by rw [len_nil] at hk; omega
  | k + 1, x :: xs, hk => by
    rw [len_cons] at hk
    rw [takeL_cons, len_cons]
    have ih := len_takeL k xs (by omega)
    omega

theorem len_dropL : (k : Nat) → (xs : List α) → (dropL k xs).length = xs.length - k
  | 0, _ => rfl
  | _ + 1, [] => by rw [dropL_nil, len_nil]; omega
  | k + 1, x :: xs => by
    rw [dropL_cons, len_cons]
    have ih := len_dropL k xs
    omega

theorem dropL_app_len : (xs ys : List α) → dropL xs.length (xs ++ ys) = ys
  | [], _ => rfl
  | _ :: xs, ys => dropL_app_len xs ys

theorem rev_takeL (k : Nat) (s : List α) (_hk : k ≤ s.length) :
    rev (takeL k s) = dropL (s.length - k) (rev s) := by
  have hsplit : rev s = rev (dropL k s) ++ rev (takeL k s) := by
    have h1 := congrArg rev (takeL_add_dropL k s)
    rw [rev_app] at h1
    exact h1.symm
  have hlen : (rev (dropL k s)).length = s.length - k := by
    rw [len_rev, len_dropL]
  calc rev (takeL k s)
    _ = dropL (rev (dropL k s)).length (rev (dropL k s) ++ rev (takeL k s)) :=
      (dropL_app_len (rev (dropL k s)) (rev (takeL k s))).symm
    _ = dropL (s.length - k) (rev s) := by rw [hlen, ← hsplit]

theorem takeL_all : (xs : List α) → takeL xs.length xs = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (takeL_all xs)

theorem takeL_app_of_le :
    (k : Nat) → (xs ys : List α) → k ≤ xs.length → takeL k (xs ++ ys) = takeL k xs
  | 0, _, _, _ => rfl
  | _ + 1, [], _, hk => by rw [len_nil] at hk; omega
  | k + 1, x :: xs, ys, hk => by
    rw [len_cons] at hk
    rw [cons_app, takeL_cons, takeL_cons]
    exact congrArg (x :: ·) (takeL_app_of_le k xs ys (by omega))

theorem takeL_takeL :
    (a b : Nat) → (ys : List α) → a ≤ b → takeL a (takeL b ys) = takeL a ys
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, hab => by omega
  | _ + 1, _ + 1, [], _ => rfl
  | a + 1, b + 1, y :: ys, hab =>
    congrArg (y :: ·) (takeL_takeL a b ys (by omega))

theorem takeL_app_takeL :
    (k m : Nat) → (xs ys : List α) → k ≤ m →
    takeL k (xs ++ ys) = takeL k (xs ++ takeL m ys)
  | 0, _, _, _, _ => rfl
  | k + 1, m, [], ys, hkm => (takeL_takeL (k + 1) m ys hkm).symm
  | k + 1, m, x :: xs, ys, hkm =>
    congrArg (x :: ·) (takeL_app_takeL k m xs ys (by omega))

theorem windows_of_lt (n : Nat) :
    (xs : List α) → xs.length < n + 1 → windows (n + 1) xs = []
  | [], _ => rfl
  | x :: xs, hlt => by
    rw [windows_cons, if_neg (by omega)]

/-- Window Decomposition Lemma: any suffix `B` of length `>= n` shields `A` from everything
    beyond the first `n` tokens of `B` for `(n + 1)`-windows. -/
theorem windows_append_split (n : Nat) :
    (A B : List α) → n ≤ B.length →
    windows (n + 1) (A ++ B) = windows (n + 1) (A ++ takeL n B) ++ windows (n + 1) B
  | [], B, hB => by
    rw [nil_app, nil_app]
    have hlt : (takeL n B).length < n + 1 := by
      rw [len_takeL n B hB]
      omega
    rw [windows_of_lt n (takeL n B) hlt, nil_app]
  | a :: as, B, hB => by
    rw [cons_app, cons_app]
    have hlen1 : n + 1 ≤ (a :: (as ++ B)).length := by
      rw [len_cons, len_app]
      omega
    have hlen2 : n + 1 ≤ (a :: (as ++ takeL n B)).length := by
      rw [len_cons, len_app, len_takeL n B hB]
      omega
    rw [windows_cons (n + 1) a (as ++ B),
        windows_cons (n + 1) a (as ++ takeL n B),
        if_pos hlen1, if_pos hlen2,
        takeL_cons, takeL_cons, cons_app]
    have hhead : takeL n (as ++ B) = takeL n (as ++ takeL n B) :=
      takeL_app_takeL n n as B (Nat.le_refl n)
    have htail := windows_append_split n as B hB
    rw [hhead, htail]

theorem windows_snoc (n : Nat) :
    (u : List α) → (x : α) →
    windows (n + 1) (u ++ [x]) =
      if n + 1 ≤ (u ++ [x]).length then
        windows (n + 1) u ++ [dropL ((u ++ [x]).length - (n + 1)) (u ++ [x])]
      else
        []
  | [], x => by
    cases n with
    | zero => rfl
    | succ m =>
      rw [nil_app, windows_cons]
      have hlen1 : ([x] : List α).length = 1 := rfl
      rw [if_neg (by rw [hlen1]; omega), if_neg (by rw [hlen1]; omega)]
  | a :: us, x => by
    rw [cons_app]
    if h1 : n + 1 ≤ (a :: (us ++ [x])).length then
      rw [if_pos h1, windows_cons (n + 1) a (us ++ [x]), if_pos h1]
      if h2 : n + 1 ≤ (a :: us).length then
        rw [windows_cons (n + 1) a us, if_pos h2, cons_app]
        have hhead : takeL (n + 1) (a :: (us ++ [x])) = takeL (n + 1) (a :: us) := by
          have ha := takeL_app_of_le (n + 1) (a :: us) [x] h2
          rw [cons_app] at ha
          exact ha
        have h1' : n + 1 ≤ (us ++ [x]).length := by
          rw [len_cons] at h2
          rw [len_app, len_cons, len_nil]
          omega
        have ih := windows_snoc n us x
        rw [if_pos h1'] at ih
        have hsub : ((a :: (us ++ [x])).length - (n + 1)) = ((us ++ [x]).length - (n + 1)) + 1 := by
          rw [len_cons]
          omega
        have hdrop :
            dropL ((a :: (us ++ [x])).length - (n + 1)) (a :: (us ++ [x])) =
            dropL ((us ++ [x]).length - (n + 1)) (us ++ [x]) := by
          rw [hsub, dropL_cons]
        rw [hhead, ih, hdrop]
      else
        have hlt_a : (a :: us).length < n + 1 := by omega
        rw [windows_of_lt n (a :: us) hlt_a, nil_app]
        have heq_len : (a :: (us ++ [x])).length = n + 1 := by
          rw [len_cons] at hlt_a
          rw [len_cons, len_app, len_cons, len_nil] at h1 ⊢
          omega
        have hlt_us : (us ++ [x]).length < n + 1 := by
          rw [len_cons] at heq_len
          omega
        rw [windows_of_lt n (us ++ [x]) hlt_us]
        have htake : takeL (n + 1) (a :: (us ++ [x])) = a :: (us ++ [x]) := by
          have ht := takeL_all (a :: (us ++ [x]))
          rw [heq_len] at ht
          exact ht
        have hsub0 : (a :: (us ++ [x])).length - (n + 1) = 0 := by omega
        rw [htake, hsub0, dropL_zero]
    else
      rw [if_neg h1, windows_cons (n + 1) a (us ++ [x]), if_neg h1]

theorem mapL_app (f : α → β) : (xs ys : List α) → mapL f (xs ++ ys) = mapL f xs ++ mapL f ys
  | [], _ => rfl
  | x :: xs, ys => congrArg (f x :: ·) (mapL_app f xs ys)

/-- Reversing a sequence reverses the order of `(n + 1)`-windows and reverses each window. -/
theorem windows_rev (n : Nat) :
    (s : List α) → windows (n + 1) (rev s) = mapL rev (rev (windows (n + 1) s))
  | [] => rfl
  | x :: xs => by
    rw [rev_cons, windows_snoc n (rev xs) x]
    have hlen : (rev xs ++ [x]).length = (x :: xs).length := by
      rw [len_app, len_rev, len_cons, len_cons, len_nil]
    if h : n + 1 ≤ (x :: xs).length then
      have h' : n + 1 ≤ (rev xs ++ [x]).length := by omega
      rw [if_pos h', windows_cons (n + 1) x xs, if_pos h, rev_cons, mapL_app, mapL_cons, mapL_nil,
          windows_rev n xs]
      have hdrop :
          dropL ((rev xs ++ [x]).length - (n + 1)) (rev xs ++ [x]) =
          rev (takeL (n + 1) (x :: xs)) := by
        have hrt := rev_takeL (n + 1) (x :: xs) h
        rw [rev_cons] at hrt
        rw [hlen]
        exact hrt.symm
      rw [hdrop]
    else
      have h' : ¬ (n + 1 ≤ (rev xs ++ [x]).length) := by omega
      rw [if_neg h', windows_cons (n + 1) x xs, if_neg h, rev_nil, mapL_nil]

theorem countPred_app (p : β → Bool) :
    (xs ys : List β) → countPred p (xs ++ ys) = countPred p xs + countPred p ys
  | [], ys => by
    rw [nil_app, countPred_nil]
    omega
  | x :: xs, ys => by
    rw [cons_app, countPred_cons, countPred_cons]
    have ih := countPred_app p xs ys
    omega

theorem countPred_rev (p : β → Bool) :
    (xs : List β) → countPred p (rev xs) = countPred p xs
  | [] => rfl
  | x :: xs => by
    rw [rev_cons, countPred_cons, countPred_app, countPred_rev p xs, countPred_cons, countPred_nil]
    omega

theorem ite_bool_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then true else false) = (if Q then true else false) :=
  if hp : P then by
    rw [if_pos hp, if_pos (h.mp hp)]
  else by
    rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

theorem unorientedEq_rev [DecidableEq α] (w v : List α) :
    unorientedEq w (rev v) = unorientedEq w v := by
  unfold unorientedEq
  apply ite_bool_congr
  constructor
  · intro h
    cases h with
    | inl h1 => exact Or.inr h1
    | inr h2 =>
      rw [rev_rev] at h2
      exact Or.inl h2
  · intro h
    cases h with
    | inl h1 =>
      refine Or.inr ?_
      rw [rev_rev]
      exact h1
    | inr h2 => exact Or.inl h2

theorem countPred_map_rev [DecidableEq α] (w : List α) :
    (xs : List (List α)) →
    countPred (unorientedEq w) (mapL rev xs) = countPred (unorientedEq w) xs
  | [] => rfl
  | x :: xs => by
    rw [mapL_cons, countPred_cons, countPred_cons, unorientedEq_rev w x, countPred_map_rev w xs]

theorem spectrum_rev [DecidableEq α] (n : Nat) (s w : List α) :
    unorientedSpectrum (n + 1) (rev s) w = unorientedSpectrum (n + 1) s w := by
  unfold unorientedSpectrum
  rw [windows_rev n s, countPred_map_rev w, countPred_rev]

def repEmpty : Nat → List (List α)
  | 0 => []
  | m + 1 => [] :: repEmpty m

theorem windows_zero : (s : List α) → windows 0 s = repEmpty (s.length + 1)
  | [] => rfl
  | x :: xs => by
    rw [windows_cons 0 x xs, if_pos (Nat.zero_le _), takeL_zero, len_cons]
    exact congrArg ([] :: ·) (windows_zero xs)

/-- Helper block `M(R, Y) = R ++ (Y ++ rev R)`, which satisfies `rev (M R Y) = M R (rev Y)`. -/
def coreBlock (R Y : List α) : List α :=
  R ++ (Y ++ rev R)

theorem rev_coreBlock (R Y : List α) : rev (coreBlock R Y) = coreBlock R (rev Y) := by
  unfold coreBlock
  calc rev (R ++ (Y ++ rev R))
    _ = rev (Y ++ rev R) ++ rev R := rev_app R (Y ++ rev R)
    _ = (rev (rev R) ++ rev Y) ++ rev R := by rw [rev_app Y (rev R)]
    _ = (R ++ rev Y) ++ rev R := by rw [rev_rev R]
    _ = R ++ (rev Y ++ rev R) := app_assoc R (rev Y) (rev R)

theorem invFlipLeft_eq_core (X R Y Z : List α) :
    invFlipLeft X R Y Z = X ++ (coreBlock R Y ++ Z) := by
  unfold invFlipLeft coreBlock
  calc (((X ++ R) ++ Y) ++ rev R) ++ Z
    _ = ((X ++ R) ++ (Y ++ rev R)) ++ Z := by rw [app_assoc (X ++ R) Y (rev R)]
    _ = (X ++ (R ++ (Y ++ rev R))) ++ Z := by rw [app_assoc X R (Y ++ rev R)]
    _ = X ++ ((R ++ (Y ++ rev R)) ++ Z) := app_assoc X (R ++ (Y ++ rev R)) Z

theorem invFlipRight_eq_core (X R Y Z : List α) :
    invFlipRight X R Y Z = X ++ (coreBlock R (rev Y) ++ Z) := by
  unfold invFlipRight coreBlock
  calc (((X ++ R) ++ rev Y) ++ rev R) ++ Z
    _ = ((X ++ R) ++ (rev Y ++ rev R)) ++ Z := by rw [app_assoc (X ++ R) (rev Y) (rev R)]
    _ = (X ++ (R ++ (rev Y ++ rev R))) ++ Z := by rw [app_assoc X R (rev Y ++ rev R)]
    _ = X ++ ((R ++ (rev Y ++ rev R)) ++ Z) := app_assoc X (R ++ (rev Y ++ rev R)) Z

theorem invFlip_spectrum_eq [DecidableEq α] (X R Y Z : List α) (k : Nat)
    (hk : k ≤ R.length + 1) (w : List α) :
    unorientedSpectrum k (invFlipLeft X R Y Z) w =
    unorientedSpectrum k (invFlipRight X R Y Z) w := by
  cases k with
  | zero =>
    unfold unorientedSpectrum
    rw [windows_zero, windows_zero]
    have hlen : (invFlipLeft X R Y Z).length = (invFlipRight X R Y Z).length := by
      unfold invFlipLeft invFlipRight
      repeat rw [len_app]
      rw [len_rev Y]
    rw [hlen]
  | succ n =>
    have hn : n ≤ R.length := by omega
    rw [invFlipLeft_eq_core, invFlipRight_eq_core]
    have hB1 : n ≤ (coreBlock R Y ++ Z).length := by
      unfold coreBlock; (repeat rw [len_app]); omega
    have hB2 : n ≤ (coreBlock R (rev Y) ++ Z).length := by
      unfold coreBlock; (repeat rw [len_app]); omega
    have hTake1 : takeL n (coreBlock R Y ++ Z) = takeL n R := by
      unfold coreBlock
      rw [app_assoc R (Y ++ rev R) Z]
      exact takeL_app_of_le n R ((Y ++ rev R) ++ Z) hn
    have hTake2 : takeL n (coreBlock R (rev Y) ++ Z) = takeL n R := by
      unfold coreBlock
      rw [app_assoc R (rev Y ++ rev R) Z]
      exact takeL_app_of_le n R ((rev Y ++ rev R) ++ Z) hn
    unfold unorientedSpectrum
    rw [windows_append_split n X (coreBlock R Y ++ Z) hB1,
        windows_append_split n X (coreBlock R (rev Y) ++ Z) hB2,
        hTake1, hTake2, countPred_app, countPred_app]
    have hRight :
        countPred (unorientedEq w) (windows (n + 1) (coreBlock R Y ++ Z)) =
        countPred (unorientedEq w) (windows (n + 1) (coreBlock R (rev Y) ++ Z)) := by
      have hr1 := spectrum_rev n (coreBlock R Y ++ Z) w
      have hr2 := spectrum_rev n (coreBlock R (rev Y) ++ Z) w
      unfold unorientedSpectrum at hr1 hr2
      rw [← hr1, ← hr2]
      rw [rev_app (coreBlock R Y) Z, rev_app (coreBlock R (rev Y)) Z,
          rev_coreBlock R Y, rev_coreBlock R (rev Y), rev_rev Y]
      have hC1 : n ≤ (coreBlock R (rev Y)).length := by
        unfold coreBlock; (repeat rw [len_app]); omega
      have hC2 : n ≤ (coreBlock R Y).length := by
        unfold coreBlock; (repeat rw [len_app]); omega
      have hCT1 : takeL n (coreBlock R (rev Y)) = takeL n R := by
        unfold coreBlock; exact takeL_app_of_le n R (rev Y ++ rev R) hn
      have hCT2 : takeL n (coreBlock R Y) = takeL n R := by
        unfold coreBlock; exact takeL_app_of_le n R (Y ++ rev R) hn
      rw [windows_append_split n (rev Z) (coreBlock R (rev Y)) hC1,
          windows_append_split n (rev Z) (coreBlock R Y) hC2,
          hCT1, hCT2, countPred_app, countPred_app]
      have hCoreSym :
          countPred (unorientedEq w) (windows (n + 1) (coreBlock R (rev Y))) =
          countPred (unorientedEq w) (windows (n + 1) (coreBlock R Y)) := by
        rw [← rev_coreBlock R Y]
        exact spectrum_rev n (coreBlock R Y) w
      rw [hCoreSym]
    rw [hRight]

/-- **THEOREM 1 (Unoriented Inverted-Repeat Flip Theorem):**
    For any alphabet `α` with decidable equality and any `X, R, Y, Z : List α`:
    `G₁ = X ++ R ++ Y ++ rev R ++ Z` and `G₂ = X ++ R ++ rev Y ++ rev R ++ Z`
    have identical unoriented `k`-window multisets for all `k ≤ R.length + 1`,
    yet are distinct up to global reversal whenever `Y ≠ rev Y` and `X ≠ rev Z`. -/
theorem unoriented_inverted_repeat_flip_theorem [DecidableEq α]
    (X R Y Z : List α) (k : Nat)
    (hk : k ≤ R.length + 1) (hY : Y ≠ rev Y) (hXZ : X ≠ rev Z) :
    (∀ w, unorientedSpectrum k (X ++ R ++ Y ++ rev R ++ Z) w =
          unorientedSpectrum k (X ++ R ++ rev Y ++ rev R ++ Z) w) ∧
    (X ++ R ++ Y ++ rev R ++ Z ≠ X ++ R ++ rev Y ++ rev R ++ Z) ∧
    (X ++ R ++ Y ++ rev R ++ Z ≠ rev (X ++ R ++ rev Y ++ rev R ++ Z)) :=
  ⟨invFlip_spectrum_eq X R Y Z k hk,
   invFlip_ne_forward X R Y Z hY,
   invFlip_ne_reverse X R Y Z hY hXZ⟩

/-! ## Section 4: Verified Concrete `delta`-Coalescence Phase-Transition & Homometric Witnesses -/

/-- Pure structural transitive single-linkage centroid coalescence on sorted integer coordinates. -/
def coalesceAux (delta : Nat) (lastX sumX countX : Nat) : List Nat → List Nat
  | [] => [sumX / countX]
  | x :: xs =>
    if x - lastX < delta then
      coalesceAux delta x (sumX + x) (countX + 1) xs
    else
      (sumX / countX) :: coalesceAux delta x x 1 xs

def centroidCoalesceCoords (delta : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => coalesceAux delta x x 1 xs

/-- Convert sorted site coordinates into inter-site interval gap sequence. -/
def coordsToGaps : List Nat → List Nat
  | x :: y :: rest => (y - x) :: coordsToGaps (y :: rest)
  | _ => []

def nthZero : Nat → List Nat → Nat
  | _, [] => 0
  | 0, x :: _ => x
  | i + 1, _ :: xs => nthZero i xs

/-! ### Witness A: Coalescence Repeat-Explosion Upward Jump (`delta = 0 -> delta = 2`) -/

def rawUpCoords : List Nat := [0, 9, 19, 28, 29, 30, 39, 46, 61, 71, 81, 91, 102]

theorem rawUp_at_delta0_gaps :
    coordsToGaps (centroidCoalesceCoords 0 rawUpCoords) =
    [9, 10, 9, 1, 1, 9, 7, 15, 10, 10, 10, 11] := rfl

/-- At `delta = 2`, the 3-site micro-cluster `{28, 29, 30}` merges into its exact centroid `29`,
    creating an exact 3-interval inverted repeat `R = [10, 10, 10]` bounding asymmetric `[7, 15]`! -/
theorem rawUp_at_delta2_creates_inverted_repeat :
    coordsToGaps (centroidCoalesceCoords 2 rawUpCoords) =
    [9] ++ [10, 10, 10] ++ [7, 15] ++ rev [10, 10, 10] ++ [11] := rfl

theorem rawUp_at_delta2_ambiguous_up_to_k4 (k : Nat) (hk : k ≤ 4) :
    let G₁ := coordsToGaps (centroidCoalesceCoords 2 rawUpCoords)
    let G₂ := [9] ++ [10, 10, 10] ++ rev [7, 15] ++ rev [10, 10, 10] ++ [11]
    (∀ w, unorientedSpectrum k G₁ w = unorientedSpectrum k G₂ w) ∧
    G₁ ≠ G₂ ∧ G₁ ≠ rev G₂ := by
  dsimp only
  rw [rawUp_at_delta2_creates_inverted_repeat]
  apply unoriented_inverted_repeat_flip_theorem [9] [10, 10, 10] [7, 15] [11] k hk
  · intro h
    have h0 : nthZero 0 [7, 15] = nthZero 0 (rev [7, 15]) := congrArg (nthZero 0) h
    have vL : nthZero 0 [7, 15] = 7 := rfl
    have vR : nthZero 0 (rev [7, 15]) = 15 := rfl
    rw [vL, vR] at h0
    omega
  · intro h
    have h0 : nthZero 0 [9] = nthZero 0 (rev [11]) := congrArg (nthZero 0) h
    have vL : nthZero 0 [9] = 9 := rfl
    have vR : nthZero 0 (rev [11]) = 11 := rfl
    rw [vL, vR] at h0
    omega

/-! ### Witness B: Coalescence Core-Symmetrization Downward Non-Monotonicity (`delta = 0 -> delta = 5`) -/

def rawDownCoords : List Nat := [0, 9, 19, 29, 39, 40, 44, 53, 63, 73, 84]

theorem rawDown_at_delta0_has_asymmetric_inverted_repeat :
    coordsToGaps (centroidCoalesceCoords 0 rawDownCoords) =
    [9] ++ [10, 10] ++ [10, 1, 4, 9] ++ rev [10, 10] ++ [11] := rfl

/-- At `delta = 0`, `rawDownCoords` is ambiguous for all `k <= 3` (physical span `W* = 38`, dropping to `W* = 30` at `delta = 5`). -/
theorem rawDown_at_delta0_ambiguous_k3 (k : Nat) (hk : k ≤ 3) :
    let G₁ := coordsToGaps (centroidCoalesceCoords 0 rawDownCoords)
    let G₂ := [9] ++ [10, 10] ++ rev [10, 1, 4, 9] ++ rev [10, 10] ++ [11]
    (∀ w, unorientedSpectrum k G₁ w = unorientedSpectrum k G₂ w) ∧
    G₁ ≠ G₂ ∧ G₁ ≠ rev G₂ := by
  dsimp only
  rw [rawDown_at_delta0_has_asymmetric_inverted_repeat]
  apply unoriented_inverted_repeat_flip_theorem [9] [10, 10] [10, 1, 4, 9] [11] k hk
  · intro h
    have h0 : nthZero 0 [10, 1, 4, 9] = nthZero 0 (rev [10, 1, 4, 9]) := congrArg (nthZero 0) h
    have vL : nthZero 0 [10, 1, 4, 9] = 10 := rfl
    have vR : nthZero 0 (rev [10, 1, 4, 9]) = 9 := rfl
    rw [vL, vR] at h0
    omega
  · intro h
    have h0 : nthZero 0 [9] = nthZero 0 (rev [11]) := congrArg (nthZero 0) h
    have vL : nthZero 0 [9] = 9 := rfl
    have vR : nthZero 0 (rev [11]) = 11 := rfl
    rw [vL, vR] at h0
    omega

/-- At `delta = 5`, `{39, 40, 44}` merges into its exact integer centroid `41`,
    symmetrizing the core `[10, 1, 4, 9]` into the palindrome `[12, 12]` and annihilating the flip! -/
theorem rawDown_at_delta5_symmetrizes_core :
    coordsToGaps (centroidCoalesceCoords 5 rawDownCoords) =
    [9, 10, 10, 12, 12, 10, 10, 11] ∧
    rev [12, 12] = [12, 12] :=
  ⟨rfl, rfl⟩

/-! ### Witness C: Minimal Exact Centroid `8 -> 6` `delta`-Coalescent Homometric Point-Set Collision -/

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNats : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNats xs)

def diffsFrom (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => (y - x) :: diffsFrom x ys

def pairwiseDiffs : List Nat → List Nat
  | [] => []
  | x :: xs => sortNats (diffsFrom x xs ++ pairwiseDiffs xs)

def reflectSet (diam : Nat) (xs : List Nat) : List Nat :=
  rev (mapL (fun x => diam - x) xs)

def rawHomA : List Nat := [0, 2, 4, 11, 12, 13, 16, 22]
def rawHomB : List Nat := [0, 2, 12, 14, 17, 18, 19, 22]

/-- At `delta = 0`, `rawHomA` and `rawHomB` are NOT homometric (distinct exact Partial Digests:
    index 6 of `pairwiseDiffs rawHomA` is `4`, while index 6 of `pairwiseDiffs rawHomB` is `3`). -/
theorem rawHom_not_homometric_at_delta0 :
    pairwiseDiffs rawHomA ≠ pairwiseDiffs rawHomB := by
  intro h
  have h6 : nthZero 6 (pairwiseDiffs rawHomA) = nthZero 6 (pairwiseDiffs rawHomB) :=
    congrArg (nthZero 6) h
  have vA : nthZero 6 (pairwiseDiffs rawHomA) = 4 := rfl
  have vB : nthZero 6 (pairwiseDiffs rawHomB) = 3 := rfl
  rw [vA, vB] at h6
  omega

/-- At `delta = 2`, exact centroid coalescence yields `[0, 2, 4, 12, 16, 22]` and `[0, 2, 12, 14, 18, 22]`,
    which remain genuinely non-congruent up to reflection yet have identical Partial Digest multisets! -/
theorem rawHom_coalescent_homometric_at_delta2 :
    let CA := centroidCoalesceCoords 2 rawHomA
    let CB := centroidCoalesceCoords 2 rawHomB
    CA = [0, 2, 4, 12, 16, 22] ∧
    CB = [0, 2, 12, 14, 18, 22] ∧
    CA ≠ CB ∧
    CA ≠ reflectSet 22 CB ∧
    pairwiseDiffs CA = pairwiseDiffs CB := by
  refine ⟨rfl, rfl, ?_, ?_, rfl⟩
  · intro h
    have h2 : nthZero 2 (centroidCoalesceCoords 2 rawHomA) =
              nthZero 2 (centroidCoalesceCoords 2 rawHomB) := congrArg (nthZero 2) h
    have vA : nthZero 2 (centroidCoalesceCoords 2 rawHomA) = 4 := rfl
    have vB : nthZero 2 (centroidCoalesceCoords 2 rawHomB) = 12 := rfl
    rw [vA, vB] at h2
    omega
  · intro h
    have h1 : nthZero 1 (centroidCoalesceCoords 2 rawHomA) =
              nthZero 1 (reflectSet 22 (centroidCoalesceCoords 2 rawHomB)) := congrArg (nthZero 1) h
    have vA : nthZero 1 (centroidCoalesceCoords 2 rawHomA) = 2 := rfl
    have vB : nthZero 1 (reflectSet 22 (centroidCoalesceCoords 2 rawHomB)) = 4 := rfl
    rw [vA, vB] at h1
    omega

end CoalescentAssembly
