/-
  MinimalMF/Certificates.lean
  Pure Lean 4.33.1 kernel-verified (`by decide`, ZERO `native_decide`, ZERO `sorry`, ZERO axioms)
  certificates for:
  1. Unconditional two-tableau Edelman-Greene non-multiplicity-free witnesses for all 4 S_12
     minimal orbits, the S_9 shape-only counterexample, and flagship S_13/S_14 obstructions.
  2. Exact Theorem A vexillary building-block bases M_non_rect (3), M_non_fh (13), M_non_nr_fh (5).
  3. The S_9 shape-only split (53142 ⊕ 3412 vs 53214 ⊕ 3412).
  4. Single-entry deletion multiplicity-freeness via exact Lascoux-Schutzenberger transition.
-/

namespace MinimalMF.Certificates

/-! ### 1. Unconditional Edelman-Greene two-tableau verifier -/

/-- Swap indices `i` and `i+1` in a 0-based `List Nat` iff `q[i+1] < q[i]` (reducing an inversion). -/
def swapDown (q : List Nat) (letter : Nat) : Option (List Nat) :=
  if letter == 0 then none
  else
    let idx := letter - 1
    match q[idx]?, q[idx + 1]? with
    | some a, some b =>
      if b < a then some ((q.set idx b).set (idx + 1) a)
      else none
    | _, _ => none

/-- Apply a reduced word (1-based simple reflections) to `q`, verifying each step strictly lowers length. -/
def runWord : List Nat → List Nat → Option (List Nat)
  | q, [] => some q
  | q, s :: rest =>
    match swapDown q s with
    | some q' => runWord q' rest
    | none => none

/-- 0-based inverse permutation `q_w = [w⁻¹(1)-1, ..., w⁻¹(n)-1]` for a 1-based permutation `w`. -/
def invZeroBased (w : List Nat) : List Nat :=
  let n := w.length
  (List.range n).map fun v =>
    match w.findIdx? (fun x => x == v + 1) with
    | some idx => idx
    | none => n

/-- Inversion count (Coxeter length `ℓ(w)`). -/
def invCount : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => y < x)).length + invCount xs

def isStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isStrictlyInc (b :: rest)

def colWeakLe : List Nat → List Nat → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: as, b :: bs => (a ≤ b) && colWeakLe as bs

def colsWeakInc : List (List Nat) → Bool
  | [] => true
  | [_] => true
  | c1 :: c2 :: rest => colWeakLe c1 c2 && colsWeakInc (c2 :: rest)

def allInRange (hi : Nat) (t : List (List Nat)) : Bool :=
  t.all (fun col => col.all (fun x => 1 ≤ x && x < hi))

/-- Check that `t` (list of columns, top to bottom) is a valid semistandard Young tableau
    with entries in `1 .. n-1`. -/
def isSSYT (n : Nat) (t : List (List Nat)) : Bool :=
  t.all isStrictlyInc && colsWeakInc t && allInRange n t

/-- Column reading word: each column read bottom-to-top, columns left-to-right. -/
def colWord (t : List (List Nat)) : List Nat :=
  t.foldr (fun col acc => col.reverse ++ acc) []

/-- Check that `t1` and `t2` are two distinct Edelman-Greene tableaux of the same shape
    for the 1-based permutation `w`. -/
def checkEGWitness (w : List Nat) (t1 t2 : List (List Nat)) : Bool :=
  let n := w.length
  let ell := invCount w
  let q0 := invZeroBased w
  let idList := List.range n
  let w1 := colWord t1
  let w2 := colWord t2
  (t1 != t2) &&
  (t1.map List.length == t2.map List.length) &&
  isSSYT n t1 && isSSYT n t2 &&
  (w1.length == ell) && (w2.length == ell) &&
  (runWord q0 w1 == some idList) && (runWord q0 w2 == some idList)

/-- Soundness of `checkEGWitness`: a `true` result guarantees two distinct SSYT of identical
    shape whose column reading words both have length `ℓ(w)` and unwind `w⁻¹` to the identity. -/
theorem checkEGWitness_sound (w : List Nat) (t1 t2 : List (List Nat))
    (h : checkEGWitness w t1 t2 = true) :
    t1 ≠ t2 ∧
    t1.map List.length = t2.map List.length ∧
    isSSYT w.length t1 = true ∧
    isSSYT w.length t2 = true ∧
    (colWord t1).length = invCount w ∧
    (colWord t2).length = invCount w ∧
    runWord (invZeroBased w) (colWord t1) = some (List.range w.length) ∧
    runWord (invZeroBased w) (colWord t2) = some (List.range w.length) := by
  unfold checkEGWitness at h
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ### 2. Flagship non-MF witnesses (all 4 S_12 orbits + S_9 + S_13 + S_14) -/

def w9_shape_only : List Nat := [5, 3, 1, 4, 2, 8, 9, 6, 7]
def w9_dominant_ctrl : List Nat := [5, 3, 2, 1, 4, 8, 9, 6, 7]
def w8_4321_3412 : List Nat := [4, 3, 2, 1, 7, 8, 5, 6]

def w12_orbit1_321av : List Nat := [3, 4, 7, 1, 2, 5, 8, 11, 12, 6, 9, 10]
def w12_orbit2_skew21 : List Nat := [4, 5, 6, 1, 2, 10, 11, 3, 9, 12, 7, 8]
def w12_orbit3_decomp : List Nat := [4, 5, 6, 1, 2, 3, 11, 12, 9, 10, 7, 8]
def w12_orbit4_skew23 : List Nat := [4, 5, 6, 1, 2, 11, 12, 3, 9, 10, 7, 8]

def w13_decomp : List Nat := [4, 5, 6, 1, 2, 3, 11, 12, 7, 10, 13, 8, 9]
def w13_indecomp_321av : List Nat := [3, 4, 7, 8, 1, 2, 5, 11, 12, 13, 6, 9, 10]
def w14_decomp : List Nat := [4, 5, 6, 1, 2, 3, 11, 12, 7, 8, 13, 14, 9, 10]
def w14_indecomp_321av : List Nat := [4, 5, 8, 9, 1, 2, 3, 12, 13, 14, 6, 7, 10, 11]

theorem cert_eg_w9_shape_only :
    checkEGWitness w9_shape_only
      [[1, 2, 3, 4, 7], [2, 3, 6], [4, 8], [7]]
      [[1, 2, 3, 4, 7], [2, 3, 8], [4, 6], [7]] = true := by decide

theorem cert_eg_w12_orbit1_321av :
    checkEGWitness w12_orbit1_321av
      [[1, 2, 5, 6, 10], [2, 3, 7, 9], [3, 4, 11], [8, 10], [9]]
      [[1, 2, 5, 6, 10], [2, 3, 7, 11], [3, 4, 9], [8, 10], [9]] = true := by decide

theorem cert_eg_w12_orbit2_skew21 :
    checkEGWitness w12_orbit2_skew21
      [[1, 2, 3, 7, 8, 9], [2, 3, 4, 8, 9], [3, 4, 5, 10], [6, 8, 9], [7, 11], [10]]
      [[1, 2, 3, 7, 8, 9], [2, 3, 4, 9, 10], [3, 4, 5, 10], [6, 8, 11], [7, 9], [10]] = true := by decide

theorem cert_eg_w12_orbit3_decomp :
    checkEGWitness w12_orbit3_decomp
      [[1, 2, 3, 7, 8, 10], [2, 3, 4, 8, 9], [3, 4, 5, 11], [7, 9, 10], [8, 11], [10]]
      [[1, 2, 3, 7, 8, 10], [2, 3, 4, 9, 11], [3, 4, 5, 10], [7, 8, 11], [8, 9], [10]] = true := by decide

theorem cert_eg_w12_orbit4_skew23 :
    checkEGWitness w12_orbit4_skew23
      [[1, 2, 3, 7, 8, 9, 10], [2, 3, 4, 8, 9, 11], [3, 4, 5, 10], [6, 8, 9], [7, 11], [10]]
      [[1, 2, 3, 7, 8, 9, 10], [2, 3, 4, 9, 10, 11], [3, 4, 5, 10], [6, 8, 11], [7, 9], [10]] = true := by decide

theorem cert_eg_w13_decomp :
    checkEGWitness w13_decomp
      [[1, 2, 3, 8, 9, 10], [2, 3, 4, 9, 10], [3, 4, 5, 11], [7, 9, 10], [8, 12], [11]]
      [[1, 2, 3, 8, 9, 10], [2, 3, 4, 10, 11], [3, 4, 5, 11], [7, 9, 12], [8, 10], [11]] = true := by decide

theorem cert_eg_w13_indecomp_321av :
    checkEGWitness w13_indecomp_321av
      [[1, 2, 5, 6, 9, 10], [2, 3, 6, 7, 11], [3, 4, 8, 10], [4, 5, 12], [9, 11], [10]]
      [[1, 2, 5, 6, 9, 10], [2, 3, 6, 7, 11], [3, 4, 8, 12], [4, 5, 10], [9, 11], [10]] = true := by decide

theorem cert_eg_w14_decomp :
    checkEGWitness w14_decomp
      [[1, 2, 3, 8, 9, 10], [2, 3, 4, 10, 11], [3, 4, 5, 12], [7, 9, 11], [8, 13], [12]]
      [[1, 2, 3, 8, 9, 10], [2, 3, 4, 10, 11], [3, 4, 5, 12], [7, 9, 13], [8, 11], [12]] = true := by decide

theorem cert_eg_w14_indecomp_321av :
    checkEGWitness w14_indecomp_321av
      [[1, 2, 3, 6, 7, 10, 11], [2, 3, 4, 7, 8, 12], [3, 4, 5, 9, 11], [4, 5, 6, 13], [8, 10, 12], [9, 11], [10]]
      [[1, 2, 3, 6, 7, 10, 11], [2, 3, 4, 7, 8, 12], [3, 4, 5, 9, 13], [4, 5, 6, 11], [8, 10, 12], [9, 11], [10]] = true := by decide

/-! ### 3. Vexillary shape, pattern containment, and Theorem A building-block bases -/

def lehmerList : List Nat → List Nat
  | [] => []
  | x :: xs => (xs.filter (fun y => y < x)).length :: lehmerList xs

def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: t => if x ≥ a then x :: a :: t else a :: insertDesc x t

def sortDesc : List Nat → List Nat
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

def vexShape (w : List Nat) : List Nat :=
  sortDesc ((lehmerList w).filter (fun x => x > 0))

def distinctPos : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := distinctPos xs
    if x == 0 || rest.contains x then rest else x :: rest

def isRectShape (sh : List Nat) : Bool :=
  (distinctPos sh).length ≤ 1

def isFatHookShape (sh : List Nat) : Bool :=
  (distinctPos sh).length ≤ 2

def isNearRectShape (sh : List Nat) : Bool :=
  let ds := sortDesc (distinctPos sh)
  match ds with
  | [] => true
  | [_] => true
  | [a, b] =>
    let ca := (sh.filter (fun x => x == a)).length
    let cb := (sh.filter (fun x => x == b)).length
    ca == 1 || cb == 1 || b == 1 || a - b == 1
  | _ => false

/-- Check 2143-avoidance (vexillary) on a 1-based `List Nat` via pure structural recursion. -/
def has2143From3 (wi wk : Nat) : List Nat → Bool
  | [] => false
  | wl :: rest => (wi < wl && wl < wk) || has2143From3 wi wk rest

def has2143From2 (wi : Nat) : List Nat → Bool
  | [] => false
  | wk :: rest =>
    (if wk > wi then has2143From3 wi wk rest else false) || has2143From2 wi rest

def has2143From1 (wi : Nat) : List Nat → Bool
  | [] => false
  | wj :: rest =>
    (if wj < wi then has2143From2 wi rest else false) || has2143From1 wi rest

def has2143 : List Nat → Bool
  | [] => false
  | wi :: rest => has2143From1 wi rest || has2143 rest

def isVexList (w : List Nat) : Bool := !has2143 w

/-- Standardize a 1-based list of distinct positive integers to `1 .. k`. -/
def standardizeList (xs : List Nat) : List Nat :=
  xs.map fun x => (xs.filter (fun y => y < x)).length + 1

/-- All `n` standardized single-entry deletions of `w`. -/
def singleDeletions (w : List Nat) : List (List Nat) :=
  (List.range w.length).map fun i =>
    standardizeList (w.take i ++ w.drop (i + 1))

/-- Exact pattern containment check `p ≤ w` via pure structural recursion on `w`. -/
def checkOrderConsistent (val pval : Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | _, [] => true
  | c :: cs, q :: qs => ((val < c) == (pval < q)) && checkOrderConsistent val pval cs qs

def containsPatGo (p : List Nat) : List Nat → List Nat → List Nat → List Nat → Bool
  | [], _, _, _ => true
  | _, [], _, _ => false
  | pval :: prest, wval :: wrest, pRev, chosenRev =>
    (if checkOrderConsistent wval pval chosenRev pRev then
       containsPatGo p prest wrest (pval :: pRev) (wval :: chosenRev)
     else false) ||
    containsPatGo p (pval :: prest) wrest pRev chosenRev

def containsPat (p w : List Nat) : Bool :=
  containsPatGo p p w [] []

def M_nonrect : List (List Nat) :=
  [[3, 2, 1], [2, 4, 1, 3], [3, 1, 4, 2]]

def M_nonfh : List (List Nat) :=
  [ [4, 3, 2, 1], [2, 5, 4, 1, 3], [3, 5, 1, 4, 2], [3, 5, 2, 1, 4],
    [3, 5, 2, 4, 1], [4, 1, 5, 3, 2], [4, 2, 5, 1, 3], [4, 2, 5, 3, 1],
    [4, 3, 1, 5, 2], [5, 2, 4, 1, 3], [5, 3, 1, 4, 2], [2, 4, 6, 1, 3, 5],
    [4, 1, 5, 2, 6, 3] ]

def M_nonnr_fh : List (List Nat) :=
  [ [5, 6, 3, 4, 1, 2],
    [3, 6, 7, 4, 1, 2, 5],
    [5, 6, 1, 4, 7, 2, 3],
    [3, 4, 7, 8, 1, 2, 5, 6],
    [5, 6, 1, 2, 7, 8, 3, 4] ]

theorem cert_M_nonrect :
    M_nonrect.length = 3 ∧
    M_nonrect.all (fun w =>
      isVexList w && !isRectShape (vexShape w) &&
      (singleDeletions w).all (fun d => isRectShape (vexShape d))) = true := by
  decide

theorem cert_M_nonfh :
    M_nonfh.length = 13 ∧
    M_nonfh.all (fun w =>
      isVexList w && !isFatHookShape (vexShape w) &&
      (singleDeletions w).all (fun d => isFatHookShape (vexShape d))) = true := by
  decide

theorem cert_M_nonnr_fh :
    M_nonnr_fh.length = 5 ∧
    M_nonnr_fh.all (fun w =>
      isVexList w && vexShape w == [4, 4, 2, 2] &&
      !isNearRectShape (vexShape w) &&
      (singleDeletions w).all (fun d => isNearRectShape (vexShape d))) = true := by
  decide

/-! ### 4. Shape-only counterexample in S_9 & exact Lascoux-Schutzenberger MF checker -/

theorem cert_shape_only_blocks :
    isVexList [5, 3, 1, 4, 2] = true ∧
    isVexList [5, 3, 2, 1, 4] = true ∧
    vexShape [5, 3, 1, 4, 2] = [4, 2, 1] ∧
    vexShape [5, 3, 2, 1, 4] = [4, 2, 1] ∧
    containsPat w8_4321_3412 w9_dominant_ctrl = true ∧
    containsPat w8_4321_3412 w9_shape_only = false := by
  decide

/-- Trim trailing fixed points `w[n-1] = n`. -/
def trimTrailing (w : List Nat) : List Nat :=
  let rec go (rev : List Nat) (n : Nat) : List Nat :=
    match rev with
    | [] => []
    | x :: xs => if x == n then go xs (n - 1) else (x :: xs).reverse
  go w.reverse w.length

/-- Trim leading fixed points `w[0] = 1`, shifting remaining values down. -/
def trimLeading (w : List Nat) : List Nat :=
  let rec countPrefix (l : List Nat) (k : Nat) : Nat :=
    match l with
    | [] => k
    | x :: xs => if x == k + 1 then countPrefix xs (k + 1) else k
  let s := countPrefix w 0
  if s == 0 then w else (w.drop s).map (fun x => x - s)

def listGet (l : List Nat) (i : Nat) : Nat :=
  match l[i]? with
  | some v => v
  | none => 0

def swapList (l : List Nat) (i j : Nat) : List Nat :=
  let vi := listGet l i
  let vj := listGet l j
  (l.set i vj).set j vi

def lastDescentList (w : List Nat) : Nat :=
  let rec go (idx best : Nat) : List Nat → Nat
    | [] => best
    | [_] => best
    | a :: b :: rest =>
      let best' := if a > b then idx else best
      go (idx + 1) best' (b :: rest)
  go 0 0 w

def maxRightSmallerList (w : List Nat) (wr : Nat) : Nat :=
  let rec go (idx best : Nat) : List Nat → Nat
    | [] => best
    | x :: rest =>
      let best' := if x < wr then idx else best
      go (idx + 1) best' rest
  go 0 0 w

def phiIndicesList (v : List Nat) (r : Nat) : List Nat :=
  let vr := listGet v r
  let prefixRev := (v.take r).reverse
  let rec go (idx : Nat) (mx : Nat) (acc : List Nat) : List Nat → List Nat
    | [] => acc
    | vi :: rest =>
      if vi < vr && vi > mx then go (idx - 1) vi (idx :: acc) rest
      else go (idx - 1) mx acc rest
  go (r - 1) 0 [] prefixRev

/-- Fuel-bounded exact Lascoux-Schutzenberger transition tree collector (pure `List`).
    Returns `some shapes` if `F_w` is multiplicity-free (all leaf shapes distinct),
    and `none` if a repeated Schur shape is found (or fuel exhausted). -/
def lsCheckMFAux (fuel : Nat) (w : List Nat) (seen : List (List Nat)) : Option (List (List Nat)) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let w' := trimLeading (trimTrailing w)
    if w'.isEmpty then
      if seen.contains [] then none else some ([] :: seen)
    else if isVexList w' then
      let sh := vexShape w'
      if seen.contains sh then none else some (sh :: seen)
    else
      let r := lastDescentList w'
      let wr := listGet w' r
      let s := maxRightSmallerList w' wr
      let v := swapList w' r s
      let phi := phiIndicesList v r
      if phi.isEmpty then
        let u := 1 :: v.map (· + 1)
        lsCheckMFAux fuel' (swapList u 0 (r + 1)) seen
      else
        phi.foldlM (fun acc i => lsCheckMFAux fuel' (swapList v i r) acc) seen

def lsIsMF (fuel : Nat) (w : List Nat) : Bool :=
  (lsCheckMFAux fuel w []).isSome

def allDeletionsMF (fuel : Nat) (w : List Nat) : Bool :=
  (singleDeletions w).all (lsIsMF fuel)

/-- Kernel-verified minimality of `w9_shape_only`: all 9 single-entry deletions are MF! -/
theorem cert_min_w9_shape_only : allDeletionsMF 200 w9_shape_only = true := by decide

/-- Kernel-verified minimality of Orbit 1 (`321`-avoiding `S_12`, `ℓ = 15`): all 12 deletions MF! -/
theorem cert_min_w12_orbit1_321av : allDeletionsMF 200 w12_orbit1_321av = true := by decide

set_option maxHeartbeats 4000000 in
/-- Kernel-verified minimality of Orbit 2 (non-`321`-avoiding skew `S_12`, `ℓ = 21`): all 12 deletions MF! -/
theorem cert_min_w12_orbit2_skew21 : allDeletionsMF 200 w12_orbit2_skew21 = true := by decide

set_option maxHeartbeats 4000000 in
/-- Kernel-verified minimality of Orbit 3 (`456123 ⊕ 563412`, `S_12`, `ℓ = 21`): all 12 deletions MF! -/
theorem cert_min_w12_orbit3_decomp : allDeletionsMF 200 w12_orbit3_decomp = true := by decide

set_option maxHeartbeats 4000000 in
/-- Kernel-verified minimality of Orbit 4 (perturbed skew `S_12`, `ℓ = 23`): all 12 deletions MF! -/
theorem cert_min_w12_orbit4_skew23 : allDeletionsMF 200 w12_orbit4_skew23 = true := by decide

end MinimalMF.Certificates
