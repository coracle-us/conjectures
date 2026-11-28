import Conjectures.LiebOrder6.FastWBSOS

/-!
# Fast General-Orbit Walled-Brauer SOS Evaluators (`Conjectures.LiebOrder6.FastWBSOSGen`)

Extends `FastWBSOS` (without modifying `Defs6.lean` or `FastWBSOS.lean`) with:
1. O(L^2/2) strict upper-triangular evaluators (`evalPreCsIntGen` and `evalPreCsGaussFast`)
   for subgroups with non-identity `invOrb` (`C52`, `C50`, `C49`, `C48`, `C44`).
   Inside the hot inner loop, each off-diagonal pair performs ONLY **one** `addAtFast`
   (zero `invOrb`, zero `Nat.beq`, zero `conj` inside the inner loop!); a single O(norb)
   post-symmetrization pass (`symmetrizeInt` / `symmetrizeGauss`) folds `u[o]` and
   `conj(u[o])` into `o` and `invOrb o` at the end of the term.
2. Chunk-combining helper `zipWith_add_dotC_nonneg` so large masters can be sharded across
   parallel modules and combined in O(norb) time in `CertsS6.lean`.

100% pure Lean 4 kernel proofs — ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5

namespace LiebOrder6

/-! ### Section 1: Strict Upper-Only & Diagonal Folds + O(norb) Symmetrizer (`ℤ`) -/

/-- Strict off-diagonal row fold accumulating `ca * cb` into `o = orb(a, b)` ONLY (no `invOrb`). -/
def foldRowUpperInt {d : ℕ} (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon)
    (pa ipa : P6) (ca : ℤ) : List (P6 × P6 × ℤ) → BT ℤ d → BT ℤ d
  | [], acc => acc
  | (pb, ipb, cb) :: rest, acc =>
    strictNat (wbOrbFast orb5 blk pa ipa pb ipb) fun o =>
      strictInt (Int.mul ca cb) fun v =>
        strictBT (addAtFastInt acc o v) fun acc' =>
          foldRowUpperInt orb5 blk pa ipa ca rest acc'

/-- Strict upper-triangular (`a < b`) fold into `upperBT` (zero `invOrb` calls). -/
def foldUpperOnlyInt {d : ℕ} (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon) :
    List (P6 × P6 × ℤ) → BT ℤ d → BT ℤ d
  | [], acc => acc
  | (pa, ipa, ca) :: rest, acc =>
    strictBT (foldRowUpperInt orb5 blk pa ipa ca rest acc) fun acc1 =>
      foldUpperOnlyInt orb5 blk rest acc1

/-- Strict diagonal (`a = b`) fold into `diagBT` (at most `L ≤ 120` updates). -/
def foldDiagInt {d : ℕ} (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon) :
    List (P6 × P6 × ℤ) → BT ℤ d → BT ℤ d
  | [], acc => acc
  | (pa, ipa, ca) :: rest, acc =>
    strictNat (wbOrbFast orb5 blk pa ipa pa ipa) fun o0 =>
      strictInt (Int.mul ca ca) fun v0 =>
        strictBT (addAtFastInt acc o0 v0) fun acc1 =>
          foldDiagInt orb5 blk rest acc1

/-- O(norb) post-symmetrizer: adds `upperBT.get k` at `k` and at `invOrb k` for `k < n`. -/
def symmetrizeInt {d : ℕ} (invOrb : Nat → Nat) (upperBT : BT ℤ d) : Nat → BT ℤ d → BT ℤ d
  | 0, acc => acc
  | k + 1, acc =>
    strictInt (upperBT.get k) fun v =>
      match v with
      | Int.ofNat 0 => symmetrizeInt invOrb upperBT k acc
      | _ =>
        strictNat (invOrb k) fun k' =>
          strictBT (addAtFastInt acc k v) fun acc1 =>
            strictBT (addAtFastInt acc1 k' v) fun acc2 =>
              symmetrizeInt invOrb upperBT k acc2

/-- Fast general-`invOrb` `ℤ` term evaluator: 1 `addAtFastInt` per pair + O(norb) symmetrizer. -/
def evalPreCsIntGen {d : ℕ} (norb : ℕ) (orb5 : Nat → Nat → Nat → Nat → Nat → Nat)
    (invOrb : Nat → Nat) (blk : WB6Canon) (preCs : List (P6 × P6 × ℤ)) : BT ℤ d :=
  strictBT (foldDiagInt orb5 blk preCs (BT.zero 0 d)) fun diagBT =>
    strictBT (foldUpperOnlyInt orb5 blk preCs (BT.zero 0 d)) fun upperBT =>
      symmetrizeInt invOrb upperBT norb diagBT

/-! ### Section 2: Strict Upper-Only & Diagonal Folds + O(norb) Symmetrizer (`ZGauss`) -/

/-- Strict off-diagonal row fold for `ZGauss` accumulating `conj(ca) * cb` into `o` ONLY. -/
def foldRowUpperGauss {d : ℕ} (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon)
    (pa ipa : P6) (conjCa : ZGauss) : List (P6 × P6 × ZGauss) → BT ZGauss d → BT ZGauss d
  | [], acc => acc
  | (pb, ipb, cb) :: rest, acc =>
    strictNat (wbOrbFast orb5 blk pa ipa pb ipb) fun o =>
      strictZGauss (zgMulFast conjCa cb) fun v =>
        strictBT (addAtFastGauss acc o v) fun acc' =>
          foldRowUpperGauss orb5 blk pa ipa conjCa rest acc'

/-- Strict upper-triangular (`a < b`) `ZGauss` fold into `upperBT` (zero `invOrb`/`Nat.beq`/`conj`). -/
def foldUpperOnlyGauss {d : ℕ} (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon) :
    List (P6 × P6 × ZGauss) → BT ZGauss d → BT ZGauss d
  | [], acc => acc
  | (pa, ipa, ca) :: rest, acc =>
    strictZGauss (zgConjFast ca) fun conjCa =>
      strictBT (foldRowUpperGauss orb5 blk pa ipa conjCa rest acc) fun acc1 =>
        foldUpperOnlyGauss orb5 blk rest acc1

/-- Strict diagonal (`a = b`) `ZGauss` fold into `diagBT`. -/
def foldDiagGauss {d : ℕ} (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon) :
    List (P6 × P6 × ZGauss) → BT ZGauss d → BT ZGauss d
  | [], acc => acc
  | (pa, ipa, ca) :: rest, acc =>
    strictNat (wbOrbFast orb5 blk pa ipa pa ipa) fun o0 =>
      strictZGauss (zgConjFast ca) fun conjCa =>
        strictZGauss (zgMulFast conjCa ca) fun v0 =>
          strictBT (addAtFastGauss acc o0 v0) fun acc1 =>
            foldDiagGauss orb5 blk rest acc1

/-- O(norb) post-symmetrizer for `ZGauss`: adds `v` at `k` and `conj v` at `invOrb k`. -/
def symmetrizeGauss {d : ℕ} (invOrb : Nat → Nat) (upperBT : BT ZGauss d) :
    Nat → BT ZGauss d → BT ZGauss d
  | 0, acc => acc
  | k + 1, acc =>
    strictZGauss (upperBT.get k) fun v =>
      strictNat (invOrb k) fun k' =>
        strictBT (addAtFastGauss acc k v) fun acc1 =>
          strictZGauss (zgConjFast v) fun cv =>
            strictBT (addAtFastGauss acc1 k' cv) fun acc2 =>
              symmetrizeGauss invOrb upperBT k acc2

/-- Fast general-`invOrb` `ZGauss` term evaluator: 1 `addAtFastGauss` per pair + O(norb) symmetrizer. -/
def evalPreCsGaussFast {d : ℕ} (norb : ℕ) (orb5 : Nat → Nat → Nat → Nat → Nat → Nat)
    (invOrb : Nat → Nat) (blk : WB6Canon) (preCs : List (P6 × P6 × ZGauss)) : BT ZGauss d :=
  strictBT (foldDiagGauss orb5 blk preCs (BT.zero ZGauss.zero d)) fun diagBT =>
    strictBT (foldUpperOnlyGauss orb5 blk preCs (BT.zero ZGauss.zero d)) fun upperBT =>
      symmetrizeGauss invOrb upperBT norb diagBT

/-! ### Section 3: Dot-Product Invariants & Soundness Proofs -/

private lemma list_map_add_sum_gen {α : Type} (f g : α → ℂ) :
    ∀ l : List α, (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | x :: xs => by simp only [List.map_cons, List.sum_cons, list_map_add_sum_gen f g xs]; ring

private lemma list_map_star_sum_gen {α : Type} (f : α → ℂ) :
    ∀ l : List α, star (l.map f).sum = (l.map fun x => star (f x)).sum
  | [] => by simp
  | x :: xs => by simp only [List.map_cons, List.sum_cons, star_add, list_map_star_sum_gen f xs]

private lemma sparse_double_sum_eq_gen {rd : ℕ} (cs : List (Fin rd × ℂ))
    (f : Fin rd → Fin rd → ℂ) :
    (cs.map fun p => (cs.map fun q => star p.2 * q.2 * f p.1 q.1).sum).sum =
      ∑ a : Fin rd, ∑ b : Fin rd,
        star (((cs.filter fun p => p.1 == a).map fun p => p.2).sum) *
        (((cs.filter fun p => p.1 == b).map fun p => p.2).sum) * f a b := by
  have h1 : ∀ (l : List (Fin rd × ℂ)) (g : Fin rd → ℂ),
      (l.map fun q => q.2 * g q.1).sum =
        ∑ b : Fin rd, (((l.filter fun p => p.1 == b).map fun p => p.2).sum) * g b := by
    intro l g
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
      have hterm : ∀ b : Fin rd,
          (((if (x.1 == b) = true then x :: List.filter (fun p => p.1 == b) xs
             else List.filter (fun p => p.1 == b) xs).map fun p => p.2).sum) * g b =
          (if b = x.1 then x.2 * g b else 0) +
            (((List.filter (fun p => p.1 == b) xs).map fun p => p.2).sum) * g b := by
        intro b
        by_cases h : x.1 = b
        · subst h; simp [add_mul]
        · have hb : (x.1 == b) = false := beq_false_of_ne h
          simp [hb, Ne.symm h]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : ∀ (l : List (Fin rd × ℂ)) (g : Fin rd → ℂ),
      (l.map fun p => star p.2 * g p.1).sum =
        ∑ a : Fin rd, star (((l.filter fun p => p.1 == a).map fun p => p.2).sum) * g a := by
    intro l g
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
      have hterm : ∀ a : Fin rd,
          star (((if (x.1 == a) = true then x :: List.filter (fun p => p.1 == a) xs
             else List.filter (fun p => p.1 == a) xs).map fun p => p.2).sum) * g a =
          (if a = x.1 then star x.2 * g a else 0) +
            star (((List.filter (fun p => p.1 == a) xs).map fun p => p.2).sum) * g a := by
        intro a
        by_cases h : x.1 = a
        · subst h; simp [add_mul]
        · have ha : (x.1 == a) = false := beq_false_of_ne h
          simp [ha, Ne.symm h]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hinner : ∀ p : Fin rd × ℂ,
      (cs.map fun q => star p.2 * q.2 * f p.1 q.1).sum =
        star p.2 * (∑ b : Fin rd, (((cs.filter fun q => q.1 == b).map fun q => q.2).sum) * f p.1 b) := by
    intro p
    rw [← h1 cs (fun b => f p.1 b)]
    clear h1 h2
    induction cs with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  simp_rw [hinner]
  rw [h2 cs (fun a => ∑ b : Fin rd, (((cs.filter fun q => q.1 == b).map fun q => q.2).sum) * f a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

private lemma foldRowUpperInt_dotC {d : ℕ}
    (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon) (val : Nat → ℂ)
    (pa ipa : P6) (ca : ℤ) (rest : List (P6 × P6 × ℤ))
    (hbound : ∀ q ∈ rest, wbOrbFast orb5 blk pa ipa q.1 q.2.1 < 2 ^ d)
    (acc : BT ℤ d) :
    (foldRowUpperInt orb5 blk pa ipa ca rest acc).dotC (fun x : ℤ => (x : ℂ)) val =
      acc.dotC (fun x : ℤ => (x : ℂ)) val +
        (rest.map fun q => (ca : ℂ) * (q.2.2 : ℂ) * val (wbOrbFast orb5 blk pa ipa q.1 q.2.1)).sum := by
  induction rest generalizing acc with
  | nil => simp [foldRowUpperInt]
  | cons q qs ih =>
    rcases q with ⟨pb, ipb, cb⟩
    have hq := hbound (pb, ipb, cb) (by simp)
    have hqs : ∀ x ∈ qs, wbOrbFast orb5 blk pa ipa x.1 x.2.1 < 2 ^ d :=
      fun x hx => hbound x (by simp [hx])
    dsimp only [foldRowUpperInt]
    rw [strictNat_eq, strictInt_eq, strictBT_eq, addAtFastInt_eq, ih hqs,
      BT.dotC_addAt (· + ·) (fun x : ℤ => (x : ℂ)) (fun x y => by simp) acc _ hq]
    simp only [List.map_cons, List.sum_cons]
    have hmul : ((Int.mul ca cb : ℤ) : ℂ) = (ca : ℂ) * (cb : ℂ) := by
      change ((ca * cb : ℤ) : ℂ) = _; push_cast; rfl
    rw [hmul]; ring

private def upperPairsSum {α : Type} (f : α → α → ℂ) : List α → ℂ
  | [] => 0
  | p :: rest => (rest.map fun q => f p q).sum + upperPairsSum f rest

private lemma upperPairsSum_congr {α : Type} {f g : α → α → ℂ} :
    ∀ l : List α, (∀ p ∈ l, ∀ q ∈ l, f p q = g p q) → upperPairsSum f l = upperPairsSum g l
  | [], _ => rfl
  | p :: rest, h => by
    simp only [upperPairsSum]
    have h1 : rest.map (fun q => f p q) = rest.map (fun q => g p q) :=
      List.map_congr_left fun q hq => h p (by simp) q (by simp [hq])
    have h2 := upperPairsSum_congr rest (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))
    rw [h1, h2]

private lemma upperPairsSum_add {α : Type} (f g : α → α → ℂ) :
    ∀ l : List α, upperPairsSum (fun p q => f p q + g p q) l = upperPairsSum f l + upperPairsSum g l
  | [] => by simp [upperPairsSum]
  | p :: rest => by
    simp only [upperPairsSum, list_map_add_sum_gen, upperPairsSum_add f g rest]
    ring

private lemma upperPairsSum_star {α : Type} (f : α → α → ℂ) :
    ∀ l : List α, star (upperPairsSum f l) = upperPairsSum (fun p q => star (f p q)) l
  | [] => by simp [upperPairsSum]
  | p :: rest => by
    simp only [upperPairsSum, star_add, list_map_star_sum_gen, upperPairsSum_star f rest]

private lemma foldUpperOnlyInt_dotC {d : ℕ}
    (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon) (val : Nat → ℂ)
    (l : List (P6 × P6 × ℤ))
    (hbound : ∀ p ∈ l, ∀ q ∈ l, wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1 < 2 ^ d)
    (acc : BT ℤ d) :
    (foldUpperOnlyInt orb5 blk l acc).dotC (fun x : ℤ => (x : ℂ)) val =
      acc.dotC (fun x : ℤ => (x : ℂ)) val +
        upperPairsSum (fun p q => (p.2.2 : ℂ) * (q.2.2 : ℂ) * val (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1)) l := by
  induction l generalizing acc with
  | nil => simp [foldUpperOnlyInt, upperPairsSum]
  | cons p rest ih =>
    rcases p with ⟨pa, ipa, ca⟩
    have hrest : ∀ x ∈ rest, ∀ y ∈ rest, wbOrbFast orb5 blk x.1 x.2.1 y.1 y.2.1 < 2 ^ d :=
      fun x hx y hy => hbound x (by simp [hx]) y (by simp [hy])
    have hrow : ∀ q ∈ rest, wbOrbFast orb5 blk pa ipa q.1 q.2.1 < 2 ^ d :=
      fun q hq => hbound (pa, ipa, ca) (by simp) q (by simp [hq])
    dsimp only [foldUpperOnlyInt]
    rw [strictBT_eq, ih hrest, foldRowUpperInt_dotC orb5 blk val pa ipa ca rest hrow]
    simp only [upperPairsSum]
    ring

private lemma foldDiagInt_dotC {d : ℕ}
    (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon) (val : Nat → ℂ)
    (l : List (P6 × P6 × ℤ))
    (hbound : ∀ p ∈ l, wbOrbFast orb5 blk p.1 p.2.1 p.1 p.2.1 < 2 ^ d)
    (acc : BT ℤ d) :
    (foldDiagInt orb5 blk l acc).dotC (fun x : ℤ => (x : ℂ)) val =
      acc.dotC (fun x : ℤ => (x : ℂ)) val +
        (l.map fun p => (p.2.2 : ℂ) * (p.2.2 : ℂ) * val (wbOrbFast orb5 blk p.1 p.2.1 p.1 p.2.1)).sum := by
  induction l generalizing acc with
  | nil => simp [foldDiagInt]
  | cons p rest ih =>
    rcases p with ⟨pa, ipa, ca⟩
    have hp := hbound (pa, ipa, ca) (by simp)
    have hrest : ∀ x ∈ rest, wbOrbFast orb5 blk x.1 x.2.1 x.1 x.2.1 < 2 ^ d :=
      fun x hx => hbound x (by simp [hx])
    dsimp only [foldDiagInt]
    rw [strictNat_eq, strictInt_eq, strictBT_eq, addAtFastInt_eq, ih hrest,
      BT.dotC_addAt (· + ·) (fun x : ℤ => (x : ℂ)) (fun x y => by simp) acc _ hp]
    simp only [List.map_cons, List.sum_cons]
    have hsq : ((Int.mul ca ca : ℤ) : ℂ) = (ca : ℂ) * (ca : ℂ) := by
      change ((ca * ca : ℤ) : ℂ) = _; push_cast; rfl
    rw [hsq]; ring

private lemma symmetrizeInt_dotC {d : ℕ} (invOrb : Nat → Nat) (upperBT : BT ℤ d) (val : Nat → ℂ) :
    ∀ (n : ℕ) (acc : BT ℤ d),
      (∀ k < n, k < 2 ^ d ∧ invOrb k < 2 ^ d) →
      (symmetrizeInt invOrb upperBT n acc).dotC (fun x : ℤ => (x : ℂ)) val =
        acc.dotC (fun x : ℤ => (x : ℂ)) val +
          ∑ i : Fin n, (upperBT.get i.1 : ℂ) * (val i.1 + val (invOrb i.1))
  | 0, acc, _ => by simp [symmetrizeInt]
  | n + 1, acc, hbd => by
    have hn : n < 2 ^ d ∧ invOrb n < 2 ^ d := hbd n (Nat.lt_succ_self n)
    have hprev : ∀ k < n, k < 2 ^ d ∧ invOrb k < 2 ^ d :=
      fun k hk => hbd k (Nat.lt_trans hk (Nat.lt_succ_self n))
    rw [Fin.sum_univ_castSucc]
    dsimp only [symmetrizeInt]
    rw [strictInt_eq]
    cases hv : upperBT.get n with
    | ofNat m =>
      cases m with
      | zero =>
        change (symmetrizeInt invOrb upperBT n acc).dotC (fun x : ℤ => (x : ℂ)) val = _
        rw [symmetrizeInt_dotC invOrb upperBT val n acc hprev]
        simp only [Fin.val_castSucc, Fin.val_last, hv]
        change _ = _ + (_ + ((0 : ℤ) : ℂ) * _)
        simp
      | succ m' =>
        change (strictNat (invOrb n) fun k' =>
          strictBT (addAtFastInt acc n (Int.ofNat (m' + 1))) fun acc1 =>
            strictBT (addAtFastInt acc1 k' (Int.ofNat (m' + 1))) fun acc2 =>
              symmetrizeInt invOrb upperBT n acc2).dotC (fun x : ℤ => (x : ℂ)) val = _
        rw [strictNat_eq, strictBT_eq, strictBT_eq, addAtFastInt_eq, addAtFastInt_eq,
          symmetrizeInt_dotC invOrb upperBT val n _ hprev,
          BT.dotC_addAt (· + ·) (fun x : ℤ => (x : ℂ)) (fun x y => by simp) _ _ hn.2,
          BT.dotC_addAt (· + ·) (fun x : ℤ => (x : ℂ)) (fun x y => by simp) acc _ hn.1]
        simp only [Fin.val_castSucc, Fin.val_last, hv]; ring
    | negSucc m =>
      dsimp only
      rw [strictNat_eq, strictBT_eq, strictBT_eq, addAtFastInt_eq, addAtFastInt_eq,
        symmetrizeInt_dotC invOrb upperBT val n _ hprev,
        BT.dotC_addAt (· + ·) (fun x : ℤ => (x : ℂ)) (fun x y => by simp) _ _ hn.2,
        BT.dotC_addAt (· + ·) (fun x : ℤ => (x : ℂ)) (fun x y => by simp) acc _ hn.1]
      simp only [Fin.val_castSucc, Fin.val_last, hv]; ring

private lemma diag_add_upper_eq_double_sum {α : Type} (c : α → ℂ) (g : α → α → ℂ) :
    ∀ l : List α,
      (l.map fun p => star (c p) * c p * g p p).sum +
        upperPairsSum (fun p q => star (c p) * c q * g p q + star (c q) * c p * g q p) l =
      (l.map fun p => (l.map fun q => star (c p) * c q * g p q).sum).sum
  | [] => by simp [upperPairsSum]
  | p :: rest => by
    simp only [List.map_cons, List.sum_cons, upperPairsSum]
    have ih := diag_add_upper_eq_double_sum c g rest
    rw [list_map_add_sum_gen (fun q => star (c p) * c q * g p q) (fun q => star (c q) * c p * g q p) rest]
    rw [list_map_add_sum_gen (fun x => star (c x) * c p * g x p)
      (fun x => (rest.map fun y => star (c x) * c y * g x y).sum) rest]
    rw [← ih]; ring

open scoped Classical in
/-- **Single-term soundness (`ℤ`, arbitrary `invOrb`):**
proves `0 ≤ (resBT.dotC (fun x : ℤ => (x : ℂ)) (orbSum6 O A)).re` with 1 `addAtFastInt` per pair! -/
theorem termIntGen_dotC_nonneg {H : Subgroup (Equiv.Perm (Fin 6))} {norb d : ℕ}
    (O : OrbitData6 H norb d)
    (orb5 : Nat → Nat → Nat → Nat → Nat → Nat)
    (horb5 : ∀ k : Fin 720,
      orb5 (p6OfNat k.1).p0 (p6OfNat k.1).p1 (p6OfNat k.1).p2 (p6OfNat k.1).p3 (p6OfNat k.1).p4 =
        O.orb k.1)
    (invOrbFast : Nat → Nat)
    (hinvFast : ∀ c : Fin norb, invOrbFast c.1 = O.invOrb c.1)
    (blk : WB6Canon) (piIdx : Fin 720) (cs : List (Fin blk.rd × ℤ))
    (preCs : List (P6 × P6 × ℤ)) (hpre : mkPreCs blk piIdx cs = preCs)
    (resBT : BT ℤ d) (hbt : evalPreCsIntGen (d := d) norb orb5 invOrbFast blk preCs = resBT)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (resBT.dotC (fun x : ℤ => (x : ℂ)) (orbSum6 O A)).re := by
  subst hbt; subst hpre
  unfold evalPreCsIntGen
  rw [strictBT_eq, strictBT_eq]
  have hpair_lt : ∀ p ∈ mkPreCs blk piIdx cs, ∀ q ∈ mkPreCs blk piIdx cs,
      wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1 < norb ∧
      wbOrbFast orb5 blk q.1 q.2.1 p.1 p.2.1 =
        invOrbFast (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1) := by
    intro p hp q hq
    rcases List.mem_map.mp hp with ⟨⟨a, ca⟩, _, rfl⟩
    rcases List.mem_map.mp hq with ⟨⟨b, cb⟩, _, rfl⟩
    dsimp only
    rw [wbOrbFast_eq O orb5 horb5 blk piIdx a b, wbOrbFast_eq O orb5 horb5 blk piIdx b a]
    let k_ab := finOfPerm6 (perm6OfFin piIdx * blk.tbl a b * (perm6OfFin piIdx)⁻¹)
    have hlt : O.orb k_ab.1 < norb := O.orb_lt k_ab
    refine ⟨hlt, ?_⟩
    rw [hinvFast ⟨O.orb k_ab.1, hlt⟩]
    have hinv_ab :
        perm6OfFin piIdx * blk.tbl b a * (perm6OfFin piIdx)⁻¹ = (perm6OfFin k_ab)⁻¹ := by
      dsimp only [k_ab]; rw [perm6OfFin_finOfPerm6, ← blk.tbl_inv a b]; group
    rw [hinv_ab, O.invOrb_spec k_ab]
  have hsym_bd : ∀ k < norb, k < 2 ^ d ∧ invOrbFast k < 2 ^ d := fun k hk => by
    rw [hinvFast ⟨k, hk⟩]
    exact ⟨lt_of_lt_of_le hk O.hnorb, lt_of_lt_of_le (O.invOrb_lt ⟨k, hk⟩) O.hnorb⟩
  set upperBT := foldUpperOnlyInt (d := d) orb5 blk (mkPreCs blk piIdx cs) (BT.zero 0 d)
  set diagBT := foldDiagInt (d := d) orb5 blk (mkPreCs blk piIdx cs) (BT.zero 0 d)
  rw [symmetrizeInt_dotC invOrbFast upperBT (orbSum6 O A) norb diagBT hsym_bd]
  let val2 : Nat → ℂ := fun o => if o < norb then orbSum6 O A o + orbSum6 O A (invOrbFast o) else 0
  have hsum_eq_dotC :
      ∑ i : Fin norb, (upperBT.get i.1 : ℂ) * (orbSum6 O A i.1 + orbSum6 O A (invOrbFast i.1)) =
        upperBT.dotC (fun x : ℤ => (x : ℂ)) val2 := by
    unfold BT.dotC
    have hfilt :
        ∑ i : Fin (2 ^ d), (upperBT.get i.1 : ℂ) * val2 i.1 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ d) => i.1 < norb),
          (upperBT.get i.1 : ℂ) * val2 i.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 < norb <;> simp [hi, val2]
    rw [hfilt]
    refine (Finset.sum_bij (fun c _ => (⟨c.1, lt_of_lt_of_le c.2 O.hnorb⟩ : Fin (2 ^ d)))
      ?_ ?_ ?_ ?_)
    · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩
    · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
    · intro i hi
      exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro c _; simp [val2, c.2]
  rw [hsum_eq_dotC]
  have hdiag_eq :
      diagBT.dotC (fun x : ℤ => (x : ℂ)) (orbSum6 O A) =
        ((mkPreCs blk piIdx cs).map fun p =>
          star (p.2.2 : ℂ) * (p.2.2 : ℂ) * orbSum6 O A (wbOrbFast orb5 blk p.1 p.2.1 p.1 p.2.1)).sum := by
    dsimp only [diagBT]
    rw [foldDiagInt_dotC orb5 blk (orbSum6 O A) _
      (fun p hp => lt_of_lt_of_le (hpair_lt p hp p hp).1 O.hnorb),
      BT.dotC_zero (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp), zero_add]
    congr 1; refine List.map_congr_left fun p _ => ?_
    simp only [Complex.star_def, map_intCast]
  have hupper_eq :
      upperBT.dotC (fun x : ℤ => (x : ℂ)) val2 =
        upperPairsSum (fun p q =>
          star (p.2.2 : ℂ) * (q.2.2 : ℂ) * orbSum6 O A (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1) +
          star (q.2.2 : ℂ) * (p.2.2 : ℂ) * orbSum6 O A (wbOrbFast orb5 blk q.1 q.2.1 p.1 p.2.1))
          (mkPreCs blk piIdx cs) := by
    dsimp only [upperBT]
    rw [foldUpperOnlyInt_dotC orb5 blk val2 _
      (fun p hp q hq => lt_of_lt_of_le (hpair_lt p hp q hq).1 O.hnorb),
      BT.dotC_zero (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp), zero_add]
    refine upperPairsSum_congr _ fun p hp q hq => ?_
    have hlt := hpair_lt p hp q hq
    simp only [val2, if_pos hlt.1, ← hlt.2, Complex.star_def, map_intCast]
    ring
  rw [hdiag_eq, hupper_eq,
    diag_add_upper_eq_double_sum (fun p : P6 × P6 × ℤ => (p.2.2 : ℂ))
      (fun p q => orbSum6 O A (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1)) (mkPreCs blk piIdx cs)]
  let fPair : Fin blk.rd → Fin blk.rd → ℂ := fun a b =>
    ∑ g : H, permProd A ((g.1 * perm6OfFin piIdx) * blk.tbl a b * (g.1 * perm6OfFin piIdx)⁻¹)
  have hmap :
      ((mkPreCs blk piIdx cs).map fun p => ((mkPreCs blk piIdx cs).map fun q =>
        star (p.2.2 : ℂ) * (q.2.2 : ℂ) * orbSum6 O A (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1)).sum).sum =
      ((cs.map fun p => (p.1, (p.2 : ℂ))).map fun p =>
        ((cs.map fun q => (q.1, (q.2 : ℂ))).map fun q =>
          star p.2 * q.2 * fPair p.1 q.1).sum).sum := by
    simp only [mkPreCs, List.map_map, Function.comp_def]
    congr 1; refine List.map_congr_left fun p _ => ?_
    congr 1; refine List.map_congr_left fun q _ => ?_
    rw [wbOrbFast_eq O orb5 horb5 blk piIdx p.1 q.1]
    have horb : orbSum6 O A (O.orb (finOfPerm6 (perm6OfFin piIdx * blk.tbl p.1 q.1 * (perm6OfFin piIdx)⁻¹)).1) =
        fPair p.1 q.1 := by
      have hlt := O.orb_lt (finOfPerm6 (perm6OfFin piIdx * blk.tbl p.1 q.1 * (perm6OfFin piIdx)⁻¹))
      dsimp only [orbSum6, fPair]
      rw [dif_pos hlt]
      let k0 := finOfPerm6 (perm6OfFin piIdx * blk.tbl p.1 q.1 * (perm6OfFin piIdx)⁻¹)
      let h0 : H := ⟨perm6OfFin (O.toRep k0), O.toRep_mem k0⟩
      refine Fintype.sum_equiv (Equiv.mulRight h0⁻¹) _ _ fun g => ?_
      change permProd A (g.1 * perm6OfFin (O.rep ⟨O.orb k0.1, hlt⟩) * g.1⁻¹) =
        permProd A (((g * h0⁻¹).1 * perm6OfFin piIdx) * blk.tbl p.1 q.1 * ((g * h0⁻¹).1 * perm6OfFin piIdx)⁻¹)
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, h0]
      rw [← O.toRep_conj k0]
      dsimp only [k0]
      rw [perm6OfFin_finOfPerm6]
      apply congrArg (permProd A)
      group
    rw [horb]
  rw [hmap, sparse_double_sum_eq_gen (cs.map fun p => (p.1, (p.2 : ℂ))) fPair]
  let cVec : Fin blk.rd → ℂ := fun a =>
    (((cs.map fun p => (p.1, (p.2 : ℂ))).filter fun p => p.1 == a).map fun p => p.2).sum
  have hswap :
      ∑ a : Fin blk.rd, ∑ b : Fin blk.rd, star (cVec a) * cVec b * fPair a b =
      ∑ g : H, ∑ a : Fin blk.rd, ∑ b : Fin blk.rd,
        star (cVec a) * cVec b *
          permProd A ((g.1 * perm6OfFin piIdx) * blk.tbl a b * (g.1 * perm6OfFin piIdx)⁻¹) := by
    dsimp only [fPair]
    calc
      ∑ a, ∑ b, star (cVec a) * cVec b *
            ∑ g : H, permProd A ((g.1 * perm6OfFin piIdx) * blk.tbl a b * (g.1 * perm6OfFin piIdx)⁻¹)
          = ∑ a, ∑ b, ∑ g : H, star (cVec a) * cVec b *
              permProd A ((g.1 * perm6OfFin piIdx) * blk.tbl a b * (g.1 * perm6OfFin piIdx)⁻¹) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
      _ = ∑ a, ∑ g : H, ∑ b, star (cVec a) * cVec b *
            permProd A ((g.1 * perm6OfFin piIdx) * blk.tbl a b * (g.1 * perm6OfFin piIdx)⁻¹) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap, Complex.re_sum]
  exact Finset.sum_nonneg fun g _ =>
    gram_sos_conj_nonneg blk.tbl (fun hB => blk.sos_nonneg hB) hA (g.1 * perm6OfFin piIdx) cVec

private lemma foldRowUpperGauss_dotC {d : ℕ}
    (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon) (val : Nat → ℂ)
    (pa ipa : P6) (ca : ZGauss) (rest : List (P6 × P6 × ZGauss))
    (hbound : ∀ q ∈ rest, wbOrbFast orb5 blk pa ipa q.1 q.2.1 < 2 ^ d)
    (acc : BT ZGauss d) :
    (foldRowUpperGauss orb5 blk pa ipa (zgConjFast ca) rest acc).dotC ZGauss.toC val =
      acc.dotC ZGauss.toC val +
        (rest.map fun q => star ca.toC * q.2.2.toC * val (wbOrbFast orb5 blk pa ipa q.1 q.2.1)).sum := by
  induction rest generalizing acc with
  | nil => simp [foldRowUpperGauss]
  | cons q qs ih =>
    rcases q with ⟨pb, ipb, cb⟩
    have hq := hbound (pb, ipb, cb) (by simp)
    have hqs : ∀ x ∈ qs, wbOrbFast orb5 blk pa ipa x.1 x.2.1 < 2 ^ d :=
      fun x hx => hbound x (by simp [hx])
    dsimp only [foldRowUpperGauss]
    rw [strictNat_eq, strictZGauss_eq, strictBT_eq, addAtFastGauss_eq, ih hqs,
      BT.dotC_addAt ZGauss.add ZGauss.toC ZGauss.toC_add acc _ hq,
      zgMulFast_eq, zgConjFast_eq, ZGauss.toC_mul, ZGauss.toC_conj]
    simp only [List.map_cons, List.sum_cons]; ring

private lemma foldUpperOnlyGauss_dotC {d : ℕ}
    (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon) (val : Nat → ℂ)
    (l : List (P6 × P6 × ZGauss))
    (hbound : ∀ p ∈ l, ∀ q ∈ l, wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1 < 2 ^ d)
    (acc : BT ZGauss d) :
    (foldUpperOnlyGauss orb5 blk l acc).dotC ZGauss.toC val =
      acc.dotC ZGauss.toC val +
        upperPairsSum (fun p q => star p.2.2.toC * q.2.2.toC * val (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1)) l := by
  induction l generalizing acc with
  | nil => simp [foldUpperOnlyGauss, upperPairsSum]
  | cons p rest ih =>
    rcases p with ⟨pa, ipa, ca⟩
    have hrest : ∀ x ∈ rest, ∀ y ∈ rest, wbOrbFast orb5 blk x.1 x.2.1 y.1 y.2.1 < 2 ^ d :=
      fun x hx y hy => hbound x (by simp [hx]) y (by simp [hy])
    have hrow : ∀ q ∈ rest, wbOrbFast orb5 blk pa ipa q.1 q.2.1 < 2 ^ d :=
      fun q hq => hbound (pa, ipa, ca) (by simp) q (by simp [hq])
    dsimp only [foldUpperOnlyGauss]
    rw [strictZGauss_eq, strictBT_eq, ih hrest, foldRowUpperGauss_dotC orb5 blk val pa ipa ca rest hrow]
    simp only [upperPairsSum]; ring

private lemma foldDiagGauss_dotC {d : ℕ}
    (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon) (val : Nat → ℂ)
    (l : List (P6 × P6 × ZGauss))
    (hbound : ∀ p ∈ l, wbOrbFast orb5 blk p.1 p.2.1 p.1 p.2.1 < 2 ^ d)
    (acc : BT ZGauss d) :
    (foldDiagGauss orb5 blk l acc).dotC ZGauss.toC val =
      acc.dotC ZGauss.toC val +
        (l.map fun p => star p.2.2.toC * p.2.2.toC * val (wbOrbFast orb5 blk p.1 p.2.1 p.1 p.2.1)).sum := by
  induction l generalizing acc with
  | nil => simp [foldDiagGauss]
  | cons p rest ih =>
    rcases p with ⟨pa, ipa, ca⟩
    have hp := hbound (pa, ipa, ca) (by simp)
    have hrest : ∀ x ∈ rest, wbOrbFast orb5 blk x.1 x.2.1 x.1 x.2.1 < 2 ^ d :=
      fun x hx => hbound x (by simp [hx])
    dsimp only [foldDiagGauss]
    rw [strictNat_eq, strictZGauss_eq, strictZGauss_eq, strictBT_eq, addAtFastGauss_eq, ih hrest,
      BT.dotC_addAt ZGauss.add ZGauss.toC ZGauss.toC_add acc _ hp,
      zgMulFast_eq, zgConjFast_eq, ZGauss.toC_mul, ZGauss.toC_conj]
    simp only [List.map_cons, List.sum_cons]; ring

private lemma symmetrizeGauss_dotC {d : ℕ} (invOrb : Nat → Nat) (upperBT : BT ZGauss d) (val : Nat → ℂ) :
    ∀ (n : ℕ) (acc : BT ZGauss d),
      (∀ k < n, k < 2 ^ d ∧ invOrb k < 2 ^ d) →
      (symmetrizeGauss invOrb upperBT n acc).dotC ZGauss.toC val =
        acc.dotC ZGauss.toC val +
          ∑ i : Fin n, ((upperBT.get i.1).toC * val i.1 + star (upperBT.get i.1).toC * val (invOrb i.1))
  | 0, acc, _ => by simp [symmetrizeGauss]
  | n + 1, acc, hbd => by
    have hn : n < 2 ^ d ∧ invOrb n < 2 ^ d := hbd n (Nat.lt_succ_self n)
    have hprev : ∀ k < n, k < 2 ^ d ∧ invOrb k < 2 ^ d :=
      fun k hk => hbd k (Nat.lt_trans hk (Nat.lt_succ_self n))
    rw [Fin.sum_univ_castSucc]
    dsimp only [symmetrizeGauss]
    rw [strictZGauss_eq, strictNat_eq, strictBT_eq, strictZGauss_eq, strictBT_eq,
      addAtFastGauss_eq, addAtFastGauss_eq,
      symmetrizeGauss_dotC invOrb upperBT val n _ hprev,
      BT.dotC_addAt ZGauss.add ZGauss.toC ZGauss.toC_add _ _ hn.2,
      BT.dotC_addAt ZGauss.add ZGauss.toC ZGauss.toC_add acc _ hn.1,
      zgConjFast_eq, ZGauss.toC_conj]
    simp only [Fin.val_castSucc, Fin.val_last]; ring

open scoped Classical in
/-- **Fast single-term soundness (`ZGauss`, arbitrary `invOrb`):**
only 1 `addAtFastGauss` per pair + O(norb) post-symmetrization (~2.5× faster than `evalPreCsGauss`). -/
theorem termGaussFast_dotC_nonneg {H : Subgroup (Equiv.Perm (Fin 6))} {norb d : ℕ}
    (O : OrbitData6 H norb d)
    (orb5 : Nat → Nat → Nat → Nat → Nat → Nat)
    (horb5 : ∀ k : Fin 720,
      orb5 (p6OfNat k.1).p0 (p6OfNat k.1).p1 (p6OfNat k.1).p2 (p6OfNat k.1).p3 (p6OfNat k.1).p4 =
        O.orb k.1)
    (invOrbFast : Nat → Nat)
    (hinvFast : ∀ c : Fin norb, invOrbFast c.1 = O.invOrb c.1)
    (blk : WB6Canon) (piIdx : Fin 720) (cs : List (Fin blk.rd × ZGauss))
    (preCs : List (P6 × P6 × ZGauss)) (hpre : mkPreCs blk piIdx cs = preCs)
    (resBT : BT ZGauss d) (hbt : evalPreCsGaussFast (d := d) norb orb5 invOrbFast blk preCs = resBT)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (resBT.dotC ZGauss.toC (orbSum6 O A)).re := by
  subst hbt; subst hpre
  unfold evalPreCsGaussFast
  rw [strictBT_eq, strictBT_eq]
  have hpair_lt : ∀ p ∈ mkPreCs blk piIdx cs, ∀ q ∈ mkPreCs blk piIdx cs,
      wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1 < norb ∧
      wbOrbFast orb5 blk q.1 q.2.1 p.1 p.2.1 =
        invOrbFast (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1) := by
    intro p hp q hq
    rcases List.mem_map.mp hp with ⟨⟨a, ca⟩, _, rfl⟩
    rcases List.mem_map.mp hq with ⟨⟨b, cb⟩, _, rfl⟩
    dsimp only
    rw [wbOrbFast_eq O orb5 horb5 blk piIdx a b, wbOrbFast_eq O orb5 horb5 blk piIdx b a]
    let k_ab := finOfPerm6 (perm6OfFin piIdx * blk.tbl a b * (perm6OfFin piIdx)⁻¹)
    have hlt : O.orb k_ab.1 < norb := O.orb_lt k_ab
    refine ⟨hlt, ?_⟩
    rw [hinvFast ⟨O.orb k_ab.1, hlt⟩]
    have hinv_ab :
        perm6OfFin piIdx * blk.tbl b a * (perm6OfFin piIdx)⁻¹ = (perm6OfFin k_ab)⁻¹ := by
      dsimp only [k_ab]; rw [perm6OfFin_finOfPerm6, ← blk.tbl_inv a b]; group
    rw [hinv_ab, O.invOrb_spec k_ab]
  have hsym_bd : ∀ k < norb, k < 2 ^ d ∧ invOrbFast k < 2 ^ d := fun k hk => by
    rw [hinvFast ⟨k, hk⟩]
    exact ⟨lt_of_lt_of_le hk O.hnorb, lt_of_lt_of_le (O.invOrb_lt ⟨k, hk⟩) O.hnorb⟩
  set upperBT := foldUpperOnlyGauss (d := d) orb5 blk (mkPreCs blk piIdx cs) (BT.zero ZGauss.zero d)
  set diagBT := foldDiagGauss (d := d) orb5 blk (mkPreCs blk piIdx cs) (BT.zero ZGauss.zero d)
  rw [symmetrizeGauss_dotC invOrbFast upperBT (orbSum6 O A) norb diagBT hsym_bd]
  let valA : Nat → ℂ := fun o => if o < norb then orbSum6 O A o else 0
  let valB : Nat → ℂ := fun o => if o < norb then star (orbSum6 O A (invOrbFast o)) else 0
  have hsum_split :
      ∑ i : Fin norb,
        ((upperBT.get i.1).toC * orbSum6 O A i.1 +
          star (upperBT.get i.1).toC * orbSum6 O A (invOrbFast i.1)) =
      upperBT.dotC ZGauss.toC valA + star (upperBT.dotC ZGauss.toC valB) := by
    rw [Finset.sum_add_distrib]
    have hA_eq : ∑ i : Fin norb, (upperBT.get i.1).toC * orbSum6 O A i.1 =
        upperBT.dotC ZGauss.toC valA := by
      unfold BT.dotC
      have hfilt : ∑ i : Fin (2 ^ d), (upperBT.get i.1).toC * valA i.1 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ d) => i.1 < norb),
            (upperBT.get i.1).toC * valA i.1 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.1 < norb <;> simp [hi, valA]
      rw [hfilt]
      refine Finset.sum_bij (fun c _ => (⟨c.1, lt_of_lt_of_le c.2 O.hnorb⟩ : Fin (2 ^ d))) ?_ ?_ ?_ ?_
      · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩
      · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
      · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro c _; simp [valA, c.2]
    have hB_eq : ∑ i : Fin norb, star (upperBT.get i.1).toC * orbSum6 O A (invOrbFast i.1) =
        star (upperBT.dotC ZGauss.toC valB) := by
      unfold BT.dotC
      rw [star_sum]
      have hfilt : ∑ i : Fin (2 ^ d), star ((upperBT.get i.1).toC * valB i.1) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ d) => i.1 < norb),
            star ((upperBT.get i.1).toC * valB i.1) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.1 < norb <;> simp [hi, valB]
      rw [hfilt]
      refine Finset.sum_bij (fun c _ => (⟨c.1, lt_of_lt_of_le c.2 O.hnorb⟩ : Fin (2 ^ d))) ?_ ?_ ?_ ?_
      · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩
      · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
      · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro c _; simp [valB, c.2, star_mul', mul_comm]
    rw [hA_eq, hB_eq]
  rw [hsum_split]
  have hdiag_eq :
      diagBT.dotC ZGauss.toC (orbSum6 O A) =
        ((mkPreCs blk piIdx cs).map fun p =>
          star p.2.2.toC * p.2.2.toC * orbSum6 O A (wbOrbFast orb5 blk p.1 p.2.1 p.1 p.2.1)).sum := by
    dsimp only [diagBT]
    rw [foldDiagGauss_dotC orb5 blk (orbSum6 O A) _
      (fun p hp => lt_of_lt_of_le (hpair_lt p hp p hp).1 O.hnorb),
      BT.dotC_zero ZGauss.zero ZGauss.toC ZGauss.toC_zero, zero_add]
  have hupperA :
      upperBT.dotC ZGauss.toC valA =
        upperPairsSum (fun p q =>
          star p.2.2.toC * q.2.2.toC * orbSum6 O A (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1))
          (mkPreCs blk piIdx cs) := by
    dsimp only [upperBT]
    rw [foldUpperOnlyGauss_dotC orb5 blk valA _
      (fun p hp q hq => lt_of_lt_of_le (hpair_lt p hp q hq).1 O.hnorb),
      BT.dotC_zero ZGauss.zero ZGauss.toC ZGauss.toC_zero, zero_add]
    refine upperPairsSum_congr _ fun p hp q hq => ?_
    simp only [valA, if_pos (hpair_lt p hp q hq).1]
  have hupperB :
      star (upperBT.dotC ZGauss.toC valB) =
        upperPairsSum (fun p q =>
          star q.2.2.toC * p.2.2.toC * orbSum6 O A (wbOrbFast orb5 blk q.1 q.2.1 p.1 p.2.1))
          (mkPreCs blk piIdx cs) := by
    dsimp only [upperBT]
    rw [foldUpperOnlyGauss_dotC orb5 blk valB _
      (fun p hp q hq => lt_of_lt_of_le (hpair_lt p hp q hq).1 O.hnorb),
      BT.dotC_zero ZGauss.zero ZGauss.toC ZGauss.toC_zero, zero_add, upperPairsSum_star]
    refine upperPairsSum_congr _ fun p hp q hq => ?_
    have hlt := hpair_lt p hp q hq
    simp only [valB, if_pos hlt.1, ← hlt.2, star_mul', star_star]; ring
  have hupper_comb :
      upperBT.dotC ZGauss.toC valA + star (upperBT.dotC ZGauss.toC valB) =
        upperPairsSum (fun p q =>
          star p.2.2.toC * q.2.2.toC * orbSum6 O A (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1) +
          star q.2.2.toC * p.2.2.toC * orbSum6 O A (wbOrbFast orb5 blk q.1 q.2.1 p.1 p.2.1))
          (mkPreCs blk piIdx cs) := by
    rw [hupperA, hupperB, ← upperPairsSum_add]
  rw [hdiag_eq, hupper_comb,
    diag_add_upper_eq_double_sum (fun p : P6 × P6 × ZGauss => p.2.2.toC)
      (fun p q => orbSum6 O A (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1)) (mkPreCs blk piIdx cs)]
  let fPair : Fin blk.rd → Fin blk.rd → ℂ := fun a b =>
    ∑ g : H, permProd A ((g.1 * perm6OfFin piIdx) * blk.tbl a b * (g.1 * perm6OfFin piIdx)⁻¹)
  have hmap :
      ((mkPreCs blk piIdx cs).map fun p => ((mkPreCs blk piIdx cs).map fun q =>
        star p.2.2.toC * q.2.2.toC * orbSum6 O A (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1)).sum).sum =
      ((cs.map fun p => (p.1, p.2.toC)).map fun p =>
        ((cs.map fun q => (q.1, q.2.toC)).map fun q =>
          star p.2 * q.2 * fPair p.1 q.1).sum).sum := by
    simp only [mkPreCs, List.map_map, Function.comp_def]
    congr 1; refine List.map_congr_left fun p _ => ?_
    congr 1; refine List.map_congr_left fun q _ => ?_
    rw [wbOrbFast_eq O orb5 horb5 blk piIdx p.1 q.1]
    have horb : orbSum6 O A (O.orb (finOfPerm6 (perm6OfFin piIdx * blk.tbl p.1 q.1 * (perm6OfFin piIdx)⁻¹)).1) =
        fPair p.1 q.1 := by
      have hlt := O.orb_lt (finOfPerm6 (perm6OfFin piIdx * blk.tbl p.1 q.1 * (perm6OfFin piIdx)⁻¹))
      dsimp only [orbSum6, fPair]
      rw [dif_pos hlt]
      let k0 := finOfPerm6 (perm6OfFin piIdx * blk.tbl p.1 q.1 * (perm6OfFin piIdx)⁻¹)
      let h0 : H := ⟨perm6OfFin (O.toRep k0), O.toRep_mem k0⟩
      refine Fintype.sum_equiv (Equiv.mulRight h0⁻¹) _ _ fun g => ?_
      change permProd A (g.1 * perm6OfFin (O.rep ⟨O.orb k0.1, hlt⟩) * g.1⁻¹) =
        permProd A (((g * h0⁻¹).1 * perm6OfFin piIdx) * blk.tbl p.1 q.1 * ((g * h0⁻¹).1 * perm6OfFin piIdx)⁻¹)
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, h0]
      rw [← O.toRep_conj k0]
      dsimp only [k0]
      rw [perm6OfFin_finOfPerm6]
      apply congrArg (permProd A)
      group
    rw [horb]
  rw [hmap, sparse_double_sum_eq_gen (cs.map fun p => (p.1, p.2.toC)) fPair]
  let cVec : Fin blk.rd → ℂ := fun a =>
    (((cs.map fun p => (p.1, p.2.toC)).filter fun p => p.1 == a).map fun p => p.2).sum
  have hswap :
      ∑ a : Fin blk.rd, ∑ b : Fin blk.rd, star (cVec a) * cVec b * fPair a b =
      ∑ g : H, ∑ a : Fin blk.rd, ∑ b : Fin blk.rd,
        star (cVec a) * cVec b *
          permProd A ((g.1 * perm6OfFin piIdx) * blk.tbl a b * (g.1 * perm6OfFin piIdx)⁻¹) := by
    dsimp only [fPair]
    calc
      ∑ a, ∑ b, star (cVec a) * cVec b *
            ∑ g : H, permProd A ((g.1 * perm6OfFin piIdx) * blk.tbl a b * (g.1 * perm6OfFin piIdx)⁻¹)
          = ∑ a, ∑ b, ∑ g : H, star (cVec a) * cVec b *
              permProd A ((g.1 * perm6OfFin piIdx) * blk.tbl a b * (g.1 * perm6OfFin piIdx)⁻¹) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
      _ = ∑ a, ∑ g : H, ∑ b, star (cVec a) * cVec b *
            permProd A ((g.1 * perm6OfFin piIdx) * blk.tbl a b * (g.1 * perm6OfFin piIdx)⁻¹) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap, Complex.re_sum]
  exact Finset.sum_nonneg fun g _ =>
    gram_sos_conj_nonneg blk.tbl (fun hB => blk.sos_nonneg hB) hA (g.1 * perm6OfFin piIdx) cVec

/-! ### Section 4: Chunk-Combining Helpers for Sharded Masters -/

/-- Combine two nonnegative `BT` chunks via `BT.zipWith add` in O(1) proof size. -/
theorem zipWith_add_dotC_nonneg {R : Type} {d : ℕ}
    (add : R → R → R) (toC : R → ℂ) (hadd : ∀ x y, toC (add x y) = toC x + toC y)
    (val : Nat → ℂ) (t1 t2 : BT R d)
    (h1 : 0 ≤ (t1.dotC toC val).re) (h2 : 0 ≤ (t2.dotC toC val).re) :
    0 ≤ ((BT.zipWith add t1 t2).dotC toC val).re := by
  rw [BT.dotC_zipWith_add add toC hadd, Complex.add_re]
  exact add_nonneg h1 h2

/-- O(1)-per-element term-mode constructor for `∀ p ∈ items, P p` (avoids tactic overhead on large lists). -/
lemma forall_mem_cons_fast {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hxs y h

/-- Term-mode base case for `∀ p ∈ [], P p`. -/
lemma forall_mem_nil_fast {α : Type} {P : α → Prop} : ∀ y ∈ ([] : List α), P y :=
  fun _ h => nomatch h

end LiebOrder6
