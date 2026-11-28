import Conjectures.LiebOrder5.Order5Complete
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Complete Classification of Transitive Subgroups of `S_6` (All 16 Conjugacy Classes)

This file proves the complete structural classification theorem `transitive_subgroup_S6_classify`:
every transitive subgroup `H : Subgroup (Equiv.Perm (Fin 6))` is conjugate in `Equiv.Perm (Fin 6)`
to one of the 16 canonical transitive subgroups `tcC41 .. tcC56` (`canonTransGroup 0 .. 15`),
matching the exact canonical generators of `S6_COMPLETE_SCREEN_REPORT.md` and `certificates_order6_inside.json`.

## Proof Architecture
1. **Imprimitivity when `5 ∤ |H|` (`imprimitive_of_not_five_dvd`):**
   - If `Stab_H(0)` fixes a second point `a ≠ 0`, `Fix(Stab_H(0))` is a block of size `2, 3,` or `6`
     (and if `|H| = 6`, its unique normal `C_3` has orbits of size `3`).
   - If `Stab_H(0)` fixes no `a ≠ 0`, then `|Stab_H(0)| ∈ {6, 12}` and `|H| ∈ {36, 72}`;
     Sylow-3 analysis on `H` and on the kernel of the conjugation action `H →* Perm (Sylow 3 H)`
     produces a normal 3-subgroup `N ⊴ H` of order `3` or `9`, whose orbits are 2 blocks of size `3`.
2. **Block of size 3 (`classify_of_block3`):**
   Conjugate into `tcC53 = S_3 ≀ C_2` (order 72), normalize `K = H ∩ (S_3 × S_3)` to 6 explicit
   subgroups, and classify all 13 transitive extensions into `C41, C42, C44, C45, C49, C50, C53`.
3. **Block of size 2 (`classify_of_block2`):**
   Conjugate into `tcC51 = C_2 ≀ S_3` (order 48), classify `K = H ∩ C_2^3` (4 `C_3`-invariant
   subgroups) and block quotient `π(H) ∈ {C_3, S_3}` into `C41, C42, C43, C44, C46, C47, C48, C51`.
4. **Order divisible by 5 (`classify_of_five_dvd`):**
   Conjugate a 5-cycle to `c5_54 ∈ tcC54 = PGL(2,5)`.
   - If `H' ≤ tcC54`, `30 ∣ |H'| ∣ 120` and `C52' = tcC54 ∩ A_6` has 45 odd-order elements
     (no index-2 subgroup) and no normal `C_5` in transitive `H'`, forcing `H' = C52'` or `tcC54`.
   - If `∃ g ∈ H' \ tcC54`, double-coset reduction by `C_5` reduces `g` to `Fin 24`, yielding
     an explicit word `w ∈ Stab_{H'}(1) \ N(C_5)`; Sylow-5 + simplicity of `A_5` and `A_6`
     (`alternatingGroup.normal_subgroup_eq_bot_or_eq_top`) force `H' = A_6` (`tcC55`) or `S_6` (`tcC56`).

Zero `sorry`, zero `native_decide`, zero external axioms.
-/

open Equiv Finset LiebOrder5

namespace LiebOrder6

/-! ## 1. Computable Definitions, Canonical Generators, and Verified Word Tables -/

/-- Computable permutation constructor on `Fin 6`. -/
def mkPerm6 (f g : Fin 6 → Fin 6) (hl : ∀ x : Fin 6, g (f x) = x) (hr : ∀ x : Fin 6, f (g x) = x) :
    Equiv.Perm (Fin 6) :=
  ⟨f, g, hl, hr⟩

/-- Evaluate a binary word `List Bool` (`false ↦ a`, `true ↦ b`) in a group. -/
private def evalWord {G : Type*} [Group G] (a b : G) : List Bool → G
  | [] => 1
  | false :: ws => a * evalWord a b ws
  | true :: ws => b * evalWord a b ws

/-- Evaluate an index word `List ℕ` over a generator list `gs`. -/
private def evalIdx {G : Type*} [Group G] (gs : List G) : List ℕ → G
  | [] => 1
  | i :: is => gs.getD i 1 * evalIdx gs is

def g1 : Equiv.Perm (Fin 6) := mkPerm6 ![0, 1, 2, 3, 5, 4] ![0, 1, 2, 3, 5, 4] (by decide) (by decide)
def g2 : Equiv.Perm (Fin 6) := mkPerm6 ![0, 1, 2, 4, 3, 5] ![0, 1, 2, 4, 3, 5] (by decide) (by decide)
def g3 : Equiv.Perm (Fin 6) := mkPerm6 ![0, 1, 2, 4, 5, 3] ![0, 1, 2, 5, 3, 4] (by decide) (by decide)
def g7 : Equiv.Perm (Fin 6) := mkPerm6 ![0, 1, 3, 2, 5, 4] ![0, 1, 3, 2, 5, 4] (by decide) (by decide)
def g9 : Equiv.Perm (Fin 6) := mkPerm6 ![0, 1, 3, 4, 5, 2] ![0, 1, 5, 2, 3, 4] (by decide) (by decide)
def g10 : Equiv.Perm (Fin 6) := mkPerm6 ![0, 1, 3, 5, 2, 4] ![0, 1, 4, 2, 5, 3] (by decide) (by decide)
def g67 : Equiv.Perm (Fin 6) := mkPerm6 ![0, 3, 5, 1, 4, 2] ![0, 3, 5, 1, 4, 2] (by decide) (by decide)
def g81 : Equiv.Perm (Fin 6) := mkPerm6 ![0, 4, 2, 3, 5, 1] ![0, 5, 2, 3, 1, 4] (by decide) (by decide)
def g136 : Equiv.Perm (Fin 6) := mkPerm6 ![1, 0, 4, 5, 2, 3] ![1, 0, 4, 5, 2, 3] (by decide) (by decide)
def g148 : Equiv.Perm (Fin 6) := mkPerm6 ![1, 2, 0, 5, 3, 4] ![2, 0, 1, 4, 5, 3] (by decide) (by decide)
def g151 : Equiv.Perm (Fin 6) := mkPerm6 ![1, 2, 3, 0, 5, 4] ![3, 0, 1, 2, 5, 4] (by decide) (by decide)
def g152 : Equiv.Perm (Fin 6) := mkPerm6 ![1, 2, 3, 4, 0, 5] ![4, 0, 1, 2, 3, 5] (by decide) (by decide)
def g160 : Equiv.Perm (Fin 6) := mkPerm6 ![1, 2, 4, 5, 0, 3] ![4, 0, 1, 5, 2, 3] (by decide) (by decide)
def g161 : Equiv.Perm (Fin 6) := mkPerm6 ![1, 2, 4, 5, 3, 0] ![5, 0, 1, 4, 2, 3] (by decide) (by decide)
def g186 : Equiv.Perm (Fin 6) := mkPerm6 ![1, 3, 5, 0, 2, 4] ![3, 0, 4, 1, 5, 2] (by decide) (by decide)
def g197 : Equiv.Perm (Fin 6) := mkPerm6 ![1, 4, 0, 5, 3, 2] ![2, 0, 5, 4, 1, 3] (by decide) (by decide)
def g208 : Equiv.Perm (Fin 6) := mkPerm6 ![1, 4, 3, 5, 0, 2] ![4, 0, 5, 2, 1, 3] (by decide) (by decide)
def g316 : Equiv.Perm (Fin 6) := mkPerm6 ![2, 4, 0, 5, 1, 3] ![2, 4, 0, 5, 1, 3] (by decide) (by decide)
def g320 : Equiv.Perm (Fin 6) := mkPerm6 ![2, 4, 1, 3, 0, 5] ![4, 2, 0, 3, 1, 5] (by decide) (by decide)
def g341 : Equiv.Perm (Fin 6) := mkPerm6 ![2, 5, 0, 4, 3, 1] ![2, 5, 0, 4, 3, 1] (by decide) (by decide)
def g347 : Equiv.Perm (Fin 6) := mkPerm6 ![2, 5, 1, 4, 3, 0] ![5, 2, 0, 4, 3, 1] (by decide) (by decide)

def tcC41 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure ({g208, g341} : Set (Equiv.Perm (Fin 6)))
def tcC42 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure ({g197, g197} : Set (Equiv.Perm (Fin 6)))
def tcC43 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure ({g67, g148} : Set (Equiv.Perm (Fin 6)))
def tcC44 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure ({g67, g136} : Set (Equiv.Perm (Fin 6)))
def tcC45 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure ({g81, g136} : Set (Equiv.Perm (Fin 6)))
def tcC46 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure ({g7, g347} : Set (Equiv.Perm (Fin 6)))
def tcC47 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure ({g9, g316} : Set (Equiv.Perm (Fin 6)))
def tcC48 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure ({g2, g186} : Set (Equiv.Perm (Fin 6)))
def tcC49 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure ({g7, g160} : Set (Equiv.Perm (Fin 6)))
def tcC50 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure ({g7, g161} : Set (Equiv.Perm (Fin 6)))
def tcC51 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure ({g7, g320} : Set (Equiv.Perm (Fin 6)))
def tcC52 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure ({g7, g148} : Set (Equiv.Perm (Fin 6)))
def tcC53 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure ({g1, g160} : Set (Equiv.Perm (Fin 6)))
def tcC54 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure ({g10, g148} : Set (Equiv.Perm (Fin 6)))
def tcC55 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure ({g3, g151} : Set (Equiv.Perm (Fin 6)))
def tcC56 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure ({g1, g152} : Set (Equiv.Perm (Fin 6)))

def canonGenA (i : Fin 16) : Equiv.Perm (Fin 6) :=
  match i.1 with
  | 0 => g208 | 1 => g197 | 2 => g67 | 3 => g67
  | 4 => g81 | 5 => g7 | 6 => g9 | 7 => g2
  | 8 => g7 | 9 => g7 | 10 => g7 | 11 => g7
  | 12 => g1 | 13 => g10 | 14 => g3 | _ => g1
def canonGenB (i : Fin 16) : Equiv.Perm (Fin 6) :=
  match i.1 with
  | 0 => g341 | 1 => g197 | 2 => g148 | 3 => g136
  | 4 => g136 | 5 => g347 | 6 => g316 | 7 => g186
  | 8 => g160 | 9 => g161 | 10 => g320 | 11 => g148
  | 12 => g160 | 13 => g148 | 14 => g151 | _ => g152

/-- The 16 canonical transitive subgroups of `S_6` (`0 ↦ C41`, ..., `15 ↦ C56`). -/
def canonTransGroup (i : Fin 16) : Subgroup (Equiv.Perm (Fin 6)) :=
  Subgroup.closure ({canonGenA i, canonGenB i} : Set (Equiv.Perm (Fin 6)))

/-- Computable enumeration of `S_3`. -/
private def s3E : Fin 6 → Equiv.Perm (Fin 3)
  | ⟨0, _⟩ => ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩
  | ⟨1, _⟩ => ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
  | ⟨2, _⟩ => ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
  | ⟨3, _⟩ => ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩
  | ⟨4, _⟩ => ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩
  | ⟨5, _⟩ => ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩

private def s3I (σ : Equiv.Perm (Fin 3)) : Fin 6 :=
  if σ 0 = 0 then (if σ 1 = 1 then 0 else 3)
  else if σ 0 = 1 then (if σ 1 = 2 then 1 else 5)
  else (if σ 1 = 0 then 2 else 4)

private lemma s3I_left : ∀ k : Fin 6, s3I (s3E k) = k := by decide
private lemma s3I_right : ∀ σ : Equiv.Perm (Fin 3), s3E (s3I σ) = σ := by decide

/-- Structure carrying an explicit conjugation witness to a canonical transitive subgroup. -/
private structure ConjCase where
  cls : Fin 16
  pi : Equiv.Perm (Fin 6)
  wmaps : List (List Bool)
  wa : List ℕ
  wb : List ℕ

private def checkConjCase (gs : List (Equiv.Perm (Fin 6))) (cc : ConjCase) : Bool :=
  (cc.wmaps.length == gs.length) &&
  ((gs.zip cc.wmaps).all fun (g, w) =>
    decide (cc.pi * g * cc.pi⁻¹ = evalWord (canonGenA cc.cls) (canonGenB cc.cls) w)) &&
  decide (evalIdx gs cc.wa = cc.pi⁻¹ * canonGenA cc.cls * cc.pi) &&
  decide (evalIdx gs cc.wb = cc.pi⁻¹ * canonGenB cc.cls * cc.pi)

/-! ### 1A. Computable Wreath Product `tcC53 = S_3 ≀ C_2` (Blocks `{0,2,3}, {1,4,5}`) -/

private def b0_53 : Fin 3 → Fin 6 := ![0, 2, 3]
private def b1_53 : Fin 3 → Fin 6 := ![1, 4, 5]
private def inB0_53 (x : Fin 6) : Bool := x == 0 || x == 2 || x == 3
private def pos53 (x : Fin 6) : Fin 3 :=
  match x.1 with | 0 | 1 => 0 | 2 | 4 => 1 | _ => 2

private def elem53Fun (a b : Fin 6) (sw : Bool) (x : Fin 6) : Fin 6 :=
  if inB0_53 x then
    if sw then b1_53 (s3E b (pos53 x)) else b0_53 (s3E a (pos53 x))
  else
    if sw then b0_53 (s3E a (pos53 x)) else b1_53 (s3E b (pos53 x))

private def elem53Inv (a b : Fin 6) (sw : Bool) (x : Fin 6) : Fin 6 :=
  if inB0_53 x then
    if sw then b1_53 ((s3E a)⁻¹ (pos53 x)) else b0_53 ((s3E a)⁻¹ (pos53 x))
  else
    if sw then b0_53 ((s3E b)⁻¹ (pos53 x)) else b1_53 ((s3E b)⁻¹ (pos53 x))

private lemma elem53_li : ∀ (a b : Fin 6) (sw : Bool) (x : Fin 6),
    elem53Inv a b sw (elem53Fun a b sw x) = x := by decide

private lemma elem53_ri : ∀ (a b : Fin 6) (sw : Bool) (x : Fin 6),
    elem53Fun a b sw (elem53Inv a b sw x) = x := by decide

private def elem53 (a b : Fin 6) (sw : Bool) : Equiv.Perm (Fin 6) :=
  ⟨elem53Fun a b sw, elem53Inv a b sw, elem53_li a b sw, elem53_ri a b sw⟩

private def elem53B (ab : Fin 36) : Equiv.Perm (Fin 6) :=
  elem53 ⟨ab.1 / 6, by omega⟩ ⟨ab.1 % 6, by omega⟩ false

private def elem53S (ab : Fin 36) : Equiv.Perm (Fin 6) :=
  elem53 ⟨ab.1 / 6, by omega⟩ ⟨ab.1 % 6, by omega⟩ true

private def pres53 (σ : Equiv.Perm (Fin 6)) : Bool :=
  (inB0_53 (σ 0) && inB0_53 (σ 2) && inB0_53 (σ 3)) ||
  (!inB0_53 (σ 0) && !inB0_53 (σ 2) && !inB0_53 (σ 3))

private def isB33 (σ : Equiv.Perm (Fin 6)) : Bool :=
  inB0_53 (σ 0) && inB0_53 (σ 2) && inB0_53 (σ 3)

private def k53Mem (kid : Fin 5) (ab : Fin 36) : Bool :=
  let a := ab.1 / 6
  let b := ab.1 % 6
  match kid.1 with
  | 0 => a < 3 && a == b
  | 1 => (a == 0 && b == 0) || (a == 1 && b == 2) || (a == 2 && b == 1)
  | 2 => a == b
  | 3 => a < 3 && b < 3
  | _ => (a < 3) == (b < 3)

private def k53Gens : Fin 5 → List (Equiv.Perm (Fin 6))
  | ⟨0, _⟩ => [elem53 1 1 false]
  | ⟨1, _⟩ => [elem53 1 2 false]
  | ⟨2, _⟩ => [elem53 1 1 false, elem53 3 3 false]
  | ⟨3, _⟩ => [elem53 1 0 false, elem53 0 1 false]
  | ⟨4, _⟩ => [elem53 1 0 false, elem53 0 1 false, elem53 3 3 false]

private def k53ValidS (kid : Fin 5) (sid : Fin 36) : Bool :=
  let s := elem53S sid
  ((List.finRange 36).any fun ab => k53Mem kid ab && decide (s * s = elem53B ab)) &&
  ((List.finRange 36).all fun ab => !k53Mem kid ab ||
    (List.finRange 36).any fun cd => k53Mem kid cd && decide (s * elem53B ab * s⁻¹ = elem53B cd))

private def c53Case (kid : Fin 5) (sid : Fin 36) : Option (Fin 36 × ConjCase) :=
  match kid.1 with
  | 0 => match sid.1 with
    | 0 | 7 | 14 => some (⟨0, by omega⟩, ⟨1, mkPerm6 ![0, 3, 5, 4, 1, 2] ![0, 4, 5, 1, 3, 2] (by decide) (by decide), [[false, false, false, false], [false, false, false]], [1, 0], [1, 0]⟩)
    | 1 | 8 | 12 => some (⟨1, by omega⟩, ⟨1, mkPerm6 ![0, 1, 5, 4, 2, 3] ![0, 1, 4, 5, 3, 2] (by decide) (by decide), [[false, false, false, false], [false, false, false, false, false]], [1, 0, 0], [1, 0, 0]⟩)
    | 2 | 6 | 13 => some (⟨2, by omega⟩, ⟨1, mkPerm6 ![0, 1, 4, 5, 3, 2] ![0, 1, 5, 4, 2, 3] (by decide) (by decide), [[false, false], [false, false, false, false, false]], [1, 0], [1, 0]⟩)
    | 21 | 28 | 35 => some (⟨21, by omega⟩, ⟨0, mkPerm6 ![0, 2, 1, 4, 3, 5] ![0, 2, 1, 4, 3, 5] (by decide) (by decide), [[false], [true]], [0], [1]⟩)
    | _ => none
  | 1 => match sid.1 with
    | 0 | 8 | 13 => some (⟨0, by omega⟩, ⟨0, mkPerm6 ![0, 2, 1, 4, 5, 3] ![0, 2, 1, 5, 3, 4] (by decide) (by decide), [[false], [true]], [0], [1]⟩)
    | 21 | 29 | 34 => some (⟨21, by omega⟩, ⟨1, mkPerm6 ![0, 3, 4, 5, 1, 2] ![0, 4, 5, 1, 2, 3] (by decide) (by decide), [[false, false], [false, false, false]], [1, 0, 0], [1, 0, 0]⟩)
    | 22 | 27 | 35 => some (⟨22, by omega⟩, ⟨1, mkPerm6 ![0, 1, 5, 4, 3, 2] ![0, 1, 5, 4, 3, 2] (by decide) (by decide), [[false, false, false, false], [false, false, false, false, false]], [1, 0, 0], [1, 0, 0]⟩)
    | 23 | 28 | 33 => some (⟨23, by omega⟩, ⟨1, mkPerm6 ![0, 1, 4, 5, 2, 3] ![0, 1, 4, 5, 2, 3] (by decide) (by decide), [[false, false], [false, false, false, false, false]], [1, 0], [1, 0]⟩)
    | _ => none
  | 2 => match sid.1 with
    | 0 | 7 | 14 | 21 | 28 | 35 => some (⟨0, by omega⟩, ⟨3, mkPerm6 ![0, 4, 2, 5, 1, 3] ![0, 4, 2, 5, 1, 3] (by decide) (by decide), [[false, true, false, true], [false], [true, false, true, false, true, false]], [1], [2, 0, 1]⟩)
    | _ => none
  | 3 => match sid.1 with
    | 0 | 1 | 2 | 6 | 7 | 8 | 12 | 13 | 14 => some (⟨0, by omega⟩, ⟨4, mkPerm6 ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), [[true, false, true], [false], [true]], [1], [2]⟩)
    | 21 | 22 | 23 | 27 | 28 | 29 | 33 | 34 | 35 => some (⟨21, by omega⟩, ⟨4, mkPerm6 ![0, 1, 2, 3, 5, 4] ![0, 1, 2, 3, 5, 4] (by decide) (by decide), [[true, false, true], [false, false], [true]], [1, 1], [2]⟩)
    | _ => none
  | 4 => match sid.1 with
    | 0 | 1 | 2 | 6 | 7 | 8 | 12 | 13 | 14 | 21 | 22 | 23 | 27 | 28 | 29 | 33 | 34 | 35 => some (⟨0, by omega⟩, ⟨9, mkPerm6 ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), [[false, true, true, true, false, true], [true, false, true, true, true, false], [false], [true, true, true, false, true, false, true]], [2], [3, 1]⟩)
    | 3 | 4 | 5 | 9 | 10 | 11 | 15 | 16 | 17 | 18 | 19 | 20 | 24 | 25 | 26 | 30 | 31 | 32 => some (⟨3, by omega⟩, ⟨8, mkPerm6 ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), [[false, true, false, true, true, true], [false, true, true, true, false, true], [false], [true, false, true, true, true, false, true, false]], [2], [3, 1, 2]⟩)
    | _ => none
  | _ => none

private def checkC53Case (kid : Fin 5) (sid : Fin 36) : Bool :=
  !k53ValidS kid sid ||
  match c53Case kid sid with
  | none => false
  | some (s0, cc) =>
    ((List.finRange 36).any fun ab => k53Mem kid ab && decide ((elem53S sid)⁻¹ * elem53S s0 = elem53B ab)) &&
    checkConjCase (k53Gens kid ++ [elem53S s0]) cc

private lemma c53_cases_ok : ∀ (kid : Fin 5) (sid : Fin 36), checkC53Case kid sid = true := by decide

-- Also verify every element of `k53Mem kid` is a word in `k53Gens kid` (via bounded word search in `decide`)
private def k53ElemWord (kid : Fin 5) (ab : Fin 36) : List ℕ :=
  let a := ab.1 / 6; let b := ab.1 % 6
  match kid.1 with
  | 0 => List.replicate a 0
  | 1 => List.replicate a 0
  | 2 => if a < 3 then List.replicate a 0 else 1 :: List.replicate (a - 3) 0
  | 3 => List.replicate a 0 ++ List.replicate b 1
  | _ =>
    if a < 3 then List.replicate a 0 ++ List.replicate b 1
    else [2] ++ List.replicate (a - 3) 0 ++ List.replicate (b - 3) 1

private lemma k53ElemWord_ok : ∀ (kid : Fin 5) (ab : Fin 36),
    k53Mem kid ab = true → evalIdx (k53Gens kid) (k53ElemWord kid ab) = elem53B ab := by decide

-- Generators of `tcC53` as words in `{g1, g160}`
private lemma c53_b_gens_words :
    elem53 1 0 false = evalWord g1 g160 [true, true, false, true, true, false, true, false, true, false] ∧
    elem53 3 0 false = evalWord g1 g160 [true, true, true, false, true] ∧
    elem53 0 1 false = evalWord g1 g160 [false, true, true, false, true, true] ∧
    elem53 0 3 false = evalWord g1 g160 [false] ∧
    elem53 0 0 true = evalWord g1 g160 [true, false, true, true, false, true, true, false] := by decide

private lemma c53_elem_word_ok : ∀ (a b : Fin 6) (sw : Bool),
    let aa := if sw then b else a
    let bb := if sw then a else b
    elem53 a b sw =
      (if sw then elem53 0 0 true else 1) *
      (if aa.1 < 3 then elem53 1 0 false ^ aa.1 else elem53 3 0 false * elem53 1 0 false ^ (aa.1 - 3)) *
      (if bb.1 < 3 then elem53 0 1 false ^ bb.1 else elem53 0 3 false * elem53 0 1 false ^ (bb.1 - 3)) := by decide


/-! ### 1B. Computable Wreath Product `tcC51 = C_2 ≀ S_3` (Blocks `{0,1}, {2,4}, {3,5}`) -/

private def blk51 : Fin 3 → Fin 2 → Fin 6
  | 0, 0 => 0 | 0, 1 => 1
  | 1, 0 => 2 | 1, 1 => 4
  | 2, 0 => 3 | 2, 1 => 5

private def blkId51 (x : Fin 6) : Fin 3 :=
  match x.1 with | 0 | 1 => 0 | 2 | 4 => 1 | _ => 2

private def blkPos51 (x : Fin 6) : Fin 2 :=
  match x.1 with | 0 | 2 | 3 => 0 | _ => 1

private def bitAt (v : Fin 8) (i : Fin 3) : Fin 2 :=
  if (v.1 / (2 ^ i.1)) % 2 = 1 then 1 else 0

private def elem51Fun (v : Fin 8) (s : Fin 6) (x : Fin 6) : Fin 6 :=
  let bj := s3E s (blkId51 x)
  let flip := bitAt v bj
  blk51 bj (blkPos51 x + flip)

private def elem51Inv (v : Fin 8) (s : Fin 6) (x : Fin 6) : Fin 6 :=
  let bi := (s3E s)⁻¹ (blkId51 x)
  let flip := bitAt v (blkId51 x)
  blk51 bi (blkPos51 x + flip)

private lemma elem51_li : ∀ (v : Fin 8) (s : Fin 6) (x : Fin 6),
    elem51Inv v s (elem51Fun v s x) = x := by decide

private lemma elem51_ri : ∀ (v : Fin 8) (s : Fin 6) (x : Fin 6),
    elem51Fun v s (elem51Inv v s x) = x := by decide

private def elem51 (v : Fin 8) (s : Fin 6) : Equiv.Perm (Fin 6) :=
  ⟨elem51Fun v s, elem51Inv v s, elem51_li v s, elem51_ri v s⟩

private def pres51 (σ : Equiv.Perm (Fin 6)) : Bool :=
  (blkId51 (σ 0) == blkId51 (σ 1)) &&
  (blkId51 (σ 2) == blkId51 (σ 4)) &&
  (blkId51 (σ 3) == blkId51 (σ 5))

private def k51Mem (kid : Fin 4) (v : Fin 8) : Bool :=
  match kid.1 with
  | 0 => v.1 == 0
  | 1 => v.1 == 0 || v.1 == 7
  | 2 => v.1 == 0 || v.1 == 3 || v.1 == 5 || v.1 == 6
  | _ => true

private def k51Gens : Fin 4 → List (Equiv.Perm (Fin 6))
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [elem51 7 0]
  | ⟨2, _⟩ => [elem51 3 0, elem51 5 0]
  | ⟨3, _⟩ => [elem51 1 0, elem51 2 0, elem51 4 0]

private def k51ElemWord (kid : Fin 4) (v : Fin 8) : List ℕ :=
  match kid.1, v.1 with
  | 1, 7 => [0]
  | 2, 3 => [0] | 2, 5 => [1] | 2, 6 => [0, 1]
  | 3, 1 => [0] | 3, 2 => [1] | 3, 3 => [0, 1] | 3, 4 => [2]
  | 3, 5 => [0, 2] | 3, 6 => [1, 2] | 3, 7 => [0, 1, 2]
  | _, _ => []

private lemma k51ElemWord_ok : ∀ (kid : Fin 4) (v : Fin 8),
    k51Mem kid v = true → evalIdx (k51Gens kid) (k51ElemWord kid v) = elem51 v 0 := by decide

private def k51ValidC3 (kid : Fin 4) (v3 : Fin 8) : Bool :=
  let g3 := elem51 v3 1
  (List.finRange 8).any fun v => k51Mem kid v && decide (g3 * g3 * g3 = elem51 v 0)

private def k51ValidS3Trans (kid : Fin 3) (v3 v2 : Fin 8) : Bool :=
  let g3 := elem51 v3 1
  let g2 := elem51 v2 3
  let kid4 : Fin 4 := ⟨kid.1, by omega⟩
  k51ValidC3 kid4 v3 &&
  ((List.finRange 8).any fun v => k51Mem kid4 v && decide (g2 * g2 = elem51 v 0)) &&
  ((List.finRange 8).any fun v => k51Mem kid4 v && decide (g2 * g3 * g2⁻¹ * g3 = elem51 v 0)) &&
  -- transitivity check (only kid=0 can fail: orbit of 0 must contain 1)
  (kid.1 != 0 || (g2 0 == 1) || ((g3 * g2) 0 == 1) || ((g3 * g3 * g2) 0 == 1))

private def c51C3Case (kid : Fin 4) (v3 : Fin 8) : Option (Fin 8 × ConjCase) :=
  match kid.1 with
  | 1 => match v3.1 with
    | 0 | 7 => some (⟨0, by omega⟩, ⟨1, mkPerm6 ![0, 3, 5, 4, 1, 2] ![0, 4, 5, 1, 3, 2] (by decide) (by decide), [[false, false, false], [false, false, false, false]], [1, 0], [1, 0]⟩)
    | 1 | 6 => some (⟨1, by omega⟩, ⟨1, mkPerm6 ![0, 3, 1, 4, 5, 2] ![0, 2, 5, 1, 3, 4] (by decide) (by decide), [[false, false, false], [false]], [1], [1]⟩)
    | 2 | 5 => some (⟨2, by omega⟩, ⟨1, mkPerm6 ![0, 3, 4, 1, 2, 5] ![0, 3, 4, 1, 2, 5] (by decide) (by decide), [[false, false, false], [false, false, false, false, false]], [1, 1, 0], [1, 1, 0]⟩)
    | 3 | 4 => some (⟨3, by omega⟩, ⟨1, mkPerm6 ![0, 3, 1, 2, 5, 4] ![0, 2, 3, 1, 5, 4] (by decide) (by decide), [[false, false, false], [false, false, false, false]], [1, 0], [1, 0]⟩)
    | _ => none
  | 2 => match v3.1 with
    | 0 | 3 | 5 | 6 => some (⟨0, by omega⟩, ⟨2, mkPerm6 ![0, 4, 1, 2, 3, 5] ![0, 2, 3, 4, 1, 5] (by decide) (by decide), [[true, true, false, true], [true, false, true, true], [true]], [1, 0], [2]⟩)
    | _ => none
  | 3 => match v3.1 with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => some (⟨0, by omega⟩, ⟨7, mkPerm6 ![0, 2, 1, 3, 5, 4] ![0, 2, 1, 3, 5, 4] (by decide) (by decide), [[true, false, true, true], [true, true, false, true], [false], [true]], [2], [3]⟩)
    | _ => none
  | _ => none
private def c51S3_c0 : Fin 8 × Fin 8 × ConjCase := (⟨0, by omega⟩, ⟨7, by omega⟩, ⟨0, mkPerm6 ![0, 2, 1, 4, 3, 5] ![0, 2, 1, 4, 3, 5] (by decide) (by decide), [[false], [true]], [0], [1]⟩)
private def c51S3_c1 : Fin 8 × Fin 8 × ConjCase := (⟨3, by omega⟩, ⟨7, by omega⟩, ⟨0, mkPerm6 ![0, 2, 3, 5, 1, 4] ![0, 4, 1, 2, 5, 3] (by decide) (by decide), [[false], [true]], [0], [1]⟩)
private def c51S3_c2 : Fin 8 × Fin 8 × ConjCase := (⟨5, by omega⟩, ⟨1, by omega⟩, ⟨0, mkPerm6 ![0, 2, 1, 5, 3, 4] ![0, 2, 1, 4, 5, 3] (by decide) (by decide), [[false], [true]], [0], [1]⟩)
private def c51S3_c3 : Fin 8 × Fin 8 × ConjCase := (⟨6, by omega⟩, ⟨1, by omega⟩, ⟨0, mkPerm6 ![0, 2, 5, 1, 4, 3] ![0, 3, 1, 5, 4, 2] (by decide) (by decide), [[false, false], [true]], [0, 0], [1]⟩)
private def c51S3_c4 : Fin 8 × Fin 8 × ConjCase := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨3, mkPerm6 ![0, 4, 2, 5, 1, 3] ![0, 4, 2, 5, 1, 3] (by decide) (by decide), [[true, false, true, false, true, false], [false, true, false, true], [false]], [2], [1, 2, 0]⟩)
private def c51S3_c5 : Fin 8 × Fin 8 × ConjCase := (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨3, mkPerm6 ![0, 4, 1, 5, 2, 3] ![0, 2, 4, 5, 1, 3] (by decide) (by decide), [[true, false, true, false, true, false], [true, false], [true, false, true, false, true]], [2, 0], [1, 2, 0]⟩)
private def c51S3_c6 : Fin 8 × Fin 8 × ConjCase := (⟨2, by omega⟩, ⟨1, by omega⟩, ⟨3, mkPerm6 ![0, 4, 5, 1, 3, 2] ![0, 3, 5, 4, 1, 2] (by decide) (by decide), [[true, false, true, false, true, false], [false, true], [true, false, true, false, true]], [2, 0], [2, 1, 0]⟩)
private def c51S3_c7 : Fin 8 × Fin 8 × ConjCase := (⟨3, by omega⟩, ⟨0, by omega⟩, ⟨3, mkPerm6 ![0, 4, 1, 3, 2, 5] ![0, 2, 4, 3, 1, 5] (by decide) (by decide), [[true, false, true, false, true, false], [false, true, false, true], [false]], [2], [1, 2, 0]⟩)
private def c51S3_c8 : Fin 8 × Fin 8 × ConjCase := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨5, mkPerm6 ![0, 1, 2, 3, 5, 4] ![0, 1, 2, 3, 5, 4] (by decide) (by decide), [[true, true], [false, true, true, false], [false, true, true, false, true, false], [false]], [3], [1, 2, 3]⟩)
private def c51S3_c9 : Fin 8 × Fin 8 × ConjCase := (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨6, mkPerm6 ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), [[true, false, false, true, false, false], [true, false, false, true], [true, false, false, false], [false, true, false, false, true]], [3, 1], [2, 3, 1]⟩)
private def c51S3Case (kid : Fin 3) (v3 v2 : Fin 8) : Option (Fin 8 × Fin 8 × ConjCase) :=
  match kid.1 with
  | 0 => match v3.1 with
    | 0 => match v2.1 with
      | 7 => some c51S3_c0
      | _ => none
    | 3 => match v2.1 with
      | 7 => some c51S3_c1
      | _ => none
    | 5 => match v2.1 with
      | 1 => some c51S3_c2
      | _ => none
    | 6 => match v2.1 with
      | 1 => some c51S3_c3
      | _ => none
    | _ => none
  | 1 => match v3.1 with
    | 0 => match v2.1 with
      | 0 | 7 => some c51S3_c4
      | _ => none
    | 1 => match v2.1 with
      | 1 | 6 => some c51S3_c5
      | _ => none
    | 2 => match v2.1 with
      | 1 | 6 => some c51S3_c6
      | _ => none
    | 3 => match v2.1 with
      | 0 | 7 => some c51S3_c7
      | _ => none
    | 4 => match v2.1 with
      | 0 | 7 => some c51S3_c7
      | _ => none
    | 5 => match v2.1 with
      | 1 | 6 => some c51S3_c6
      | _ => none
    | 6 => match v2.1 with
      | 1 | 6 => some c51S3_c5
      | _ => none
    | 7 => match v2.1 with
      | 0 | 7 => some c51S3_c4
      | _ => none
    | _ => none
  | 2 => match v3.1 with
    | 0 => match v2.1 with
      | 0 | 3 | 5 | 6 => some c51S3_c8
      | 1 | 2 | 4 | 7 => some c51S3_c9
      | _ => none
    | 3 => match v2.1 with
      | 0 | 3 | 5 | 6 => some c51S3_c8
      | 1 | 2 | 4 | 7 => some c51S3_c9
      | _ => none
    | 5 => match v2.1 with
      | 0 | 3 | 5 | 6 => some c51S3_c8
      | 1 | 2 | 4 | 7 => some c51S3_c9
      | _ => none
    | 6 => match v2.1 with
      | 0 | 3 | 5 | 6 => some c51S3_c8
      | 1 | 2 | 4 | 7 => some c51S3_c9
      | _ => none
    | _ => none
  | _ => none

private def checkC51C3Case (kid : Fin 4) (v3 : Fin 8) : Bool :=
  (kid.1 == 0) || !k51ValidC3 kid v3 ||
  match c51C3Case kid v3 with
  | none => false
  | some (v30, cc) =>
    ((List.finRange 8).any fun v => k51Mem kid v && decide ((elem51 v3 1)⁻¹ * elem51 v30 1 = elem51 v 0)) &&
    checkConjCase (k51Gens kid ++ [elem51 v30 1]) cc

private lemma c51C3_cases_ok : ∀ (kid : Fin 4) (v3 : Fin 8), checkC51C3Case kid v3 = true := by decide

private def checkC51S3Case (kid : Fin 3) (v3 v2 : Fin 8) : Bool :=
  !k51ValidS3Trans kid v3 v2 ||
  match c51S3Case kid v3 v2 with
  | none => false
  | some (v30, v20, cc) =>
    let kid4 : Fin 4 := ⟨kid.1, by omega⟩
    ((List.finRange 8).any fun v => k51Mem kid4 v && decide ((elem51 v3 1)⁻¹ * elem51 v30 1 = elem51 v 0)) &&
    ((List.finRange 8).any fun v => k51Mem kid4 v && decide ((elem51 v2 3)⁻¹ * elem51 v20 3 = elem51 v 0)) &&
    checkConjCase (k51Gens kid4 ++ [elem51 v30 1, elem51 v20 3]) cc

private lemma c51S3_cases_ok : ∀ (kid : Fin 3) (v3 v2 : Fin 8), checkC51S3Case kid v3 v2 = true := by decide

private lemma c51_b_gens_words :
    elem51 1 0 = evalWord g7 g320 [true, false, true, true, true, false, true, false] ∧
    elem51 2 0 = evalWord g7 g320 [true, false, true, false, true, true, true, false] ∧
    elem51 4 0 = evalWord g7 g320 [true, true, true, false, true, false, true, false] ∧
    elem51 0 1 = evalWord g7 g320 [false, true, true, true, false, true] ∧
    elem51 0 3 = evalWord g7 g320 [false] := by decide

private lemma c51_elem_word_ok : ∀ (v : Fin 8) (s : Fin 6),
    elem51 v s =
      (if v.1 % 2 = 1 then elem51 1 0 else 1) *
      (if (v.1 / 2) % 2 = 1 then elem51 2 0 else 1) *
      (if (v.1 / 4) % 2 = 1 then elem51 4 0 else 1) *
      (if s.1 < 3 then elem51 0 1 ^ s.1 else elem51 0 3 * elem51 0 1 ^ (s.1 - 3)) := by decide

/-! ### 1C. Computable `tcC54 = PGL(2, 5)` and `Fin 24` Double-Coset Witnesses -/

private def c5_54 : Equiv.Perm (Fin 6) := mkPerm6 ![4, 1, 3, 0, 5, 2] ![3, 1, 5, 2, 0, 4] (by decide) (by decide)
private def f4_54 : Equiv.Perm (Fin 6) := mkPerm6 ![3, 1, 0, 5, 4, 2] ![2, 1, 5, 0, 4, 3] (by decide) (by decide)

private def rep54 : Fin 6 → Equiv.Perm (Fin 6)
  | 0 => mkPerm6 ![1, 0, 2, 4, 3, 5] ![1, 0, 2, 4, 3, 5] (by decide) (by decide)
  | 1 => 1
  | 2 => mkPerm6 ![0, 2, 1, 5, 4, 3] ![0, 2, 1, 5, 4, 3] (by decide) (by decide)
  | 3 => mkPerm6 ![0, 3, 1, 4, 2, 5] ![0, 2, 4, 1, 3, 5] (by decide) (by decide)
  | 4 => mkPerm6 ![0, 4, 1, 3, 5, 2] ![0, 2, 5, 3, 1, 4] (by decide) (by decide)
  | 5 => mkPerm6 ![0, 5, 1, 2, 3, 4] ![0, 2, 3, 4, 5, 1] (by decide) (by decide)

private def elem54 (k : Fin 6) (a : Fin 5) (b : Fin 4) : Equiv.Perm (Fin 6) :=
  rep54 k * c5_54 ^ a.1 * f4_54 ^ b.1

private def inC5_54 (σ : Equiv.Perm (Fin 6)) : Bool :=
  (List.finRange 5).any fun a => decide (σ = c5_54 ^ a.1)

private def isInC54 (σ : Equiv.Perm (Fin 6)) : Bool :=
  let h := (rep54 (σ 1))⁻¹ * σ
  inC5_54 (h * c5_54 * h⁻¹)

private lemma c54_gen_words :
    c5_54 = evalWord g10 g148 [false, true, false, true, true] ∧
    f4_54 = evalWord g10 g148 [true, true, false, false, true, false, true] ∧
    rep54 0 = evalWord g10 g148 [true, false, true, true, false, true, false, false] ∧
    rep54 1 = evalWord g10 g148 [] ∧
    rep54 2 = evalWord g10 g148 [false, true, true, false, true, false, false] ∧
    rep54 3 = evalWord g10 g148 [true, true, false, false, true, false] ∧
    rep54 4 = evalWord g10 g148 [true, true, false, true, false, false] ∧
    rep54 5 = evalWord g10 g148 [false, true, true, false, false, true, false] := by decide

private lemma c54_closed_g10_g148 : ∀ (k : Fin 6) (a : Fin 5) (b : Fin 4),
    isInC54 (elem54 k a b) = true ∧
    isInC54 (g10 * elem54 k a b) = true ∧
    isInC54 (g148 * elem54 k a b) = true ∧
    isInC54 (g10⁻¹ * elem54 k a b) = true ∧
    isInC54 (g148⁻¹ * elem54 k a b) = true := by decide

private def f4PowFor : Fin 5 → Fin 4
  | 1 => 0 | 2 => 1 | 4 => 2 | 3 => 3 | _ => 0

private lemma c54_f4_conj : ∀ r : Fin 5, r ≠ 0 →
    f4_54 ^ (f4PowFor r).1 * c5_54 * (f4_54 ^ (f4PowFor r).1)⁻¹ = c5_54 ^ r.1 := by decide

private lemma c54_stab_inj : ∀ (a₁ a₂ : Fin 5) (b₁ b₂ : Fin 4),
    c5_54 ^ a₁.1 * f4_54 ^ b₁.1 = c5_54 ^ a₂.1 * f4_54 ^ b₂.1 → a₁ = a₂ ∧ b₁ = b₂ := by decide

private lemma c54_elem_one_apply : ∀ (k : Fin 6) (a : Fin 5) (b : Fin 4),
    elem54 k a b 1 = k := by decide

private lemma c54_elem_inj (p q : Fin 6 × Fin 5 × Fin 4)
    (h : elem54 p.1 p.2.1 p.2.2 = elem54 q.1 q.2.1 q.2.2) : p = q := by
  have hk : p.1 = q.1 := by
    have h1 := Equiv.congr_fun h 1
    rwa [c54_elem_one_apply, c54_elem_one_apply] at h1
  rcases p with ⟨k₁, a₁, b₁⟩; rcases q with ⟨k₂, a₂, b₂⟩; dsimp at hk h; subst hk
  have hst : c5_54 ^ a₁.1 * f4_54 ^ b₁.1 = c5_54 ^ a₂.1 * f4_54 ^ b₂.1 := by
    unfold elem54 at h
    rw [mul_assoc, mul_assoc] at h
    exact mul_left_cancel h
  rcases c54_stab_inj a₁ a₂ b₁ b₂ hst with ⟨rfl, rfl⟩
  rfl

private lemma c54_even_sum :
    ∑ k : Fin 6, ∑ a : Fin 5, ∑ b : Fin 4,
      (if Equiv.Perm.sign (elem54 k a b) = 1 then (1 : ℕ) else 0) = 60 := by decide

private def c54EvenOddCount (k : Fin 6) : ℕ :=
  ∑ a : Fin 5, ∑ b : Fin 4,
    (if Equiv.Perm.sign (elem54 k a b) = 1 ∧
        (elem54 k a b ^ 3 = 1 ∨ elem54 k a b ^ 5 = 1) then (1 : ℕ) else 0)

private lemma c54_even_odd_k0 : c54EvenOddCount 0 = 8 := by decide
private lemma c54_even_odd_k1 : c54EvenOddCount 1 = 5 := by decide
private lemma c54_even_odd_k2 : c54EvenOddCount 2 = 8 := by decide
private def c54EvenOddRow (k : Fin 6) (a : Fin 5) : ℕ :=
  ∑ b : Fin 4,
    (if Equiv.Perm.sign (elem54 k a b) = 1 ∧
        (elem54 k a b ^ 3 = 1 ∨ elem54 k a b ^ 5 = 1) then (1 : ℕ) else 0)

private lemma c54_eo_3_0 : c54EvenOddRow 3 0 = 2 := by decide
private lemma c54_eo_3_1 : c54EvenOddRow 3 1 = 1 := by decide
private lemma c54_eo_3_2 : c54EvenOddRow 3 2 = 2 := by decide
private lemma c54_eo_3_3 : c54EvenOddRow 3 3 = 1 := by decide
private def c54EvenOddCell (k : Fin 6) (a : Fin 5) (b : Fin 4) : ℕ :=
  if Equiv.Perm.sign (elem54 k a b) = 1 ∧
      (elem54 k a b ^ 3 = 1 ∨ elem54 k a b ^ 5 = 1) then (1 : ℕ) else 0

private lemma c54_eoc_3_4_0 : c54EvenOddCell 3 4 0 = 0 := by decide
private lemma c54_eoc_3_4_1 : c54EvenOddCell 3 4 1 = 1 := by decide
private lemma c54_eoc_3_4_2 : c54EvenOddCell 3 4 2 = 0 := by decide
private lemma c54_eoc_3_4_3 : c54EvenOddCell 3 4 3 = 1 := by
  have hp : elem54 3 4 3 = mkPerm6 ![5, 3, 2, 4, 0, 1] ![4, 5, 2, 1, 3, 0] (by decide) (by decide) := by decide
  dsimp [c54EvenOddCell]; rw [hp]; decide
private lemma c54_eo_3_4 : c54EvenOddRow 3 4 = 2 := by
  change ∑ b : Fin 4, c54EvenOddCell 3 4 b = 2
  rw [Fin.sum_univ_four, c54_eoc_3_4_0, c54_eoc_3_4_1, c54_eoc_3_4_2, c54_eoc_3_4_3]
private lemma c54_eo_4_0 : c54EvenOddRow 4 0 = 2 := by decide
private lemma c54_eo_4_1 : c54EvenOddRow 4 1 = 2 := by decide
private lemma c54_eo_4_2 : c54EvenOddRow 4 2 = 0 := by decide
private lemma c54_eo_4_3 : c54EvenOddRow 4 3 = 2 := by decide
private lemma c54_eoc_4_4_0 : c54EvenOddCell 4 4 0 = 0 := by decide
private lemma c54_eoc_4_4_1 : c54EvenOddCell 4 4 1 = 1 := by decide
private lemma c54_eoc_4_4_2 : c54EvenOddCell 4 4 2 = 0 := by decide
private lemma c54_eoc_4_4_3 : c54EvenOddCell 4 4 3 = 1 := by
  have hp : elem54 4 4 3 = mkPerm6 ![2, 4, 5, 3, 0, 1] ![4, 5, 0, 3, 1, 2] (by decide) (by decide) := by decide
  dsimp [c54EvenOddCell]; rw [hp]; decide
private lemma c54_eo_4_4 : c54EvenOddRow 4 4 = 2 := by
  change ∑ b : Fin 4, c54EvenOddCell 4 4 b = 2
  rw [Fin.sum_univ_four, c54_eoc_4_4_0, c54_eoc_4_4_1, c54_eoc_4_4_2, c54_eoc_4_4_3]

private lemma c54_even_odd_k3 : c54EvenOddCount 3 = 8 := by
  change ∑ a : Fin 5, c54EvenOddRow 3 a = 8
  rw [Fin.sum_univ_five, c54_eo_3_0, c54_eo_3_1, c54_eo_3_2, c54_eo_3_3, c54_eo_3_4]

private lemma c54_even_odd_k4 : c54EvenOddCount 4 = 8 := by
  change ∑ a : Fin 5, c54EvenOddRow 4 a = 8
  rw [Fin.sum_univ_five, c54_eo_4_0, c54_eo_4_1, c54_eo_4_2, c54_eo_4_3, c54_eo_4_4]
private lemma c54_even_odd_k5 : c54EvenOddCount 5 = 8 := by decide

private lemma c54_even_odd_order_sum :
    ∑ k : Fin 6, ∑ a : Fin 5, ∑ b : Fin 4,
      (if Equiv.Perm.sign (elem54 k a b) = 1 ∧
          (elem54 k a b ^ 3 = 1 ∨ elem54 k a b ^ 5 = 1) then (1 : ℕ) else 0) = 45 := by
  change ∑ k : Fin 6, c54EvenOddCount k = 45
  rw [Fin.sum_univ_six, c54_even_odd_k0, c54_even_odd_k1, c54_even_odd_k2,
      c54_even_odd_k3, c54_even_odd_k4, c54_even_odd_k5]

private lemma c54_max_two_fixed : ∀ (k : Fin 6) (a : Fin 5) (b : Fin 4),
    elem54 k a b ≠ 1 →
    (Finset.univ.filter fun x : Fin 6 => elem54 k a b x = x).card ≤ 2 := by decide

private def s4Elem (i : Fin 24) : Equiv.Perm (Fin 4) :=
  match i.1 with
  | 0 => ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩
  | 1 => ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩
  | 2 => ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
  | 3 => ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩
  | 4 => ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩
  | 5 => ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩
  | 6 => ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩
  | 7 => ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
  | 8 => ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩
  | 9 => ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩
  | 10 => ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
  | 11 => ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩
  | 12 => ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩
  | 13 => ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩
  | 14 => ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
  | 15 => ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩
  | 16 => ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
  | 17 => ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩
  | 18 => ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩
  | 19 => ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩
  | 20 => ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩
  | 21 => ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩
  | 22 => ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩
  | _ => ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩

private def lift24 (τ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) where
  toFun x := match x with
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨n + 2, h⟩ => ⟨(τ ⟨n, by omega⟩).1 + 2, by omega⟩
  invFun x := match x with
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨n + 2, h⟩ => ⟨(τ⁻¹ ⟨n, by omega⟩).1 + 2, by omega⟩
  left_inv x := by
    match x with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨n + 2, h⟩ =>
      apply Fin.ext; dsimp
      rw [Equiv.symm_apply_apply]
  right_inv x := by
    match x with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨n + 2, h⟩ =>
      apply Fin.ext; dsimp
      rw [Equiv.apply_symm_apply]

private def p24Wit (i : Fin 24) : Fin 4 × Fin 5 × Fin 5 :=
  match i.1 with
  | 0 => (3, 1, 4) | 1 => (3, 1, 4) | 5 => (3, 1, 2) | 6 => (3, 1, 3)
  | 10 => (3, 1, 3) | 13 => (3, 1, 2) | 14 => (3, 1, 4) | 23 => (3, 1, 1)
  | _ => (0, 0, 0)

private def evalP24Wit (g : Equiv.Perm (Fin 6)) (w : Fin 4 × Fin 5 × Fin 5) : Equiv.Perm (Fin 6) :=
  match w.1.1 with
  | 0 => g * c5_54 ^ w.2.1.1 * g
  | 1 => g * c5_54 ^ w.2.1.1 * g⁻¹
  | 2 => g⁻¹ * c5_54 ^ w.2.1.1 * g
  | _ => g * c5_54 ^ w.2.1.1 * g * c5_54 ^ w.2.2.1 * g

private lemma p24_out_c54_witness : ∀ i : Fin 24,
    isInC54 (lift24 (s4Elem i)) = false →
    let w := evalP24Wit (lift24 (s4Elem i)) (p24Wit i)
    w 1 = 1 ∧ inC5_54 (w * c5_54 * w⁻¹) = false := by decide

private def s4Idx (τ : Equiv.Perm (Fin 4)) : Fin 24 :=
  ((List.finRange 24).find? (fun i => decide (s4Elem i = τ))).getD 0

private lemma s4Elem_s4Idx : ∀ τ : Equiv.Perm (Fin 4), s4Elem (s4Idx τ) = τ := by decide

-- Computable helper lemmas for C53, C51, C54 proofs (zero `Classical.propDecidable`!)
private lemma elem53_mul_B : ∀ a₁ b₁ a₂ b₂ : Fin 6,
    elem53 a₁ b₁ false * elem53 a₂ b₂ false =
      elem53 (s3I (s3E a₁ * s3E a₂)) (s3I (s3E b₁ * s3E b₂)) false := by decide

private lemma elem53_inv_B : ∀ a b : Fin 6,
    (elem53 a b false)⁻¹ = elem53 (s3I (s3E a)⁻¹) (s3I (s3E b)⁻¹) false := by decide

private lemma elem53_conj_S : ∀ sa sb a b : Fin 6,
    elem53 sa sb true * elem53 a b false * (elem53 sa sb true)⁻¹ =
      elem53 (s3I (s3E sa * s3E b * (s3E sa)⁻¹)) (s3I (s3E sb * s3E a * (s3E sb)⁻¹)) false := by decide

private lemma elem53_mul_S_inv : ∀ sa sb ta tb : Fin 6,
    (elem53 sa sb true)⁻¹ * elem53 ta tb true =
      elem53 (s3I ((s3E sb)⁻¹ * s3E tb)) (s3I ((s3E sa)⁻¹ * s3E ta)) false := by decide

private lemma elem53_B_inj : ∀ a₁ b₁ a₂ b₂ : Fin 6,
    elem53 a₁ b₁ false = elem53 a₂ b₂ false → a₁ = a₂ ∧ b₁ = b₂ := by decide

private lemma elem53_S_inj : ∀ a₁ b₁ a₂ b₂ : Fin 6,
    elem53 a₁ b₁ true = elem53 a₂ b₂ true → a₁ = a₂ ∧ b₁ = b₂ := by decide

private lemma elem53_B_isB33 : ∀ a b : Fin 6, isB33 (elem53 a b false) = true := by decide
private lemma elem53_S_notB33 : ∀ a b : Fin 6, isB33 (elem53 a b true) = false := by decide

private lemma c53_ord3_B : ∀ a b : Fin 6,
    elem53 a b false ^ 3 = 1 → elem53 a b false ≠ 1 → a.1 < 3 ∧ b.1 < 3 ∧ (a ≠ 0 ∨ b ≠ 0) := by decide

private lemma c53_odd_even_conj : ∀ a b : Fin 6,
    ((a.1 < 3) ≠ (b.1 < 3)) →
    (elem53 a b false * elem53 1 1 false * (elem53 a b false)⁻¹ = elem53 1 2 false ∨
     elem53 a b false * elem53 1 1 false * (elem53 a b false)⁻¹ = elem53 2 1 false) ∧
    (elem53 a b false * elem53 1 2 false * (elem53 a b false)⁻¹ = elem53 1 1 false ∨
     elem53 a b false * elem53 1 2 false * (elem53 a b false)⁻¹ = elem53 2 2 false) := by decide

private def c53NormT (d : Fin 2) (a0 b0 : Fin 6) : Fin 6 :=
  let target : Fin 6 := if d.1 = 0 then 1 else 2
  ((List.finRange 6).find? fun t =>
    decide (elem53 0 t false * elem53 1 target false * (elem53 0 t false)⁻¹ = elem53 1 1 false) &&
    decide (elem53 0 t false * elem53 a0 b0 false * (elem53 0 t false)⁻¹ = elem53 3 3 false ∨
            elem53 0 t false * elem53 a0 b0 false * (elem53 0 t false)⁻¹ = elem53 4 4 false ∨
            elem53 0 t false * elem53 a0 b0 false * (elem53 0 t false)⁻¹ = elem53 5 5 false)).getD 0

private lemma c53NormT_ok : ∀ (d : Fin 2) (a0 b0 : Fin 6),
    3 ≤ a0.1 → 3 ≤ b0.1 →
    let t := c53NormT d a0 b0
    let target : Fin 6 := if d.1 = 0 then 1 else 2
    elem53 0 t false * elem53 1 target false * (elem53 0 t false)⁻¹ = elem53 1 1 false ∧
    (elem53 0 t false * elem53 a0 b0 false * (elem53 0 t false)⁻¹ = elem53 3 3 false ∨
     elem53 0 t false * elem53 a0 b0 false * (elem53 0 t false)⁻¹ = elem53 4 4 false ∨
     elem53 0 t false * elem53 a0 b0 false * (elem53 0 t false)⁻¹ = elem53 5 5 false) := by decide

private lemma c53_s3diag_gen : ∀ k : Fin 6, 3 ≤ k.1 →
    elem53 3 3 false = elem53 k k false * elem53 1 1 false ^ ((k.1 - 3) % 3) ∨
    elem53 3 3 false = elem53 k k false * elem53 1 1 false ^ ((6 - k.1) % 3) := by decide

private lemma c53_g1_g160_pres : pres53 g1 = true ∧ pres53 g160 = true := by decide
private lemma c51_g7_g320_pres : pres51 g7 = true ∧ pres51 g320 = true := by decide

private lemma elem51_mul : ∀ (v₁ v₂ : Fin 8) (s₁ s₂ : Fin 6),
    ∃ v₃ : Fin 8, elem51 v₁ s₁ * elem51 v₂ s₂ = elem51 v₃ (s3I (s3E s₁ * s3E s₂)) := by decide

private lemma elem51_inv : ∀ (v : Fin 8) (s : Fin 6),
    ∃ v' : Fin 8, (elem51 v s)⁻¹ = elem51 v' (s3I (s3E s)⁻¹) := by decide

private lemma elem51_conj_g3 : ∀ (v3 v : Fin 8),
    elem51 v3 1 * elem51 v 0 * (elem51 v3 1)⁻¹ =
      elem51 ⟨((v.1 % 2) * 2 + ((v.1 / 2) % 2) * 4 + (v.1 / 4)) % 8, by omega⟩ 0 := by decide

private lemma elem51_V_mul : ∀ (v₁ v₂ : Fin 8),
    elem51 v₁ 0 * elem51 v₂ 0 = elem51 ⟨(v₁.1 ^^^ v₂.1) % 8, by omega⟩ 0 := by decide

private lemma elem51_inj : ∀ (v₁ v₂ : Fin 8) (s₁ s₂ : Fin 6),
    elem51 v₁ s₁ = elem51 v₂ s₂ → v₁ = v₂ ∧ s₁ = s₂ := by decide

private lemma c54_c5_orbit : ∀ x : Fin 6, x ≠ 1 →
    ∃ a : Fin 5, (c5_54 ^ a.1) 0 = x := by decide

private lemma c54_rep54_one : ∀ k : Fin 6, rep54 k 1 = k := by decide

private lemma c54_c5_fix_one : c5_54 1 = 1 ∧ f4_54 1 = 1 := by decide

private lemma c54_c5_pow_eq : ∀ a : Fin 5, (c5_54 ^ a.1) 1 = 1 := by decide

private def rep54Even (k : Fin 6) : Equiv.Perm (Fin 6) :=
  if Equiv.Perm.sign (rep54 k) = 1 then rep54 k else rep54 k * f4_54

private lemma c54_f4_c5_comm : ∀ (a' : Fin 5) (b : Fin 4),
    ∃ a : Fin 5, f4_54 ^ b.1 * c5_54 ^ a'.1 = c5_54 ^ a.1 * f4_54 ^ b.1 := by decide

private lemma c52p_gens_in_c54 :
    isInC54 (g3⁻¹ * g7 * g3) = true ∧ Equiv.Perm.sign (g3⁻¹ * g7 * g3) = 1 ∧
    isInC54 (g3⁻¹ * g148 * g3) = true ∧ Equiv.Perm.sign (g3⁻¹ * g148 * g3) = 1 := by decide

private lemma c52p_conj_words :
    g3 * c5_54 * g3⁻¹ = evalWord g7 g148 [true, false, true, true, false] ∧
    g3 * (f4_54 ^ 2) * g3⁻¹ = evalWord g7 g148 [true, false, true, true, false, true, false, true, true] ∧
    g3 * rep54Even 0 * g3⁻¹ = evalWord g7 g148 [true, false, true, true, false, true, false, true, true, false, true, false] ∧
    g3 * rep54Even 1 * g3⁻¹ = evalWord g7 g148 [] ∧
    g3 * rep54Even 2 * g3⁻¹ = evalWord g7 g148 [false, true, true, false, true, false, true, true, false, true, false] ∧
    g3 * rep54Even 3 * g3⁻¹ = evalWord g7 g148 [false, true, true, false, true, false, true] ∧
    g3 * rep54Even 4 * g3⁻¹ = evalWord g7 g148 [true, true, false, true, false, true] ∧
    g3 * rep54Even 5 * g3⁻¹ = evalWord g7 g148 [true, true, false, true, false, true, true, false, true, false] := by decide

private lemma c52p_even_decomp : ∀ (k : Fin 6) (a : Fin 5) (b : Fin 4),
    Equiv.Perm.sign (elem54 k a b) = 1 →
    elem54 k a b = rep54Even k *
      c5_54 ^ (if Equiv.Perm.sign (rep54 k) = 1 then a.1 else (3 * a.1) % 5) *
      (f4_54 ^ 2) ^ (b.1 / 2) := by decide

private lemma c54_c5_unique_fix : ∀ r : Fin 5, r ≠ 0 → ∀ x : Fin 6,
    (c5_54 ^ r.1) x = x ↔ x = 1 := by decide

private lemma c54_c5_pow5 : c5_54 ^ 5 = 1 ∧ c5_54 ≠ 1 := by decide

private lemma c51_c3_not_zero_to_one : ∀ v3 : Fin 8,
    (elem51 v3 1) 0 ≠ 1 ∧ (elem51 v3 1 * elem51 v3 1) 0 ≠ 1 := by decide

private lemma c55_c56_facts :
    Equiv.Perm.sign g3 = 1 ∧ Equiv.Perm.sign g151 = 1 ∧
    Equiv.Perm.sign g1 = -1 ∧
    (g151 * g3) ^ 5 = 1 ∧ g151 * g3 ≠ 1 ∧
    g152 ^ 5 = 1 ∧ g152 ≠ 1 ∧
    g3 ≠ 1 ∧ (Finset.univ.filter fun x : Fin 6 => g3 x = x).card = 3 ∧
    g1 ≠ 1 ∧ (Finset.univ.filter fun x : Fin 6 => g1 x = x).card = 4 := by decide

private lemma c55_orbit_words :
    evalWord g3 g151 [] 0 = 0 ∧
    evalWord g3 g151 [true] 0 = 1 ∧
    evalWord g3 g151 [true, true] 0 = 2 ∧
    evalWord g3 g151 [true, true, true] 0 = 3 ∧
    evalWord g3 g151 [false, true, true, true] 0 = 4 ∧
    evalWord g3 g151 [false, false, true, true, true] 0 = 5 := by decide

private lemma c56_orbit_words :
    evalWord g1 g152 [] 0 = 0 ∧
    evalWord g1 g152 [true] 0 = 1 ∧
    evalWord g1 g152 [true, true] 0 = 2 ∧
    evalWord g1 g152 [true, true, true] 0 = 3 ∧
    evalWord g1 g152 [true, true, true, true] 0 = 4 ∧
    evalWord g1 g152 [false, true, true, true, true] 0 = 5 := by decide



-- Extra computable helpers for Sections 3–5 (kept outside `open scoped Classical`!)
private lemma c53_pos_b0 : ∀ i : Fin 3, pos53 (b0_53 i) = i ∧ inB0_53 (b0_53 i) = true := by decide
private lemma c53_pos_b1 : ∀ i : Fin 3, pos53 (b1_53 i) = i ∧ inB0_53 (b1_53 i) = false := by decide
private lemma c53_b_pos : ∀ x : Fin 6, (if inB0_53 x then b0_53 (pos53 x) else b1_53 (pos53 x)) = x := by decide

private lemma c53_c3x3_mul : ∀ a b : Fin 6, a.1 < 3 → b.1 < 3 →
    elem53 a b false = elem53 1 0 false ^ a.1 * elem53 0 1 false ^ b.1 := by decide

private lemma c53_odd_even_30 : ∀ a b : Fin 6, 3 ≤ a.1 → b.1 < 3 →
    elem53 3 0 false = elem53 a b false * elem53 1 0 false ^ ((6 - a.1) % 3) * elem53 0 1 false ^ ((3 - b.1) % 3) := by decide

private lemma c53_even_odd_03 : ∀ a b : Fin 6, a.1 < 3 → 3 ≤ b.1 →
    elem53 0 3 false = elem53 a b false * elem53 1 0 false ^ ((3 - a.1) % 3) * elem53 0 1 false ^ ((6 - b.1) % 3) := by decide

private lemma c53_odd_odd_33 : ∀ a b : Fin 6, 3 ≤ a.1 → 3 ≤ b.1 →
    elem53 3 3 false = elem53 a b false * elem53 1 0 false ^ ((6 - a.1) % 3) * elem53 0 1 false ^ ((6 - b.1) % 3) := by decide

private lemma c53_conj_10_S : ∀ sa sb : Fin 6,
    elem53 sa sb true * elem53 1 0 false * (elem53 sa sb true)⁻¹ = elem53 0 1 false ∨
    elem53 sa sb true * elem53 1 0 false * (elem53 sa sb true)⁻¹ = elem53 0 2 false := by decide

private lemma c53_conj_01_S : ∀ sa sb : Fin 6,
    elem53 sa sb true * elem53 0 1 false * (elem53 sa sb true)⁻¹ = elem53 1 0 false ∨
    elem53 sa sb true * elem53 0 1 false * (elem53 sa sb true)⁻¹ = elem53 2 0 false := by decide

private lemma c53_conj_30_S : ∀ sa sb : Fin 6,
    elem53 sa sb true * elem53 3 0 false * (elem53 sa sb true)⁻¹ = elem53 0 3 false ∨
    elem53 sa sb true * elem53 3 0 false * (elem53 sa sb true)⁻¹ = elem53 0 4 false ∨
    elem53 sa sb true * elem53 3 0 false * (elem53 sa sb true)⁻¹ = elem53 0 5 false := by decide

private lemma c53_conj_03_S : ∀ sa sb : Fin 6,
    elem53 sa sb true * elem53 0 3 false * (elem53 sa sb true)⁻¹ = elem53 3 0 false ∨
    elem53 sa sb true * elem53 0 3 false * (elem53 sa sb true)⁻¹ = elem53 4 0 false ∨
    elem53 sa sb true * elem53 0 3 false * (elem53 sa sb true)⁻¹ = elem53 5 0 false := by decide

private lemma c53_pows_basic :
    elem53 1 0 false ^ 2 = elem53 2 0 false ∧
    elem53 2 0 false ^ 2 = elem53 1 0 false ∧
    elem53 0 1 false ^ 2 = elem53 0 2 false ∧
    elem53 0 2 false ^ 2 = elem53 0 1 false ∧
    elem53 1 1 false ^ 2 = elem53 2 2 false ∧
    elem53 2 2 false ^ 2 = elem53 1 1 false ∧
    elem53 1 2 false ^ 2 = elem53 2 1 false ∧
    elem53 2 1 false ^ 2 = elem53 1 2 false ∧
    elem53 1 1 false * elem53 1 2 false = elem53 2 0 false ∧
    elem53 0 0 false = 1 := by decide

private lemma c53_k0_to_30 : ∀ k : Fin 6, 3 ≤ k.1 →
    elem53 k 0 false * elem53 1 0 false ^ ((6 - k.1) % 3) = elem53 3 0 false ∧
    elem53 0 k false * elem53 0 1 false ^ ((6 - k.1) % 3) = elem53 0 3 false := by decide

private lemma c53_norm_conj_c3 : ∀ t : Fin 6,
    (elem53 0 t false)⁻¹ * elem53 1 0 false * elem53 0 t false = elem53 1 0 false ∧
    ((elem53 0 t false)⁻¹ * elem53 0 1 false * elem53 0 t false = elem53 0 1 false ∨
     (elem53 0 t false)⁻¹ * elem53 0 1 false * elem53 0 t false = elem53 0 2 false) := by decide

private lemma c53_s3diag_mem_eq : ∀ a b : Fin 6, a ≠ b →
    (a.1 < 3 ∧ b.1 < 3 → elem53 a b false * elem53 1 1 false ^ ((3 - a.1) % 3) = elem53 0 ⟨(b.1 + 3 - a.1) % 3, by omega⟩ false) ∧
    (3 ≤ a.1 ∧ 3 ≤ b.1 →
      elem53 a b false * elem53 3 3 false = elem53 ⟨(a.1 - 3) % 3, by omega⟩ ⟨(b.1 - 3) % 3, by omega⟩ false ∨
      elem53 a b false * elem53 3 3 false = elem53 ⟨(6 - a.1) % 3, by omega⟩ ⟨(6 - b.1) % 3, by omega⟩ false) := by decide

private lemma c51_blk_id : ∀ (i : Fin 3) (p : Fin 2), blkId51 (blk51 i p) = i ∧ blkPos51 (blk51 i p) = p := by decide
private lemma c51_blk_recon : ∀ x : Fin 6, blk51 (blkId51 x) (blkPos51 x) = x := by decide
private lemma c51_elem_blkId : ∀ (v : Fin 8) (s : Fin 6) (x : Fin 6),
    blkId51 (elem51 v s x) = s3E s (blkId51 x) := by decide

private lemma c51_s3_ge3_to_3 : ∀ s : Fin 6, 3 ≤ s.1 →
    ∃ k : Fin 3, s3I (s3E s * s3E 1 ^ k.1) = 3 := by decide

private lemma c51_s3_lt3_pow : ∀ s : Fin 6, s.1 < 3 → s3E s = s3E 1 ^ s.1 := by decide
private lemma c51_V_sq : ∀ v : Fin 8, elem51 v 0 * elem51 v 0 = 1 := by decide
private lemma c51_V_mul_s : ∀ (v₁ v₂ : Fin 8) (s : Fin 6),
    elem51 v₁ 0 * elem51 v₂ s = elem51 ⟨(v₁.1 ^^^ v₂.1) % 8, by omega⟩ s := by decide

private lemma c51_s3_zero_eq :
    (∀ s : Fin 6, s3E s 0 = 1 → s = 1 ∨ s = 5) ∧
    (∀ s : Fin 6, s3E s 0 = 2 → s = 2 ∨ s = 4) ∧
    s3I (s3E 4 * s3E 5) = 1 ∧
    s3I (s3E 2)⁻¹ = 1 := by decide

private lemma c51_lt3_zero_to_one : ∀ (v : Fin 8) (s : Fin 6),
    s.1 < 3 → elem51 v s 0 = 1 → s = 0 ∧ v ≠ 0 := by decide

private lemma c51_rel_V :
    (∀ v3 : Fin 8, ∃ v : Fin 8, elem51 v3 1 * elem51 v3 1 * elem51 v3 1 = elem51 v 0) ∧
    (∀ v2 : Fin 8, ∃ v : Fin 8, elem51 v2 3 * elem51 v2 3 = elem51 v 0) ∧
    (∀ v3 v2 : Fin 8, ∃ v : Fin 8, elem51 v2 3 * elem51 v3 1 * (elem51 v2 3)⁻¹ * elem51 v3 1 = elem51 v 0) := by decide

private lemma c51_gen_cover_c3 : ∀ (v3 : Fin 8) (s : Fin 6), s.1 < 3 →
    ∃ v : Fin 8, elem51 v3 1 ^ s.1 = elem51 v s := by decide

private lemma c51_gen_cover_s3 : ∀ (v3 v2 : Fin 8) (s : Fin 6),
    ∃ v : Fin 8,
      (if s.1 < 3 then elem51 v3 1 ^ s.1 else elem51 v2 3 * elem51 v3 1 ^ (s.1 - 3)) = elem51 v s := by decide

private lemma c51_elem00 : elem51 0 0 = 1 := by decide

private lemma c54_inv_c5_orbit : ∀ x : Fin 6, x ≠ 1 →
    ∃ u : Fin 5, (c5_54 ^ u.1) x = 0 := by decide

private lemma c54_isInC54_one : isInC54 1 = true := by decide

private lemma c54_c5_pow_0_inj : ∀ a b : Fin 5,
    (c5_54 ^ a.1) 0 = (c5_54 ^ b.1) 0 → a = b := by decide

private lemma c54_elem54_one : elem54 1 0 0 = 1 := by decide

private lemma c51_k51Mem_gens_b : ∀ kid : Fin 4,
    (k51Gens kid).all (fun g => (List.finRange 8).any (fun v => k51Mem kid v && decide (g = elem51 v 0))) = true := by decide

private lemma c53_k53Mem_gens_b : ∀ kid : Fin 5,
    (k53Gens kid).all (fun g => (List.finRange 36).any (fun ab => k53Mem kid ab && decide (g = elem53B ab))) = true := by decide

private lemma k53Mem_0 : ∀ ab : Fin 36, k53Mem 0 ab = true ↔ ab.1 / 6 < 3 ∧ ab.1 / 6 = ab.1 % 6 := by decide
private lemma k53Mem_1 : ∀ ab : Fin 36, k53Mem 1 ab = true ↔
    (ab.1 / 6 = 0 ∧ ab.1 % 6 = 0) ∨ (ab.1 / 6 = 1 ∧ ab.1 % 6 = 2) ∨ (ab.1 / 6 = 2 ∧ ab.1 % 6 = 1) := by decide
private lemma k53Mem_2 : ∀ ab : Fin 36, k53Mem 2 ab = true ↔ ab.1 / 6 = ab.1 % 6 := by decide
private lemma k53Mem_3 : ∀ ab : Fin 36, k53Mem 3 ab = true ↔ ab.1 / 6 < 3 ∧ ab.1 % 6 < 3 := by decide
private lemma k53Mem_4 : ∀ ab : Fin 36, k53Mem 4 ab = true ↔ (ab.1 / 6 < 3 ↔ ab.1 % 6 < 3) := by decide

private lemma k51Mem_0 : ∀ v : Fin 8, k51Mem 0 v = true ↔ v = 0 := by decide
private lemma k51Mem_1 : ∀ v : Fin 8, k51Mem 1 v = true ↔ v = 0 ∨ v = 7 := by decide
private lemma k51Mem_2 : ∀ v : Fin 8, k51Mem 2 v = true ↔ v = 0 ∨ v = 3 ∨ v = 5 ∨ v = 6 := by decide
private lemma k51Mem_3 : ∀ v : Fin 8, k51Mem 3 v = true := by decide

private lemma bitAt_mk : ∀ (b0 b1 b2 : Fin 2) (bj : Fin 3),
    bitAt ⟨b0.1 + 2 * b1.1 + 4 * b2.1, by omega⟩ bj =
      match bj with | 0 => b0 | 1 => b1 | 2 => b2 := by decide

/-! ## 2. General Helpers and Imprimitivity When `5 ∤ |H|` -/


private lemma c53_S0_card : (Finset.univ.filter fun x : Fin 6 => inB0_53 x = true).card = 3 := by decide
private lemma c53_S1_card : (Finset.univ.filter fun x : Fin 6 => inB0_53 x = false).card = 3 := by decide
private lemma c53_pres_one : pres53 1 = true := by decide
private lemma c53_isB33_one : isB33 1 = true := by decide
private lemma c53_sq_S : ∀ sa sb : Fin 6, elem53 sa sb true * elem53 sa sb true =
    elem53 (s3I (s3E sa * s3E sb)) (s3I (s3E sb * s3E sa)) false := by decide
private lemma c53_invB_mul_S : ∀ a1 b1 a2 b2 : Fin 6, (elem53 a1 b1 false)⁻¹ * elem53 a2 b2 true =
    elem53 (s3I ((s3E a1)⁻¹ * s3E a2)) (s3I ((s3E b1)⁻¹ * s3E b2)) true := by decide
private lemma c53_invS_mul_B : ∀ a1 b1 a2 b2 : Fin 6, (elem53 a1 b1 true)⁻¹ * elem53 a2 b2 false =
    elem53 (s3I ((s3E b1)⁻¹ * s3E b2)) (s3I ((s3E a1)⁻¹ * s3E a2)) true := by decide
private lemma c53_odd_odd_decomp : ∀ a b : Fin 6, 3 ≤ a.1 → 3 ≤ b.1 →
    elem53 a b false = elem53 3 3 false * elem53 1 0 false ^ (a.1 - 3) * elem53 0 1 false ^ (b.1 - 3) := by decide
private lemma c53_pres_0t : ∀ t : Fin 6, pres53 (elem53 0 t false) = true := by decide
private lemma c53_conj_0t_S_notB33 : ∀ t sa sb : Fin 6,
    isB33 (elem53 0 t false * elem53 sa sb true * (elem53 0 t false)⁻¹) = false := by decide
private lemma c53_conj_0t_pres_parity : ∀ t a' b' a b : Fin 6,
    elem53 0 t false * elem53 a' b' false * (elem53 0 t false)⁻¹ = elem53 a b false →
    ((a'.1 < 3 ↔ b'.1 < 3) ↔ (a.1 < 3 ↔ b.1 < 3)) := by decide
private lemma c53_diag_decomp : ∀ k : Fin 6,
    elem53 k k false = if k.1 < 3 then elem53 1 1 false ^ k.1
      else elem53 3 3 false * elem53 1 1 false ^ (k.1 - 3) := by decide
private lemma c53_diag_lt3 : ∀ k : Fin 6, k.1 < 3 → elem53 k k false = elem53 1 1 false ^ k.1 := by decide
private lemma c51_blk_card : ∀ k : Fin 3, (Finset.univ.filter fun x : Fin 6 => blkId51 x = k).card = 2 := by decide
private lemma c51_fin2_ne : ∀ a b : Fin 2, a ≠ b → b = 1 + a := by decide
private lemma c51_pres_one : pres51 1 = true := by decide
private lemma c51_gen_cover_s3_left : ∀ v3 v2 : Fin 8, ∀ s : Fin 6, ∃ u : Fin 8,
    (if s.1 < 3 then elem51 v3 1 ^ s.1 else elem51 v3 1 ^ ((6 - s.1) % 3) * elem51 v2 3) = elem51 u s := by decide
private lemma c51_same_s_diff : ∀ a b : Fin 8, ∀ s : Fin 6, ∃ w : Fin 8,
    elem51 a s * (elem51 b s)⁻¹ = elem51 w 0 := by decide
private lemma c54_f4_pow_fix_one : ∀ b : Fin 4, (f4_54 ^ b.1) 1 = 1 := by decide
private lemma c54_mod5_inv : ∀ d : Fin 5, d.1 ≠ 0 → ∃ m : Fin 5, (d.1 * m.1) % 5 = 1 := by decide
private lemma c54_c5_sign : Equiv.Perm.sign c5_54 = 1 := by decide
private lemma c54_c5_isInC54 : isInC54 c5_54 = true := by decide
private lemma c53_inB0_023 : inB0_53 0 = true ∧ inB0_53 2 = true ∧ inB0_53 3 = true := by decide
private lemma c51_blkId_pairs : blkId51 0 = blkId51 1 ∧ blkId51 2 = blkId51 4 ∧ blkId51 3 = blkId51 5 := by decide

private lemma factorization_eq_of_dvd_not_dvd {n p k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hd : p ^ k ∣ n) (hnd : ¬ p ^ (k + 1) ∣ n) : n.factorization p = k := by
  have hge : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hd
  have hlt : n.factorization p < k + 1 := by
    by_contra h; push Not at h
    exact hnd ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

section Classification

open scoped Classical

private lemma mem_conjSubgroup_iff' {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (H : Subgroup (Equiv.Perm α)) (τ : Equiv.Perm α) :
    τ ∈ conjSubgroup π H ↔ ∃ σ ∈ H, π * σ * π⁻¹ = τ := by
  simp [conjSubgroup, MulAut.conj_apply]

private lemma conjSubgroup_conjSubgroup {α : Type*} [Fintype α] [DecidableEq α]
    (π₂ π₁ : Equiv.Perm α) (H : Subgroup (Equiv.Perm α)) :
    conjSubgroup π₂ (conjSubgroup π₁ H) = conjSubgroup (π₂ * π₁) H := by
  ext τ
  simp only [mem_conjSubgroup_iff']
  constructor
  · rintro ⟨σ, ⟨ρ, hρ, rfl⟩, rfl⟩
    exact ⟨ρ, hρ, by group⟩
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨π₁ * ρ * π₁⁻¹, ⟨ρ, hρ, rfl⟩, by group⟩

private lemma conjSubgroup_one {α : Type*} [Fintype α] [DecidableEq α]
    (H : Subgroup (Equiv.Perm α)) : conjSubgroup (1 : Equiv.Perm α) H = H := by
  ext τ
  simp only [mem_conjSubgroup_iff']
  constructor
  · rintro ⟨σ, hσ, rfl⟩; simpa using hσ
  · intro hτ; exact ⟨τ, hτ, by simp⟩

private lemma evalWord_mem {G : Type*} [Group G] (H : Subgroup G) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : ∀ w : List Bool, evalWord a b w ∈ H
  | [] => H.one_mem
  | false :: ws => H.mul_mem ha (evalWord_mem H ha hb ws)
  | true :: ws => H.mul_mem hb (evalWord_mem H ha hb ws)

private lemma getD_mem {G : Type*} [Group G] (H : Subgroup G) :
    ∀ (gs : List G), (∀ g ∈ gs, g ∈ H) → ∀ i : ℕ, gs.getD i 1 ∈ H
  | [], _, _ => H.one_mem
  | x :: _xs, hgs, 0 => hgs x (List.mem_cons_self ..)
  | _ :: xs, hgs, n + 1 => getD_mem H xs (fun g hg => hgs g (List.mem_cons_of_mem _ hg)) n

private lemma evalIdx_mem {G : Type*} [Group G] (H : Subgroup G) (gs : List G)
    (hgs : ∀ g ∈ gs, g ∈ H) : ∀ w : List ℕ, evalIdx gs w ∈ H
  | [] => H.one_mem
  | i :: is => H.mul_mem (getD_mem H gs hgs i) (evalIdx_mem H gs hgs is)

private lemma zip_all_mem {α β : Type*} {P : α × β → Bool} :
    ∀ (l1 : List α) (l2 : List β), l2.length = l1.length →
      (l1.zip l2).all P = true → ∀ a ∈ l1, ∃ b, P (a, b) = true
  | [], [], _, _, _, ha => (List.not_mem_nil ha).elim
  | a :: as, b :: bs, hlen, hall, x, hx => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨b, hall.1⟩
    · exact zip_all_mem as bs (by simpa using hlen) hall.2 x hmem
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen

private lemma conjSubgroup_eq_of_checkConjCase (H : Subgroup (Equiv.Perm (Fin 6)))
    (gs : List (Equiv.Perm (Fin 6))) (cc : ConjCase)
    (hok : checkConjCase gs cc = true)
    (hsub : ∀ g ∈ gs, g ∈ H)
    (hgen : ∀ x ∈ H, x ∈ Subgroup.closure (gs.toFinset : Set (Equiv.Perm (Fin 6)))) :
    conjSubgroup cc.pi H = canonTransGroup cc.cls := by
  simp only [checkConjCase, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hlen, hall⟩, hwa⟩, hwb⟩
  have hmemA : canonGenA cc.cls ∈ canonTransGroup cc.cls :=
    Subgroup.subset_closure (by simp)
  have hmemB : canonGenB cc.cls ∈ canonTransGroup cc.cls :=
    Subgroup.subset_closure (by simp)
  apply le_antisymm
  · intro τ hτ
    rcases (mem_conjSubgroup_iff' cc.pi H τ).mp hτ with ⟨σ, hσ, rfl⟩
    refine Subgroup.closure_induction
      (p := fun x _ => cc.pi * x * cc.pi⁻¹ ∈ canonTransGroup cc.cls)
      (mem := fun g hg => by
        have hgl : g ∈ gs := List.mem_toFinset.mp hg
        obtain ⟨w, hw⟩ := zip_all_mem gs cc.wmaps hlen hall g hgl
        rw [decide_eq_true_eq] at hw
        rw [hw]
        exact evalWord_mem _ hmemA hmemB w)
      (one := by simp [(canonTransGroup cc.cls).one_mem])
      (mul := fun x y _ _ hx hy => by
        have hm : cc.pi * (x * y) * cc.pi⁻¹ = (cc.pi * x * cc.pi⁻¹) * (cc.pi * y * cc.pi⁻¹) := by group
        rw [hm]; exact (canonTransGroup cc.cls).mul_mem hx hy)
      (inv := fun x _ hx => by
        have hi : cc.pi * x⁻¹ * cc.pi⁻¹ = (cc.pi * x * cc.pi⁻¹)⁻¹ := by group
        rw [hi]; exact (canonTransGroup cc.cls).inv_mem hx)
      (hgen σ hσ)
  · rw [canonTransGroup, Subgroup.closure_le]
    intro x hx
    rw [SetLike.mem_coe, mem_conjSubgroup_iff']
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine ⟨evalIdx gs cc.wa, evalIdx_mem H gs hsub cc.wa, ?_⟩
      rw [hwa]; group
    · refine ⟨evalIdx gs cc.wb, evalIdx_mem H gs hsub cc.wb, ?_⟩
      rw [hwb]; group

/-- Transitivity of a subgroup of `S_6` on `Fin 6`. -/
def IsTransitive6 (H : Subgroup (Equiv.Perm (Fin 6))) : Prop :=
  ∀ x y : Fin 6, ∃ σ ∈ H, σ x = y

private lemma IsTransitive6.conjSubgroup {H : Subgroup (Equiv.Perm (Fin 6))}
    (htrans : IsTransitive6 H) (π : Equiv.Perm (Fin 6)) :
    IsTransitive6 (conjSubgroup π H) := by
  intro x y
  obtain ⟨σ, hσ, hxy⟩ := htrans (π⁻¹ x) (π⁻¹ y)
  refine ⟨π * σ * π⁻¹, (mem_conjSubgroup_iff' π H _).mpr ⟨σ, hσ, rfl⟩, ?_⟩
  change π (σ (π⁻¹ x)) = y
  rw [hxy]; simp

/-- A block of imprimitivity for `H ≤ S_6`. -/
private def IsBlock6 (H : Subgroup (Equiv.Perm (Fin 6))) (B : Finset (Fin 6)) : Prop :=
  B.Nonempty ∧ ∀ σ ∈ H, B.image σ = B ∨ Disjoint (B.image σ) B

/-- Point stabilizer inside `H`. -/
private def stabH (H : Subgroup (Equiv.Perm (Fin 6))) (x : Fin 6) : Subgroup H where
  carrier := {σ : H | σ.1 x = x}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    change a.1 (b.1 x) = x
    have ha' : a.1 x = x := ha; have hb' : b.1 x = x := hb
    rw [hb', ha']
  inv_mem' := fun {σ} ha => by
    change σ.1⁻¹ x = x
    have ha' : σ.1 x = x := ha
    have h1 : σ.1 (σ.1⁻¹ x) = x := by simp
    exact σ.1.injective (h1.trans ha'.symm)

private lemma card_eq_six_mul_stab {H : Subgroup (Equiv.Perm (Fin 6))}
    (htrans : IsTransitive6 H) (x : Fin 6) :
    Fintype.card H = 6 * Fintype.card (stabH H x) := by
  choose τ hτ_mem hτ_eq using fun y : Fin 6 => htrans x y
  let t : Fin 6 → H := fun y => ⟨τ y, hτ_mem y⟩
  let e : Fin 6 × stabH H x ≃ H :=
    { toFun := fun p => t p.1 * p.2.1
      invFun := fun h => (h.1 x, ⟨(t (h.1 x))⁻¹ * h, by
        change ((t (h.1 x))⁻¹ * h).1 x = x
        have h1 : (t (h.1 x)).1 x = h.1 x := hτ_eq (h.1 x)
        calc ((t (h.1 x))⁻¹ * h).1 x = (t (h.1 x)).1⁻¹ (h.1 x) := rfl
          _ = (t (h.1 x)).1⁻¹ ((t (h.1 x)).1 x) := by rw [h1]
          _ = x := by simp⟩)
      left_inv := fun ⟨y, s⟩ => by
        have hy : (t y * s.1).1 x = y := by
          change (t y).1 (s.1.1 x) = y
          rw [s.2]; exact hτ_eq y
        refine Prod.ext hy ?_
        apply Subtype.ext
        dsimp
        have hsx : s.1.1 x = x := s.2
        rw [hsx, hτ_eq y]; group
      right_inv := fun h => by dsimp; group }
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

private lemma card_stabH_eq {H : Subgroup (Equiv.Perm (Fin 6))}
    (htrans : IsTransitive6 H) (x y : Fin 6) :
    Fintype.card (stabH H x) = Fintype.card (stabH H y) := by
  have hx := card_eq_six_mul_stab htrans x
  have hy := card_eq_six_mul_stab htrans y
  omega

private lemma block_card_dvd_six {H : Subgroup (Equiv.Perm (Fin 6))}
    (htrans : IsTransitive6 H) {B : Finset (Fin 6)} (hB : IsBlock6 H B) :
    B.card ∣ 6 := by
  rcases hB with ⟨⟨b0, hb0⟩, hblk⟩
  let Tset : Finset (Finset (Fin 6)) := (Finset.univ : Finset H).image (fun σ => B.image σ.1)
  have hdisj : Set.PairwiseDisjoint (Tset : Set (Finset (Fin 6))) id := by
    intro U hU V hV hne
    rcases Finset.mem_image.mp hU with ⟨σ, _, rfl⟩
    rcases Finset.mem_image.mp hV with ⟨τ, _, rfl⟩
    have hst : (τ⁻¹ * σ).1 ∈ H := (τ⁻¹ * σ).2
    rcases hblk (τ⁻¹ * σ).1 hst with heq | hdis
    · exfalso; apply hne
      have h1 : (B.image (τ⁻¹ * σ).1).image τ.1 = B.image τ.1 := by rw [heq]
      rw [Finset.image_image] at h1
      have hcomp : (⇑τ.1 ∘ ⇑(τ⁻¹ * σ).1) = ⇑σ.1 := by
        funext x; change (τ * (τ⁻¹ * σ)).1 x = σ.1 x; simp
      rwa [hcomp] at h1
    · change Disjoint (B.image σ.1) (B.image τ.1)
      rw [Finset.disjoint_left] at hdis ⊢
      intro x hxU hxV
      rcases Finset.mem_image.mp hxU with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hxV with ⟨b, hb, hab⟩
      have hmem : (τ⁻¹ * σ).1 a ∈ B.image (τ⁻¹ * σ).1 := Finset.mem_image_of_mem _ ha
      have hmemB : (τ⁻¹ * σ).1 a ∈ B := by
        have hEq : (τ⁻¹ * σ).1 a = b := by
          change τ.1⁻¹ (σ.1 a) = b; rw [← hab]; simp
        rwa [hEq]
      exact hdis hmem hmemB
  have hcov : Tset.biUnion id = (Finset.univ : Finset (Fin 6)) := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    obtain ⟨σ, hσ, hσb⟩ := htrans b0 x
    refine ⟨B.image σ, Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨b0, hb0, hσb⟩
  have hcard6 : (6 : ℕ) = ∑ U ∈ Tset, U.card := by
    have h1 : (Tset.biUnion id).card = 6 := by rw [hcov]; simp
    calc (6 : ℕ) = (Tset.biUnion id).card := h1.symm
      _ = ∑ U ∈ Tset, U.card := Finset.card_biUnion hdisj
  have hconst : ∀ U ∈ Tset, U.card = B.card := by
    intro U hU
    rcases Finset.mem_image.mp hU with ⟨σ, _, rfl⟩
    exact Finset.card_image_of_injective B σ.1.injective
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hcard6
  exact ⟨Tset.card, by linarith⟩

private lemma normal_orbit_isBlock {H : Subgroup (Equiv.Perm (Fin 6))}
    (htrans : IsTransitive6 H) (N : Subgroup H)
    (hnorm : ∀ h : H, ∀ n ∈ N, h * n * h⁻¹ ∈ N)
    (hgt1 : 1 < Fintype.card N) :
    ∃ B : Finset (Fin 6), IsBlock6 H B ∧ 1 < B.card ∧ B.card ∣ Fintype.card N ∧ B.card ∣ 6 := by
  let B : Finset (Fin 6) := (Finset.univ : Finset N).image (fun n => n.1.1 0)
  have h0B : (0 : Fin 6) ∈ B :=
    Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
  have hblk : IsBlock6 H B := by
    refine ⟨⟨0, h0B⟩, fun σ hσ => ?_⟩
    by_cases hdis : Disjoint (B.image σ) B
    · exact Or.inr hdis
    · left
      rw [Finset.not_disjoint_iff] at hdis
      rcases hdis with ⟨y, hy1, hy2⟩
      rcases Finset.mem_image.mp hy1 with ⟨z, hz, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨n1, _, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨n2, _, hyn2⟩
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ σ.injective])
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨n, _, rfl⟩
      let hH : H := ⟨σ, hσ⟩
      have hn' : hH * (n.1 * n1.1⁻¹) * hH⁻¹ ∈ N :=
        hnorm hH _ (N.mul_mem n.2 (N.inv_mem n1.2))
      have hmemN : (hH * (n.1 * n1.1⁻¹) * hH⁻¹) * n2.1 ∈ N := N.mul_mem hn' n2.2
      refine Finset.mem_image.mpr ⟨⟨_, hmemN⟩, Finset.mem_univ _, ?_⟩
      change ((hH * (n.1 * n1.1⁻¹) * hH⁻¹) * n2.1).1 0 = σ (n.1.1 0)
      have hstep : σ⁻¹ (n2.1.1 0) = n1.1.1 0 := by rw [hyn2]; simp
      calc ((hH * (n.1 * n1.1⁻¹) * hH⁻¹) * n2.1).1 0
          = σ (n.1.1 (n1.1.1⁻¹ (σ⁻¹ (n2.1.1 0)))) := rfl
        _ = σ (n.1.1 (n1.1.1⁻¹ (n1.1.1 0))) := by rw [hstep]
        _ = σ (n.1.1 0) := by simp
  have hB_gt1 : 1 < B.card := by
    by_contra hle; push Not at hle
    have hB1 : B.card = 1 := le_antisymm hle (Finset.card_pos.mpr ⟨0, h0B⟩)
    have hfix0 : ∀ n : N, n.1.1 0 = 0 := fun n => by
      have hm : n.1.1 0 ∈ B := Finset.mem_image.mpr ⟨n, Finset.mem_univ _, rfl⟩
      rcases Finset.card_eq_one.mp hB1 with ⟨a, ha⟩
      rw [ha, Finset.mem_singleton] at h0B hm
      exact hm.trans h0B.symm
    have hall1 : ∀ n : N, n = 1 := fun n => by
      apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
      obtain ⟨h, hh, hh0⟩ := htrans 0 x
      let hH : H := ⟨h, hh⟩
      have hconj : hH⁻¹ * n.1 * hH ∈ N := by
        simpa using hnorm hH⁻¹ n.1 n.2
      have hf := hfix0 ⟨_, hconj⟩
      change h⁻¹ (n.1.1 (h 0)) = 0 at hf
      rw [hh0] at hf
      have : h (h⁻¹ (n.1.1 x)) = h 0 := congrArg h hf
      simpa [hh0] using this
    have hcard1 : Fintype.card N ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b => (hall1 a).trans (hall1 b).symm
    omega
  have hB_dvd_N : B.card ∣ Fintype.card N := by
    let SN : Subgroup N :=
      { carrier := {n : N | n.1.1 0 = 0}
        one_mem' := rfl
        mul_mem' := fun {a b} ha hb => by
          change a.1.1 (b.1.1 0) = 0
          have ha' : a.1.1 0 = 0 := ha; have hb' : b.1.1 0 = 0 := hb
          rw [hb', ha']
        inv_mem' := fun {n} ha => by
          change n.1.1⁻¹ 0 = 0
          have ha' : n.1.1 0 = 0 := ha
          have h1 : n.1.1 (n.1.1⁻¹ 0) = 0 := by simp
          exact n.1.1.injective (h1.trans ha'.symm) }
    choose r hr using fun b : B => Finset.mem_image.mp b.2
    let toB : N → B := fun n => ⟨n.1.1 0, Finset.mem_image.mpr ⟨n, Finset.mem_univ _, rfl⟩⟩
    let e : B × SN ≃ N :=
      { toFun := fun p => r p.1 * p.2.1
        invFun := fun n =>
          (toB n, ⟨(r (toB n))⁻¹ * n, by
            change (r (toB n)).1.1⁻¹ (n.1.1 0) = 0
            have hreq : (r (toB n)).1.1 0 = n.1.1 0 := (hr (toB n)).2
            rw [← hreq]; simp⟩)
        left_inv := fun ⟨b, s⟩ => by
          have hb_sub : toB (r b * s.1) = b := Subtype.ext (by
            change (r b).1.1 (s.1.1.1 0) = b.1
            have hs0 : s.1.1.1 0 = 0 := s.2
            rw [hs0]; exact (hr b).2)
          refine Prod.ext hb_sub ?_
          apply Subtype.ext; dsimp only
          rw [hb_sub]; group
        right_inv := fun n => by dsimp; group }
    have hcard : Fintype.card N = B.card * Fintype.card SN := by
      rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]
    exact ⟨Fintype.card SN, hcard⟩
  exact ⟨B, hblk, hB_gt1, hB_dvd_N, block_card_dvd_six htrans hblk⟩

private lemma fix_stab_isBlock {H : Subgroup (Equiv.Perm (Fin 6))}
    (htrans : IsTransitive6 H) :
    let B : Finset (Fin 6) := Finset.univ.filter fun x => ∀ s : stabH H 0, s.1.1 x = x
    IsBlock6 H B := by
  intro B
  have h0B : (0 : Fin 6) ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => s.2⟩
  have hstab_eq : ∀ x ∈ B, stabH H x = stabH H 0 := by
    intro x hx
    have hle : stabH H 0 ≤ stabH H x := fun s hs => (Finset.mem_filter.mp hx).2 ⟨s, hs⟩
    exact (Subgroup.eq_of_le_of_card_ge hle (by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_stabH_eq htrans x 0])).symm
  refine ⟨⟨0, h0B⟩, fun σ hσ => ?_⟩
  by_cases hdis : Disjoint (B.image σ) B
  · exact Or.inr hdis
  · left
    rw [Finset.not_disjoint_iff] at hdis
    rcases hdis with ⟨y, hy1, hy2⟩
    rcases Finset.mem_image.mp hy1 with ⟨x, hx, rfl⟩
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ σ.injective])
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
    have hs_y : s.1 ∈ stabH H (σ x) := by rw [hstab_eq (σ x) hy2]; exact s.2
    let hH : H := ⟨σ, hσ⟩
    have hconj_x : hH⁻¹ * s.1 * hH ∈ stabH H x := by
      change σ⁻¹ (s.1.1 (σ x)) = x
      have : s.1.1 (σ x) = σ x := hs_y
      rw [this]; simp
    have hconj_0 : hH⁻¹ * s.1 * hH ∈ stabH H 0 := by rwa [hstab_eq x hx] at hconj_x
    have hfz := (Finset.mem_filter.mp hz).2 ⟨_, hconj_0⟩
    change σ⁻¹ (s.1.1 (σ z)) = z at hfz
    have := congrArg σ hfz
    simpa using this

/-- Every transitive subgroup of `S_6` whose order is not divisible by `5` is imprimitive. -/
private lemma block_of_card_36_72 {H : Subgroup (Equiv.Perm (Fin 6))}
    (htrans : IsTransitive6 H) (hH_36_72 : Fintype.card H = 36 ∨ Fintype.card H = 72) :
    ∃ B : Finset (Fin 6), IsBlock6 H B ∧ B.card = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let P : Sylow 3 H := default
  have hP_card : Nat.card P = 9 := by
    have hc := Sylow.card_eq_multiplicity P
    rw [Nat.card_eq_fintype_card (α := H)] at hc
    rcases hH_36_72 with h36 | h72
    · rw [h36] at hc
      have hf : (36 : ℕ).factorization 3 = 2 := factorization_eq_of_dvd_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [hf] at hc; simpa using hc
    · rw [h72] at hc
      have hf : (72 : ℕ).factorization 3 = 2 := factorization_eq_of_dvd_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [hf] at hc; simpa using hc
  have hP_idx : P.1.index = 4 ∨ P.1.index = 8 := by
    have hmul := P.1.card_mul_index
    rw [hP_card, Nat.card_eq_fintype_card] at hmul
    omega
  have hn3_mod : Nat.card (Sylow 3 H) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 H
  have hn3_dvd : Nat.card (Sylow 3 H) ∣ P.1.index := P.card_dvd_index
  have hn3_pos : 0 < Nat.card (Sylow 3 H) := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hn3_1_4 : Nat.card (Sylow 3 H) = 1 ∨ Nat.card (Sylow 3 H) = 4 := by
    have hm : Nat.card (Sylow 3 H) % 3 = 1 := hn3_mod
    rcases hP_idx with h4 | h8
    · rw [h4] at hn3_dvd
      have hle := Nat.le_of_dvd (by norm_num) hn3_dvd
      interval_cases h : Nat.card (Sylow 3 H) <;> simp_all
    · rw [h8] at hn3_dvd
      have hle := Nat.le_of_dvd (by norm_num) hn3_dvd
      interval_cases h : Nat.card (Sylow 3 H) <;> simp_all
  rcases hn3_1_4 with hn1 | hn4
  · have : Subsingleton (Sylow 3 H) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    have hPnorm : P.1.Normal := P.normal_of_subsingleton
    have hPgt1 : 1 < Fintype.card P.1 := by rw [← Nat.card_eq_fintype_card]; omega
    obtain ⟨B', hB', hgt1, hdvd9, hdvd6⟩ := normal_orbit_isBlock htrans P.1
      (fun h n hn => hPnorm.conj_mem n hn h) hPgt1
    have hdvd9' : B'.card ∣ 9 := by rwa [← Nat.card_eq_fintype_card, show Nat.card P.1 = 9 from hP_card] at hdvd9
    have hle6 : B'.card ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd6
    have hB'3 : B'.card = 3 := by
      interval_cases h : B'.card <;> simp_all
    exact ⟨B', hB', hB'3⟩
  · let φ : H →* Equiv.Perm (Sylow 3 H) := MulAction.toPermHom H (Sylow 3 H)
    have hcard_perm : Fintype.card (Equiv.Perm (Sylow 3 H)) = 24 := by
      rw [Fintype.card_perm, ← Nat.card_eq_fintype_card, hn4]; norm_num [Nat.factorial]
    have hmul_ker : Fintype.card φ.ker * Fintype.card φ.range = Fintype.card H := by
      have h1 := φ.ker.card_mul_index
      have hidx : φ.ker.index = Fintype.card φ.range := by
        change Nat.card (H ⧸ φ.ker) = _
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, Nat.card_eq_fintype_card]
      rwa [hidx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
    have hrange_dvd24 : Fintype.card φ.range ∣ 24 := by
      have h := Subgroup.card_subgroup_dvd_card φ.range
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_perm] at h
    have h4_dvd_range : 4 ∣ Fintype.card φ.range := by
      choose g hg using fun Q : Sylow 3 H => MulAction.exists_smul_eq H P Q
      let St : Subgroup φ.range :=
        { carrier := {x | x.1 P = P}
          mul_mem' := fun {a b} ha hb => by change a.1 (b.1 P) = P; rw [hb, ha]
          one_mem' := rfl
          inv_mem' := fun {a} ha => by
            change a.1⁻¹ P = P
            have ha' : a.1 P = P := ha
            calc a.1⁻¹ P = a.1⁻¹ (a.1 P) := congrArg (fun z => a.1⁻¹ z) ha'.symm
              _ = P := by simp }
      let r : Sylow 3 H → φ.range := fun Q => ⟨φ (g Q), ⟨g Q, rfl⟩⟩
      have hr : ∀ Q, (r Q).1 P = Q := fun Q => hg Q
      let e : Sylow 3 H × St ≃ φ.range :=
        { toFun := fun ⟨Q, s⟩ => r Q * s.1
          invFun := fun x => (x.1 P, ⟨(r (x.1 P))⁻¹ * x, by
            change (r (x.1 P)).1⁻¹ (x.1 P) = P
            calc (r (x.1 P)).1⁻¹ (x.1 P) = (r (x.1 P)).1⁻¹ ((r (x.1 P)).1 P) := congrArg (fun z => (r (x.1 P)).1⁻¹ z) (hr (x.1 P)).symm
              _ = P := by simp⟩)
          left_inv := fun ⟨Q, s⟩ => by
            have hQ : (r Q * s.1).1 P = Q := by change (r Q).1 (s.1.1 P) = Q; rw [s.2, hr Q]
            refine Prod.ext hQ ?_
            apply Subtype.ext; dsimp only; rw [hQ]; group
          right_inv := fun x => by dsimp; group }
      exact ⟨Fintype.card St, by rw [← Fintype.card_congr e, Fintype.card_prod, ← Nat.card_eq_fintype_card, hn4]⟩
    have hker_cases : Fintype.card φ.ker = 3 ∨ Fintype.card φ.ker = 6 ∨
        Fintype.card φ.ker = 9 ∨ Fintype.card φ.ker = 18 := by
      have hrange_le24 : Fintype.card φ.range ≤ 24 := Nat.le_of_dvd (by norm_num) hrange_dvd24
      have hrange_pos : 0 < Fintype.card φ.range := Fintype.card_pos
      have hcases : Fintype.card φ.range = 4 ∨ Fintype.card φ.range = 8 ∨
          Fintype.card φ.range = 12 ∨ Fintype.card φ.range = 24 := by
        rcases h4_dvd_range with ⟨q, hq⟩
        have hq_pos : 1 ≤ q := by omega
        have hq_le : q ≤ 6 := by omega
        interval_cases q
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · rw [hq] at hrange_dvd24; norm_num at hrange_dvd24
        · rw [hq] at hrange_dvd24; norm_num at hrange_dvd24
        · right; right; right; omega
      rcases hcases with h | h | h | h <;> rw [h] at hmul_ker <;> rcases hH_36_72 with hH' | hH' <;> omega
    let Q : Sylow 3 φ.ker := default
    have hQ_info : (Nat.card Q = 3 ∨ Nat.card Q = 9) ∧ (Q.1.index = 1 ∨ Q.1.index = 2) := by
      have hc := Sylow.card_eq_multiplicity Q
      rw [Nat.card_eq_fintype_card (α := φ.ker)] at hc
      have hmul := Q.1.card_mul_index
      rw [Nat.card_eq_fintype_card (α := φ.ker)] at hmul
      change Nat.card Q * Q.1.index = Fintype.card φ.ker at hmul
      rcases hker_cases with h3 | h6 | h9 | h18
      · rw [h3] at hc hmul
        have hf : (3 : ℕ).factorization 3 = 1 := factorization_eq_of_dvd_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        rw [hf, pow_one] at hc; rw [hc] at hmul
        exact ⟨Or.inl hc, Or.inl (by omega)⟩
      · rw [h6] at hc hmul
        have hf : (6 : ℕ).factorization 3 = 1 := factorization_eq_of_dvd_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        rw [hf, pow_one] at hc; rw [hc] at hmul
        exact ⟨Or.inl hc, Or.inr (by omega)⟩
      · rw [h9] at hc hmul
        have hf : (9 : ℕ).factorization 3 = 2 := factorization_eq_of_dvd_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        rw [hf, show (3 : ℕ) ^ 2 = 9 by norm_num] at hc; rw [hc] at hmul
        exact ⟨Or.inr hc, Or.inl (by omega)⟩
      · rw [h18] at hc hmul
        have hf : (18 : ℕ).factorization 3 = 2 := factorization_eq_of_dvd_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        rw [hf, show (3 : ℕ) ^ 2 = 9 by norm_num] at hc; rw [hc] at hmul
        exact ⟨Or.inr hc, Or.inr (by omega)⟩
    rcases hQ_info with ⟨hQ_card, hQ_idx⟩
    have hnQ_1 : Nat.card (Sylow 3 φ.ker) = 1 := by
      set nQ := Nat.card (Sylow 3 φ.ker)
      have hm : nQ % 3 = 1 := card_sylow_modEq_one 3 φ.ker
      have hd : nQ ∣ Q.1.index := Q.card_dvd_index
      have hle : nQ ≤ 2 := by
        rcases hQ_idx with h1 | h2
        · rw [h1] at hd; exact (Nat.le_of_dvd (by norm_num) hd).trans (by norm_num)
        · rw [h2] at hd; exact Nat.le_of_dvd (by norm_num) hd
      omega
    have : Subsingleton (Sylow 3 φ.ker) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; exact le_of_eq hnQ_1)
    have hQchar : Q.1.Characteristic := Q.characteristic_of_subsingleton
    let N : Subgroup H := Q.1.map φ.ker.subtype
    have hNnorm : ∀ h : H, ∀ n ∈ N, h * n * h⁻¹ ∈ N := by
      intro h n hn
      rcases hn with ⟨q, hq, rfl⟩
      let e : φ.ker ≃* φ.ker :=
        { toFun := fun x => ⟨h * x.1 * h⁻¹, by
            change φ (h * x.1 * h⁻¹) = 1
            have hx : φ x.1 = 1 := x.2
            rw [map_mul, map_mul, map_inv, hx, mul_one, mul_inv_cancel]⟩
          invFun := fun x => ⟨h⁻¹ * x.1 * h, by
            change φ (h⁻¹ * x.1 * h) = 1
            have hx : φ x.1 = 1 := x.2
            rw [map_mul, map_mul, map_inv, hx, mul_one, inv_mul_cancel]⟩
          left_inv := fun x => Subtype.ext (by dsimp; group)
          right_inv := fun x => Subtype.ext (by dsimp; group)
          map_mul' := fun x y => Subtype.ext (by dsimp; group) }
      have hmap : Q.1.map e.toMonoidHom = Q.1 := Subgroup.characteristic_iff_map_eq.mp hQchar e
      have hmemQ : e q ∈ Q.1 := by rw [← hmap]; exact ⟨q, hq, rfl⟩
      exact ⟨e q, hmemQ, rfl⟩
    have hNcard : Fintype.card N = Nat.card Q := by
      let eQN : Q.1 ≃ N :=
        { toFun := fun q => ⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩
          invFun := fun n => ⟨⟨n.1, by rcases n.2 with ⟨q, _, hq⟩; exact hq ▸ q.2⟩, by
            rcases n.2 with ⟨q, hq, hqn⟩
            have hsub : (⟨n.1, by exact hqn ▸ q.2⟩ : φ.ker) = q := Subtype.ext hqn.symm
            rw [hsub]; exact hq⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.card_congr eQN, ← Nat.card_eq_fintype_card]
    have hNgt1 : 1 < Fintype.card N := by omega
    obtain ⟨B', hB', hgt1, hdvdN, hdvd6⟩ := normal_orbit_isBlock htrans N hNnorm hNgt1
    have hdvd9 : B'.card ∣ 9 := by
      rw [hNcard] at hdvdN
      rcases hQ_card with h3 | h9
      · rw [h3] at hdvdN; exact dvd_trans hdvdN (by norm_num)
      · rwa [h9] at hdvdN
    have hle6 : B'.card ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd6
    have hB'3 : B'.card = 3 := by
      interval_cases h : B'.card <;> simp_all
    exact ⟨B', hB', hB'3⟩

private theorem imprimitive_of_not_five_dvd {H : Subgroup (Equiv.Perm (Fin 6))}
    (htrans : IsTransitive6 H) (hndvd5 : ¬ 5 ∣ Fintype.card H) :
    (∃ B : Finset (Fin 6), IsBlock6 H B ∧ B.card = 2) ∨
    (∃ B : Finset (Fin 6), IsBlock6 H B ∧ B.card = 3) := by
  have hfact3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let S := stabH H 0
  have hcardH : Fintype.card H = 6 * Fintype.card S := card_eq_six_mul_stab htrans 0
  have hS_ndvd5 : ¬ 5 ∣ Fintype.card S := fun h5 => hndvd5 (dvd_mul_of_dvd_right h5 6 |>.trans (by rw [hcardH]))
  let B : Finset (Fin 6) := Finset.univ.filter fun x => ∀ s : S, s.1.1 x = x
  have hB : IsBlock6 H B := fix_stab_isBlock htrans
  have hBdvd : B.card ∣ 6 := block_card_dvd_six htrans hB
  have hBpos : 0 < B.card := Finset.card_pos.mpr hB.1
  have hBle6 : B.card ≤ 6 := Nat.le_of_dvd (by norm_num) hBdvd
  interval_cases hBc : B.card
  · -- `B.card = 1`: `S` has no fixed point in `{1,2,3,4,5}`
    have hnofix : ∀ x : Fin 6, x ≠ 0 → ∃ s : S, s.1.1 x ≠ x := by
      intro x hx0
      by_contra hall; push Not at hall
      have hxB : x ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩
      have h0B : (0 : Fin 6) ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => s.2⟩
      rcases Finset.card_eq_one.mp hBc with ⟨a, ha⟩
      rw [ha, Finset.mem_singleton] at hxB h0B
      exact hx0 (hxB.trans h0B.symm)
    -- Orbits of `S` on `Finset.univ.erase 0`
    let orb : Fin 6 → Finset (Fin 6) := fun x => (Finset.univ : Finset S).image (fun s => s.1.1 x)
    have horb_mem : ∀ x, x ∈ orb x := fun x =>
      Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    have horb_sub : ∀ x, x ≠ 0 → orb x ⊆ Finset.univ.erase 0 := by
      intro x hx y hy
      rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hs0
      have : s.1.1 x = s.1.1 0 := by rw [hs0, s.2]
      exact hx (s.1.1.injective this)
    have horb_ge2 : ∀ x, x ≠ 0 → 2 ≤ (orb x).card := by
      intro x hx
      obtain ⟨s, hsx⟩ := hnofix x hx
      have hpair : ({x, s.1.1 x} : Finset (Fin 6)) ⊆ orb x := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact horb_mem y
        · exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
      have hc : ({x, s.1.1 x} : Finset (Fin 6)).card = 2 := Finset.card_pair hsx.symm
      exact hc ▸ Finset.card_le_card hpair
    have horb_dvd : ∀ x, (orb x).card ∣ Fintype.card S := by
      intro x
      let Sx : Subgroup S :=
        { carrier := {s : S | s.1.1 x = x}
          one_mem' := rfl
          mul_mem' := fun {a b} ha hb => by
            change a.1.1 (b.1.1 x) = x
            have ha' : a.1.1 x = x := ha; have hb' : b.1.1 x = x := hb
            rw [hb', ha']
          inv_mem' := fun {s} ha => by
            change s.1.1⁻¹ x = x
            have ha' : s.1.1 x = x := ha
            have h1 : s.1.1 (s.1.1⁻¹ x) = x := by simp
            exact s.1.1.injective (h1.trans ha'.symm) }
      choose r hr using fun y : orb x => Finset.mem_image.mp y.2
      let toO : S → orb x := fun s => ⟨s.1.1 x, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩
      let e : orb x × Sx ≃ S :=
        { toFun := fun p => r p.1 * p.2.1
          invFun := fun s =>
            (toO s, ⟨(r (toO s))⁻¹ * s, by
              change (r (toO s)).1.1⁻¹ (s.1.1 x) = x
              have hreq : (r (toO s)).1.1 x = s.1.1 x := (hr (toO s)).2
              rw [← hreq]; simp⟩)
          left_inv := fun ⟨y, t⟩ => by
            have hy_sub : toO (r y * t.1) = y := Subtype.ext (by
              change (r y).1.1 (t.1.1.1 x) = y.1
              have htx : t.1.1.1 x = x := t.2
              rw [htx]; exact (hr y).2)
            refine Prod.ext hy_sub ?_
            apply Subtype.ext; dsimp only; rw [hy_sub]; group
          right_inv := fun s => by dsimp; group }
      exact ⟨Fintype.card Sx, by rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]⟩
    have horb_inv : ∀ x y, y ∈ orb x → orb y = orb x := by
      intro x y hy
      rcases Finset.mem_image.mp hy with ⟨s0, _, rfl⟩
      ext z; constructor
      · intro hz; rcases Finset.mem_image.mp hz with ⟨s1, _, rfl⟩
        exact Finset.mem_image.mpr ⟨s1 * s0, Finset.mem_univ _, rfl⟩
      · intro hz; rcases Finset.mem_image.mp hz with ⟨s1, _, rfl⟩
        exact Finset.mem_image.mpr ⟨s1 * s0⁻¹, Finset.mem_univ _, by
          change s1.1.1 (s0.1.1⁻¹ (s0.1.1 x)) = s1.1.1 x; simp⟩
    -- Orbit `O1 = orb 1` has size `2` or `3`, and its complement `C = (univ.erase 0) \ O1` is a single orbit of size `3` or `2`!
    let O1 := orb 1
    have hO1_sub : O1 ⊆ Finset.univ.erase 0 := horb_sub 1 (by simp)
    have hO1_ge2 : 2 ≤ O1.card := horb_ge2 1 (by simp)
    have hO1_le5 : O1.card ≤ 5 := by
      have h5 : (Finset.univ.erase (0 : Fin 6)).card = 5 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact h5 ▸ Finset.card_le_card hO1_sub
    have hO1_ne5 : O1.card ≠ 5 := fun h5 => hS_ndvd5 (h5 ▸ horb_dvd 1)
    let C := (Finset.univ.erase 0) \ O1
    have hC_card : C.card = 5 - O1.card := by
      have h5 : (Finset.univ.erase (0 : Fin 6)).card = 5 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hO1_sub, h5]
    have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
    rcases hC_ne with ⟨c0, hc0⟩
    have hc0_ne0 : c0 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hc0).1).1
    have hc0_subC : orb c0 ⊆ C := by
      intro y hy
      refine Finset.mem_sdiff.mpr ⟨horb_sub c0 hc0_ne0 hy, ?_⟩
      intro hyO1
      have heq1 := horb_inv 1 y hyO1
      have heq2 := horb_inv c0 y hy
      have hc0O1 : c0 ∈ O1 := by change c0 ∈ orb 1; rw [← heq1, heq2]; exact horb_mem c0
      exact (Finset.mem_sdiff.mp hc0).2 hc0O1
    have horbc0_ge2 : 2 ≤ (orb c0).card := horb_ge2 c0 hc0_ne0
    have horbc0_leC : (orb c0).card ≤ C.card := Finset.card_le_card hc0_subC
    have hO1_2_or_3 : O1.card = 2 ∨ O1.card = 3 := by omega
    have hC_eq_orb : C = orb c0 := by
      by_contra hne
      have hlt : (orb c0).card < C.card := lt_of_le_of_ne horbc0_leC fun heq =>
        hne (Finset.eq_of_subset_of_card_le hc0_subC heq.ge).symm
      have hsdiff_ne : (C \ orb c0).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hc0_subC]; omega)
      rcases hsdiff_ne with ⟨z, hz⟩
      have hzC : z ∈ C := (Finset.mem_sdiff.mp hz).1
      have hz_ne0 : z ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hzC).1).1
      have hz_sub : orb z ⊆ C \ orb c0 := by
        intro y hy
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨horb_sub z hz_ne0 hy, fun hyO1 => ?_⟩, fun hyc0 => ?_⟩
        · have hzO1 : z ∈ O1 := by
            change z ∈ orb 1; rw [← horb_inv 1 y hyO1, horb_inv z y hy]; exact horb_mem z
          exact (Finset.mem_sdiff.mp hzC).2 hzO1
        · have hzc0 : z ∈ orb c0 := by
            rw [← horb_inv c0 y hyc0, horb_inv z y hy]; exact horb_mem z
          exact (Finset.mem_sdiff.mp hz).2 hzc0
      have h2 := horb_ge2 z hz_ne0
      have hle := Finset.card_le_card hz_sub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hc0_subC] at hle
      omega
    -- Hence `2 ∣ |S|`, `3 ∣ |S|`, and `S` embeds into `Perm O1 × Perm C` (card `12`)!
    have h2_dvd_S : 2 ∣ Fintype.card S := by
      rcases hO1_2_or_3 with h2 | h3
      · exact h2 ▸ horb_dvd 1
      · have hC2 : (orb c0).card = 2 := by rw [← hC_eq_orb]; omega
        exact hC2 ▸ horb_dvd c0
    have h3_dvd_S : 3 ∣ Fintype.card S := by
      rcases hO1_2_or_3 with h2 | h3
      · have hC3 : (orb c0).card = 3 := by rw [← hC_eq_orb]; omega
        exact hC3 ▸ horb_dvd c0
      · exact h3 ▸ horb_dvd 1
    have h6_dvd_S : 6 ∣ Fintype.card S := by
      have hcop : Nat.Coprime 2 3 := by norm_num
      exact hcop.mul_dvd_of_dvd_of_dvd h2_dvd_S h3_dvd_S
    have hS_pres_O1 : ∀ (s : S) (x : Fin 6), x ∈ O1 → s.1.1 x ∈ O1 := by
      intro s x hx
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      exact Finset.mem_image.mpr ⟨s * t, Finset.mem_univ _, rfl⟩
    have hS_pres_C : ∀ (s : S) (x : Fin 6), x ∈ C → s.1.1 x ∈ C := by
      intro s x hx
      rw [hC_eq_orb] at hx ⊢
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      exact Finset.mem_image.mpr ⟨s * t, Finset.mem_univ _, rfl⟩
    let φS : S → Equiv.Perm O1 × Equiv.Perm C := fun s =>
      (⟨fun x => ⟨s.1.1 x.1, hS_pres_O1 s x.1 x.2⟩,
        fun x => ⟨s.1.1⁻¹ x.1, hS_pres_O1 s⁻¹ x.1 x.2⟩,
        fun x => Subtype.ext (by simp),
        fun x => Subtype.ext (by simp)⟩,
       ⟨fun x => ⟨s.1.1 x.1, hS_pres_C s x.1 x.2⟩,
        fun x => ⟨s.1.1⁻¹ x.1, hS_pres_C s⁻¹ x.1 x.2⟩,
        fun x => Subtype.ext (by simp),
        fun x => Subtype.ext (by simp)⟩)
    have hφS_inj : Function.Injective φS := by
      intro s₁ s₂ heq
      apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
      by_cases hx0 : x = 0
      · subst hx0; rw [s₁.2, s₂.2]
      · by_cases hx1 : x ∈ O1
        · have := congrArg (fun p => (p.1 ⟨x, hx1⟩).1) heq
          exact this
        · have hxC : x ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩, hx1⟩
          have := congrArg (fun p => (p.2 ⟨x, hxC⟩).1) heq
          exact this
    have hS_le12 : Fintype.card S ≤ 12 := by
      have hle := Fintype.card_le_of_injective φS hφS_inj
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe] at hle
      rcases hO1_2_or_3 with h2 | h3
      · have hC3 : C.card = 3 := by omega
        rw [h2, hC3] at hle; norm_num [Nat.factorial] at hle; exact hle
      · have hC2 : C.card = 2 := by omega
        rw [h3, hC2] at hle; norm_num [Nat.factorial] at hle; exact hle
    have hS_6_12 : Fintype.card S = 6 ∨ Fintype.card S = 12 := by
      rcases h6_dvd_S with ⟨q, hq⟩
      have hpos : 0 < Fintype.card S := Fintype.card_pos
      have : q = 1 ∨ q = 2 := by omega
      rcases this with rfl | rfl <;> omega
    have hH_36_72 : Fintype.card H = 36 ∨ Fintype.card H = 72 := by omega
    exact Or.inr (block_of_card_36_72 htrans hH_36_72)
  · exact Or.inl ⟨B, hB, hBc⟩
  · exact Or.inr ⟨B, hB, hBc⟩
  · omega
  · omega
  · -- `B.card = 6`: `S = ⊥`, `|H| = 6`, unique Sylow-3 subgroup `P ⊴ H` gives block of size 3!
    have hS1 : Fintype.card S = 1 := by
      have hall1 : ∀ s : S, s = 1 := fun s => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
        have hxB : x ∈ B := by
          have hBeq : B = Finset.univ := Finset.eq_univ_of_card B (by simpa using hBc)
          rw [hBeq]; exact Finset.mem_univ x
        exact (Finset.mem_filter.mp hxB).2 s
      have hle : Fintype.card S ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hall1 a).trans (hall1 b).symm
      have hpos : 0 < Fintype.card S := Fintype.card_pos
      omega
    have hH6 : Fintype.card H = 6 := by omega
    let P : Sylow 3 H := default
    have hP3 : Nat.card P = 3 := by
      have hc := Sylow.card_eq_multiplicity P
      rw [Nat.card_eq_fintype_card (α := H), hH6] at hc
      have hf : (6 : ℕ).factorization 3 = 1 := factorization_eq_of_dvd_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [hf] at hc; simpa using hc
    have hPidx : P.1.index = 2 := by
      have hmul := P.1.card_mul_index
      rw [hP3, Nat.card_eq_fintype_card, hH6] at hmul; omega
    have hPnorm : P.1.Normal := Subgroup.normal_of_index_eq_two hPidx
    have hPgt1 : 1 < Fintype.card P.1 := by rw [← Nat.card_eq_fintype_card]; omega
    obtain ⟨B', hB', hgt1, hdvd3, _⟩ := normal_orbit_isBlock htrans P.1
      (fun h n hn => hPnorm.conj_mem n hn h) hPgt1
    have hdvd3' : B'.card ∣ 3 := by rwa [← Nat.card_eq_fintype_card, show Nat.card P.1 = 3 from hP3] at hdvd3
    have hle3 : B'.card ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd3'
    have hB'3 : B'.card = 3 := by
      interval_cases h : B'.card <;> simp_all
    exact Or.inr ⟨B', hB', hB'3⟩

/-! ## 3. Case 1: Block of Size 3 (`tcC53 = S_3 ≀ C_2`) -/

private lemma pres53_iff (σ : Equiv.Perm (Fin 6)) :
    pres53 σ = true ↔
      (∀ x : Fin 6, inB0_53 x = true → inB0_53 (σ x) = true) ∨
      (∀ x : Fin 6, inB0_53 x = true → inB0_53 (σ x) = false) := by
  simp only [pres53, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro (⟨⟨h0, h2⟩, h3⟩ | ⟨⟨h0, h2⟩, h3⟩)
    · left; intro x hx; fin_cases x <;> simp_all [inB0_53]
    · right; intro x hx; fin_cases x <;> simp_all [inB0_53]
  · rintro (h | h)
    · left; exact ⟨⟨h 0 c53_inB0_023.1, h 2 c53_inB0_023.2.1⟩, h 3 c53_inB0_023.2.2⟩
    · right; exact ⟨⟨h 0 c53_inB0_023.1, h 2 c53_inB0_023.2.1⟩, h 3 c53_inB0_023.2.2⟩

private lemma pres53_compl (σ : Equiv.Perm (Fin 6)) :
    ((∀ x : Fin 6, inB0_53 x = true → inB0_53 (σ x) = true) →
     (∀ x : Fin 6, inB0_53 x = false → inB0_53 (σ x) = false)) ∧
    ((∀ x : Fin 6, inB0_53 x = true → inB0_53 (σ x) = false) →
     (∀ x : Fin 6, inB0_53 x = false → inB0_53 (σ x) = true)) := by
  let S0 : Finset (Fin 6) := Finset.univ.filter fun x => inB0_53 x = true
  have hS0_card : S0.card = 3 := by convert c53_S0_card
  constructor
  · intro h x hx
    have himg : S0.image σ = S0 := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ σ.injective])
      intro y hy; rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h z (Finset.mem_filter.mp hz).2⟩
    by_contra hne
    have htrue : inB0_53 (σ x) = true := by cases h1 : inB0_53 (σ x) <;> simp_all
    have hmem : σ x ∈ S0.image σ := by rw [himg]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
    rcases Finset.mem_image.mp hmem with ⟨z, hz, hzx⟩
    have hxz : z = x := σ.injective hzx
    subst hxz
    exact Bool.noConfusion ((Finset.mem_filter.mp hz).2.symm.trans hx)
  · intro h x hx
    let S1 : Finset (Fin 6) := Finset.univ.filter fun x => inB0_53 x = false
    have hS1_card : S1.card = 3 := by convert c53_S1_card
    have himg : S0.image σ = S1 := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ σ.injective, hS0_card, hS1_card])
      intro y hy; rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h z (Finset.mem_filter.mp hz).2⟩
    by_contra hne
    have hfalse : inB0_53 (σ x) = false := by cases h1 : inB0_53 (σ x) <;> simp_all
    have hmem : σ x ∈ S0.image σ := by rw [himg]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfalse⟩
    rcases Finset.mem_image.mp hmem with ⟨z, hz, hzx⟩
    have hxz : z = x := σ.injective hzx
    subst hxz
    exact Bool.noConfusion ((Finset.mem_filter.mp hz).2.symm.trans hx)

private lemma elem53_surj {σ : Equiv.Perm (Fin 6)} (hp : pres53 σ = true) :
    ∃ (a b : Fin 6) (sw : Bool), σ = elem53 a b sw := by
  rcases (pres53_iff σ).mp hp with h0 | h1
  · have hc0 := (pres53_compl σ).1 h0
    have hfa_inj : Function.Injective (fun i : Fin 3 => pos53 (σ (b0_53 i))) := by
      intro i j hij
      dsimp only at hij
      have hi := h0 (b0_53 i) (c53_pos_b0 i).2
      have hj := h0 (b0_53 j) (c53_pos_b0 j).2
      have heq : σ (b0_53 i) = σ (b0_53 j) := by
        have h1 := c53_b_pos (σ (b0_53 i)); simp only [hi, ↓reduceIte] at h1
        have h2 := c53_b_pos (σ (b0_53 j)); simp only [hj, ↓reduceIte] at h2
        rw [← h1, ← h2, hij]
      have hb := σ.injective heq
      rw [← (c53_pos_b0 i).1, ← (c53_pos_b0 j).1, hb]
    have hfb_inj : Function.Injective (fun i : Fin 3 => pos53 (σ (b1_53 i))) := by
      intro i j hij
      dsimp only at hij
      have hi := hc0 (b1_53 i) (c53_pos_b1 i).2
      have hj := hc0 (b1_53 j) (c53_pos_b1 j).2
      have heq : σ (b1_53 i) = σ (b1_53 j) := by
        have h1 := c53_b_pos (σ (b1_53 i)); simp only [hi, Bool.false_eq_true, ↓reduceIte] at h1
        have h2 := c53_b_pos (σ (b1_53 j)); simp only [hj, Bool.false_eq_true, ↓reduceIte] at h2
        rw [← h1, ← h2, hij]
      have hb := σ.injective heq
      rw [← (c53_pos_b1 i).1, ← (c53_pos_b1 j).1, hb]
    let τa : Equiv.Perm (Fin 3) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hfa_inj)
    let τb : Equiv.Perm (Fin 3) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hfb_inj)
    refine ⟨s3I τa, s3I τb, false, ?_⟩
    apply Equiv.ext; intro x
    change σ x = elem53Fun (s3I τa) (s3I τb) false x
    unfold elem53Fun
    rw [s3I_right, s3I_right]
    cases hx : inB0_53 x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hbx : b1_53 (pos53 x) = x := by
        have := c53_b_pos x; simpa [hx] using this
      have hsx : inB0_53 (σ x) = false := hc0 x hx
      have hrec := c53_b_pos (σ x); simp only [hsx, Bool.false_eq_true, ↓reduceIte] at hrec
      change σ x = b1_53 (pos53 (σ (b1_53 (pos53 x))))
      rw [hbx, hrec]
    · simp only [↓reduceIte, Bool.false_eq_true]
      have hbx : b0_53 (pos53 x) = x := by
        have := c53_b_pos x; simpa [hx] using this
      have hsx : inB0_53 (σ x) = true := h0 x hx
      have hrec := c53_b_pos (σ x); simp only [hsx, ↓reduceIte] at hrec
      change σ x = b0_53 (pos53 (σ (b0_53 (pos53 x))))
      rw [hbx, hrec]
  · have hc1 := (pres53_compl σ).2 h1
    have hfb_inj : Function.Injective (fun i : Fin 3 => pos53 (σ (b0_53 i))) := by
      intro i j hij
      dsimp only at hij
      have hi := h1 (b0_53 i) (c53_pos_b0 i).2
      have hj := h1 (b0_53 j) (c53_pos_b0 j).2
      have heq : σ (b0_53 i) = σ (b0_53 j) := by
        have h1' := c53_b_pos (σ (b0_53 i)); simp only [hi, Bool.false_eq_true, ↓reduceIte] at h1'
        have h2' := c53_b_pos (σ (b0_53 j)); simp only [hj, Bool.false_eq_true, ↓reduceIte] at h2'
        rw [← h1', ← h2', hij]
      have hb := σ.injective heq
      rw [← (c53_pos_b0 i).1, ← (c53_pos_b0 j).1, hb]
    have hfa_inj : Function.Injective (fun i : Fin 3 => pos53 (σ (b1_53 i))) := by
      intro i j hij
      dsimp only at hij
      have hi := hc1 (b1_53 i) (c53_pos_b1 i).2
      have hj := hc1 (b1_53 j) (c53_pos_b1 j).2
      have heq : σ (b1_53 i) = σ (b1_53 j) := by
        have h1' := c53_b_pos (σ (b1_53 i)); simp only [hi, ↓reduceIte] at h1'
        have h2' := c53_b_pos (σ (b1_53 j)); simp only [hj, ↓reduceIte] at h2'
        rw [← h1', ← h2', hij]
      have hb := σ.injective heq
      rw [← (c53_pos_b1 i).1, ← (c53_pos_b1 j).1, hb]
    let τa : Equiv.Perm (Fin 3) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hfa_inj)
    let τb : Equiv.Perm (Fin 3) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hfb_inj)
    refine ⟨s3I τa, s3I τb, true, ?_⟩
    apply Equiv.ext; intro x
    change σ x = elem53Fun (s3I τa) (s3I τb) true x
    unfold elem53Fun
    rw [s3I_right, s3I_right]
    cases hx : inB0_53 x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hbx : b1_53 (pos53 x) = x := by
        have := c53_b_pos x; simpa [hx] using this
      have hsx : inB0_53 (σ x) = true := hc1 x hx
      have hrec := c53_b_pos (σ x); simp only [hsx, ↓reduceIte] at hrec
      change σ x = b0_53 (pos53 (σ (b1_53 (pos53 x))))
      rw [hbx, hrec]
    · simp only [↓reduceIte]
      have hbx : b0_53 (pos53 x) = x := by
        have := c53_b_pos x; simpa [hx] using this
      have hsx : inB0_53 (σ x) = false := h1 x hx
      have hrec := c53_b_pos (σ x); simp only [hsx, Bool.false_eq_true, ↓reduceIte] at hrec
      change σ x = b1_53 (pos53 (σ (b0_53 (pos53 x))))
      rw [hbx, hrec]

private lemma mem_canonC53_iff (σ : Equiv.Perm (Fin 6)) :
    σ ∈ tcC53 ↔ pres53 σ = true := by
  constructor
  · intro hσ
    refine Subgroup.closure_induction (p := fun x _ => pres53 x = true)
      (mem := fun g hg => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl
        · exact c53_g1_g160_pres.1
        · exact c53_g1_g160_pres.2)
      (one := c53_pres_one)
      (mul := fun x y _ _ hx hy => by
        rw [pres53_iff] at hx hy ⊢
        rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
        · left; intro z hz; exact hx0 _ (hy0 z hz)
        · right; intro z hz; exact (pres53_compl x).1 hx0 _ (hy1 z hz)
        · right; intro z hz; exact hx1 _ (hy0 z hz)
        · left; intro z hz; exact (pres53_compl x).2 hx1 _ (hy1 z hz))
      (inv := fun x _ hx => by
        rw [pres53_iff] at hx ⊢
        rcases hx with hx0 | hx1
        · left; intro z hz
          cases hxz : inB0_53 (x⁻¹ z) with
          | true => rfl
          | false =>
            have h1 := (pres53_compl x).1 hx0 (x⁻¹ z) hxz
            have hxinv : x (x⁻¹ z) = z := by simp
            rw [hxinv] at h1
            exact Bool.noConfusion (hz.symm.trans h1)
        · right; intro z hz
          cases hxz : inB0_53 (x⁻¹ z) with
          | false => rfl
          | true =>
            have h1 := hx1 (x⁻¹ z) hxz
            have hxinv : x (x⁻¹ z) = z := by simp
            rw [hxinv] at h1
            exact Bool.noConfusion (hz.symm.trans h1))
      hσ
  · intro hp
    obtain ⟨a, b, sw, rfl⟩ := elem53_surj hp
    rw [c53_elem_word_ok]
    have hg1 : g1 ∈ tcC53 := Subgroup.subset_closure (by simp)
    have hg160 : g160 ∈ tcC53 := Subgroup.subset_closure (by simp)
    have h10 : elem53 1 0 false ∈ tcC53 := c53_b_gens_words.1 ▸ evalWord_mem _ hg1 hg160 _
    have h30 : elem53 3 0 false ∈ tcC53 := c53_b_gens_words.2.1 ▸ evalWord_mem _ hg1 hg160 _
    have h01 : elem53 0 1 false ∈ tcC53 := c53_b_gens_words.2.2.1 ▸ evalWord_mem _ hg1 hg160 _
    have h03 : elem53 0 3 false ∈ tcC53 := c53_b_gens_words.2.2.2.1 ▸ evalWord_mem _ hg1 hg160 _
    have hsw : elem53 0 0 true ∈ tcC53 := c53_b_gens_words.2.2.2.2 ▸ evalWord_mem _ hg1 hg160 _
    cases sw <;> simp only [↓reduceIte, Bool.false_eq_true]
    · refine tcC53.mul_mem (tcC53.mul_mem tcC53.one_mem ?_) ?_
      · split_ifs; exact tcC53.pow_mem h10 _; exact tcC53.mul_mem h30 (tcC53.pow_mem h10 _)
      · split_ifs; exact tcC53.pow_mem h01 _; exact tcC53.mul_mem h03 (tcC53.pow_mem h01 _)
    · refine tcC53.mul_mem (tcC53.mul_mem hsw ?_) ?_
      · split_ifs; exact tcC53.pow_mem h10 _; exact tcC53.mul_mem h30 (tcC53.pow_mem h10 _)
      · split_ifs; exact tcC53.pow_mem h01 _; exact tcC53.mul_mem h03 (tcC53.pow_mem h01 _)

private lemma classify_c53_from_kid {H : Subgroup (Equiv.Perm (Fin 6))}
    (hH : H ≤ tcC53) (kid : Fin 5) (sid : Fin 36)
    (hs : elem53S sid ∈ H)
    (hK : ∀ ab : Fin 36, elem53B ab ∈ H ↔ k53Mem kid ab = true) :
    ∃ (i : Fin 16) (π : Equiv.Perm (Fin 6)), conjSubgroup π H = canonTransGroup i := by
  have hvalid : k53ValidS kid sid = true := by
    simp only [k53ValidS, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · have hss_mem : elem53S sid * elem53S sid ∈ H := H.mul_mem hs hs
      obtain ⟨a, b, sw, hab⟩ := elem53_surj ((mem_canonC53_iff _).mp (hH hss_mem))
      have hsw : sw = false := by
        have his : isB33 (elem53S sid * elem53S sid) = true := by
          have hs_eq : elem53S sid * elem53S sid =
              elem53 (s3I (s3E ⟨sid.1 / 6, by omega⟩ * s3E ⟨sid.1 % 6, by omega⟩))
                     (s3I (s3E ⟨sid.1 % 6, by omega⟩ * s3E ⟨sid.1 / 6, by omega⟩)) false := by
            exact c53_sq_S _ _
          rw [hs_eq]; exact elem53_B_isB33 _ _
        cases sw
        · rfl
        · rw [hab, elem53_S_notB33] at his; exact Bool.noConfusion his
      subst hsw
      let ab : Fin 36 := ⟨6 * a.1 + b.1, by omega⟩
      have hab' : elem53B ab = elem53 a b false := by
        simp only [elem53B, ab]
        congr 1 <;> (ext; dsimp; omega)
      refine ⟨ab, List.mem_finRange ab, (hK ab).mp (hab' ▸ hab ▸ hss_mem), hab.trans hab'.symm⟩
    · intro ab _
      by_cases hkab : k53Mem kid ab = true
      · right
        have hmem : elem53S sid * elem53B ab * (elem53S sid)⁻¹ ∈ H :=
          H.mul_mem (H.mul_mem hs ((hK ab).mpr hkab)) (H.inv_mem hs)
        have hconj := elem53_conj_S ⟨sid.1 / 6, by omega⟩ ⟨sid.1 % 6, by omega⟩
          ⟨ab.1 / 6, by omega⟩ ⟨ab.1 % 6, by omega⟩
        let ca := s3I (s3E ⟨sid.1 / 6, by omega⟩ * s3E ⟨ab.1 % 6, by omega⟩ * (s3E ⟨sid.1 / 6, by omega⟩)⁻¹)
        let cb := s3I (s3E ⟨sid.1 % 6, by omega⟩ * s3E ⟨ab.1 / 6, by omega⟩ * (s3E ⟨sid.1 % 6, by omega⟩)⁻¹)
        let cd : Fin 36 := ⟨6 * ca.1 + cb.1, by omega⟩
        have hcd' : elem53B cd = elem53 ca cb false := by
          simp only [elem53B, cd]
          congr 1 <;> (ext; dsimp; omega)
        have hceq : elem53S sid * elem53B ab * (elem53S sid)⁻¹ = elem53B cd :=
          hconj.trans hcd'.symm
        exact ⟨cd, List.mem_finRange cd, (hK cd).mp (hceq ▸ hmem), hceq⟩
      · left; exact Bool.eq_false_iff.mpr hkab
  have hok := c53_cases_ok kid sid
  simp only [checkC53Case, hvalid, Bool.not_true, Bool.false_or] at hok
  cases hcase : c53Case kid sid with
  | none => rw [hcase] at hok; exact Bool.noConfusion hok
  | some p =>
    rcases p with ⟨s0, cc⟩
    rw [hcase, Bool.and_eq_true] at hok
    rcases hok with ⟨hdiff, hcc⟩
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdiff
    rcases hdiff with ⟨ab, _, hkab, heq⟩
    have hs0 : elem53S s0 ∈ H := by
      have hm : (elem53S sid)⁻¹ * elem53S s0 ∈ H := heq ▸ (hK ab).mpr hkab
      have hmul : elem53S sid * ((elem53S sid)⁻¹ * elem53S s0) = elem53S s0 := by group
      exact hmul ▸ H.mul_mem hs hm
    refine ⟨cc.cls, cc.pi, conjSubgroup_eq_of_checkConjCase H (k53Gens kid ++ [elem53S s0]) cc hcc ?_ ?_⟩
    · intro g hg
      rw [List.mem_append, List.mem_singleton] at hg
      rcases hg with hgk | rfl
      · have hall := List.all_eq_true.mp (c53_k53Mem_gens_b kid) g hgk
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
        rcases hall with ⟨ab', _, hkab', rfl⟩
        exact (hK ab').mpr hkab'
      · exact hs0
    · intro x hx
      let gs := k53Gens kid ++ [elem53S s0]
      let G := Subgroup.closure (gs.toFinset : Set (Equiv.Perm (Fin 6)))
      have hgs_sub : ∀ g ∈ gs, g ∈ G := fun g hg => Subgroup.subset_closure (List.mem_toFinset.mpr hg)
      have hkg_sub : ∀ g ∈ k53Gens kid, g ∈ G := fun g hg => hgs_sub g (List.mem_append_left _ hg)
      have hs0G : elem53S s0 ∈ G := hgs_sub _ (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨a, b, sw, rfl⟩ := elem53_surj ((mem_canonC53_iff _).mp (hH hx))
      cases sw
      · let ab' : Fin 36 := ⟨6 * a.1 + b.1, by omega⟩
        have hab' : elem53B ab' = elem53 a b false := by
          simp only [elem53B, ab']; congr 1 <;> (ext; dsimp; omega)
        have hkab' : k53Mem kid ab' = true := (hK ab').mp (hab'.symm ▸ hx)
        rw [← hab', ← k53ElemWord_ok kid ab' hkab']
        exact evalIdx_mem G (k53Gens kid) hkg_sub _
      · have hprod : (elem53S s0)⁻¹ * elem53 a b true =
            elem53 (s3I ((s3E ⟨s0.1 % 6, by omega⟩)⁻¹ * s3E b))
                   (s3I ((s3E ⟨s0.1 / 6, by omega⟩)⁻¹ * s3E a)) false := by
          have := elem53_mul_S_inv ⟨s0.1 / 6, by omega⟩ ⟨s0.1 % 6, by omega⟩ a b
          exact this
        let ca := s3I ((s3E ⟨s0.1 % 6, by omega⟩)⁻¹ * s3E b)
        let cb := s3I ((s3E ⟨s0.1 / 6, by omega⟩)⁻¹ * s3E a)
        let ab' : Fin 36 := ⟨6 * ca.1 + cb.1, by omega⟩
        have hab' : elem53B ab' = (elem53S s0)⁻¹ * elem53 a b true := by
          rw [hprod]; simp only [elem53B, ab']; congr 1 <;> (ext; dsimp; omega)
        have hkab' : k53Mem kid ab' = true := (hK ab').mp (hab'.symm ▸ H.mul_mem (H.inv_mem hs0) hx)
        have hmemG : elem53B ab' ∈ G := by
          rw [← k53ElemWord_ok kid ab' hkab']
          exact evalIdx_mem G (k53Gens kid) hkg_sub _
        have hrec : elem53 a b true = elem53S s0 * elem53B ab' := by rw [hab']; group
        rw [hrec]; exact G.mul_mem hs0G hmemG

private lemma classify_le_canonC53 {H : Subgroup (Equiv.Perm (Fin 6))}
    (htrans : IsTransitive6 H) (hH : H ≤ tcC53) :
    ∃ (i : Fin 16) (π : Equiv.Perm (Fin 6)), conjSubgroup π H = canonTransGroup i := by
  -- Find a block-swapping element `s = elem53 sa sb true ∈ H`
  obtain ⟨s, hsH, hs01⟩ := htrans 0 1
  obtain ⟨sa, sb, ssw, rfl⟩ := elem53_surj ((mem_canonC53_iff _).mp (hH hsH))
  have hssw : ssw = true := by
    cases ssw
    · exfalso
      have h0 := elem53_B_isB33 sa sb
      simp only [isB33, Bool.and_eq_true] at h0
      rw [hs01] at h0
      exact Bool.noConfusion h0.1.1
    · rfl
  subst hssw
  let sid : Fin 36 := ⟨6 * sa.1 + sb.1, by omega⟩
  have hsid_eq : elem53S sid = elem53 sa sb true := by
    simp only [elem53S, sid]; congr 1 <;> (ext; dsimp; omega)
  have hsid_mem : elem53S sid ∈ H := hsid_eq.symm ▸ hsH
  -- Also `H ∩ B33` has index 2 in `H`, hence order divisible by `3`, so `∃ k0 ∈ H ∩ B33` of order `3`
  let K : Subgroup H :=
    { carrier := {h : H | isB33 h.1 = true}
      one_mem' := c53_isB33_one
      mul_mem' := fun {x y} hx hy => by
        have hx' : isB33 x.1 = true := hx
        have hy' : isB33 y.1 = true := hy
        obtain ⟨ax, bx, swx, hxe⟩ := elem53_surj ((mem_canonC53_iff _).mp (hH x.2))
        obtain ⟨ay, by_, swy, hye⟩ := elem53_surj ((mem_canonC53_iff _).mp (hH y.2))
        have hx0 : swx = false := by cases swx; rfl; rw [hxe, elem53_S_notB33] at hx'; exact Bool.noConfusion hx'
        have hy0 : swy = false := by cases swy; rfl; rw [hye, elem53_S_notB33] at hy'; exact Bool.noConfusion hy'
        subst hx0 hy0
        change isB33 (x.1 * y.1) = true
        rw [hxe, hye, elem53_mul_B]; exact elem53_B_isB33 _ _
      inv_mem' := fun {x} hx => by
        have hx' : isB33 x.1 = true := hx
        obtain ⟨ax, bx, swx, hxe⟩ := elem53_surj ((mem_canonC53_iff _).mp (hH x.2))
        have hx0 : swx = false := by cases swx; rfl; rw [hxe, elem53_S_notB33] at hx'; exact Bool.noConfusion hx'
        subst hx0
        change isB33 x.1⁻¹ = true
        rw [hxe, elem53_inv_B]; exact elem53_B_isB33 _ _ }
  have hK_idx : K.index = 2 := by
    let e : H ⧸ K ≃ Bool :=
      { toFun := Quotient.lift (fun h : H => isB33 h.1) (fun x y hxy => by
          have hxy' : isB33 (x.1⁻¹ * y.1) = true := QuotientGroup.leftRel_apply.mp hxy
          obtain ⟨ax, bx, swx, hxe⟩ := elem53_surj ((mem_canonC53_iff _).mp (hH x.2))
          obtain ⟨ay, by_, swy, hye⟩ := elem53_surj ((mem_canonC53_iff _).mp (hH y.2))
          cases swx <;> cases swy
          · rw [hxe, hye, elem53_B_isB33, elem53_B_isB33]
          · exfalso
            have hm : x.1⁻¹ * y.1 = elem53 (s3I ((s3E ax)⁻¹ * s3E ay)) (s3I ((s3E bx)⁻¹ * s3E by_)) true := by
              rw [hxe, hye]; exact c53_invB_mul_S _ _ _ _
            rw [hm, elem53_S_notB33] at hxy'; exact Bool.noConfusion hxy'
          · exfalso
            have hm : x.1⁻¹ * y.1 = elem53 (s3I ((s3E bx)⁻¹ * s3E by_)) (s3I ((s3E ax)⁻¹ * s3E ay)) true := by
              rw [hxe, hye]; exact c53_invS_mul_B _ _ _ _
            rw [hm, elem53_S_notB33] at hxy'; exact Bool.noConfusion hxy'
          · rw [hxe, hye, elem53_S_notB33, elem53_S_notB33])
        invFun := fun b => if b then QuotientGroup.mk (1 : H) else QuotientGroup.mk ⟨elem53 sa sb true, hsH⟩
        left_inv := fun q => Quotient.inductionOn' q fun h => by
          obtain ⟨a, b, sw, he⟩ := elem53_surj ((mem_canonC53_iff _).mp (hH h.2))
          cases sw
          · dsimp; rw [he, elem53_B_isB33]; simp only [↓reduceIte]
            exact (QuotientGroup.eq).mpr (by
              change isB33 ((1 : H)⁻¹ * h).1 = true
              simpa [he] using elem53_B_isB33 a b)
          · dsimp; rw [he, elem53_S_notB33]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact (QuotientGroup.eq).mpr (by
              change isB33 ((elem53 sa sb true)⁻¹ * h.1) = true
              rw [he, elem53_mul_S_inv]; exact elem53_B_isB33 _ _)
        right_inv := fun b => by
          cases b
          · dsimp; exact elem53_S_notB33 sa sb
          · dsimp; exact c53_isB33_one }
    change Nat.card (H ⧸ K) = 2
    rw [Nat.card_congr e]; simp
  have h3_dvd_K : 3 ∣ Fintype.card K := by
    have hH6 := card_eq_six_mul_stab htrans 0
    have hmul := K.card_mul_index
    rw [hK_idx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hH6] at hmul
    exact ⟨Fintype.card (stabH H 0), by omega⟩
  obtain ⟨k0, hk0_ord⟩ := exists_prime_orderOf_dvd_card 3 h3_dvd_K
  have hk0_pow3 : k0.1.1 ^ 3 = 1 := by
    have h1 := pow_orderOf_eq_one k0
    rw [hk0_ord] at h1
    exact congrArg (fun x : K => x.1.1) h1
  have hk0_ne1 : k0.1.1 ≠ 1 := by
    intro h1
    have hk1 : k0 = 1 := Subtype.ext (Subtype.ext h1)
    rw [hk1, orderOf_one] at hk0_ord; omega
  obtain ⟨a0, b0, sw0, hk0_eq⟩ := elem53_surj ((mem_canonC53_iff _).mp (hH k0.1.2))
  have hsw0 : sw0 = false := by
    cases sw0; rfl
    have := k0.2; change isB33 k0.1.1 = true at this
    rw [hk0_eq, elem53_S_notB33] at this; exact Bool.noConfusion this
  subst hsw0
  have ha0b0 := c53_ord3_B a0 b0 (hk0_eq ▸ hk0_pow3) (hk0_eq ▸ hk0_ne1)
  have hk0_H : elem53 a0 b0 false ∈ H := hk0_eq ▸ k0.1.2
  -- Helper: `elem53 1 0 false ∈ H → elem53 0 1 false ∈ H` (and vice versa) via conjugation by `s`
  have h10_to_01 : elem53 1 0 false ∈ H → elem53 0 1 false ∈ H := fun h10 => by
    have hc : elem53 sa sb true * elem53 1 0 false * (elem53 sa sb true)⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem hsH h10) (H.inv_mem hsH)
    rcases c53_conj_10_S sa sb with heq | heq
    · rwa [heq] at hc
    · rw [heq] at hc
      have hsq : elem53 0 2 false ^ 2 ∈ H := H.pow_mem hc 2
      rwa [c53_pows_basic.2.2.2.1] at hsq
  have h01_to_10 : elem53 0 1 false ∈ H → elem53 1 0 false ∈ H := fun h01 => by
    have hc : elem53 sa sb true * elem53 0 1 false * (elem53 sa sb true)⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem hsH h01) (H.inv_mem hsH)
    rcases c53_conj_01_S sa sb with heq | heq
    · rwa [heq] at hc
    · rw [heq] at hc
      have hsq : elem53 2 0 false ^ 2 ∈ H := H.pow_mem hc 2
      rwa [c53_pows_basic.2.1] at hsq
  -- Split on whether `C_3 × C_3 ≤ H` (`elem53 1 0 false ∈ H ∧ elem53 0 1 false ∈ H`)
  by_cases hc3x3 : elem53 1 0 false ∈ H ∧ elem53 0 1 false ∈ H
  · rcases hc3x3 with ⟨h10, h01⟩
    by_cases hmixed : ∃ a b : Fin 6, elem53 a b false ∈ H ∧ ((a.1 < 3 ∧ 3 ≤ b.1) ∨ (3 ≤ a.1 ∧ b.1 < 3))
    · -- `K = B33`, so `H = tcC53` (`canonTransGroup 12`)!
      rcases hmixed with ⟨am, bm, hmH, hne⟩
      have h30_and_03 : elem53 3 0 false ∈ H ∧ elem53 0 3 false ∈ H := by
        rcases hne with ⟨ham, hbm⟩ | ⟨ham, hbm⟩
        · have h03 : elem53 0 3 false ∈ H := by
            rw [c53_even_odd_03 am bm ham hbm]
            exact H.mul_mem (H.mul_mem hmH (H.pow_mem h10 _)) (H.pow_mem h01 _)
          have hc : elem53 sa sb true * elem53 0 3 false * (elem53 sa sb true)⁻¹ ∈ H :=
            H.mul_mem (H.mul_mem hsH h03) (H.inv_mem hsH)
          have h30 : elem53 3 0 false ∈ H := by
            rcases c53_conj_03_S sa sb with heq | heq | heq
            · rw [heq] at hc; exact hc
            · rw [heq] at hc; rw [← (c53_k0_to_30 4 (by norm_num)).1]; exact H.mul_mem hc (H.pow_mem h10 _)
            · rw [heq] at hc; rw [← (c53_k0_to_30 5 (by norm_num)).1]; exact H.mul_mem hc (H.pow_mem h10 _)
          exact ⟨h30, h03⟩
        · have h30 : elem53 3 0 false ∈ H := by
            rw [c53_odd_even_30 am bm ham hbm]
            exact H.mul_mem (H.mul_mem hmH (H.pow_mem h10 _)) (H.pow_mem h01 _)
          have hc : elem53 sa sb true * elem53 3 0 false * (elem53 sa sb true)⁻¹ ∈ H :=
            H.mul_mem (H.mul_mem hsH h30) (H.inv_mem hsH)
          have h03 : elem53 0 3 false ∈ H := by
            rcases c53_conj_30_S sa sb with heq | heq | heq
            · rw [heq] at hc; exact hc
            · rw [heq] at hc; rw [← (c53_k0_to_30 4 (by norm_num)).2]; exact H.mul_mem hc (H.pow_mem h01 _)
            · rw [heq] at hc; rw [← (c53_k0_to_30 5 (by norm_num)).2]; exact H.mul_mem hc (H.pow_mem h01 _)
          exact ⟨h30, h03⟩
      have hallB : ∀ a b : Fin 6, elem53 a b false ∈ H := fun a b => by
        rw [c53_elem_word_ok a b false]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        refine H.mul_mem ?_ ?_
        · split_ifs
          · exact H.pow_mem h10 _
          · exact H.mul_mem h30_and_03.1 (H.pow_mem h10 _)
        · split_ifs
          · exact H.pow_mem h01 _
          · exact H.mul_mem h30_and_03.2 (H.pow_mem h01 _)
      have hHeq : H = tcC53 := by
        refine le_antisymm hH fun σ hσ => ?_
        obtain ⟨a, b, sw, rfl⟩ := elem53_surj ((mem_canonC53_iff _).mp hσ)
        cases sw
        · exact hallB a b
        · have hprod := elem53_mul_S_inv sa sb a b
          have hmemB : (elem53 sa sb true)⁻¹ * elem53 a b true ∈ H := hprod ▸ hallB _ _
          have hrec : elem53 a b true = elem53 sa sb true * ((elem53 sa sb true)⁻¹ * elem53 a b true) := by group
          exact hrec ▸ H.mul_mem hsH hmemB
      exact ⟨12, 1, by rw [conjSubgroup_one, hHeq]; rfl⟩
    · push Not at hmixed
      by_cases hodd : ∃ a b : Fin 6, elem53 a b false ∈ H ∧ 3 ≤ a.1 ∧ 3 ≤ b.1
      · -- `K = (S_3 × S_3)^+` (`kid = 4`)
        rcases hodd with ⟨ao, bo, hoH, hao, hbo⟩
        have h33 : elem53 3 3 false ∈ H := by
          rw [c53_odd_odd_33 ao bo hao hbo]
          exact H.mul_mem (H.mul_mem hoH (H.pow_mem h10 _)) (H.pow_mem h01 _)
        refine classify_c53_from_kid hH 4 sid hsid_mem fun ab => ?_
        rw [k53Mem_4]
        dsimp only [elem53B]
        constructor
        · intro hmem
          have hne := hmixed ⟨ab.1 / 6, by omega⟩ ⟨ab.1 % 6, by omega⟩ hmem
          dsimp only at hne
          omega
        · intro heq
          by_cases h1 : ab.1 / 6 < 3
          · have h2 : ab.1 % 6 < 3 := heq.mp h1
            rw [c53_c3x3_mul ⟨ab.1 / 6, by omega⟩ ⟨ab.1 % 6, by omega⟩ h1 h2]
            exact H.mul_mem (H.pow_mem h10 _) (H.pow_mem h01 _)
          · have h2 : 3 ≤ ab.1 % 6 := by have := mt heq.mpr h1; omega
            rw [c53_odd_odd_decomp ⟨ab.1 / 6, by omega⟩ ⟨ab.1 % 6, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
            exact H.mul_mem (H.mul_mem h33 (H.pow_mem h10 _)) (H.pow_mem h01 _)
      · -- `K = C_3 × C_3` (`kid = 3`)
        push Not at hodd
        refine classify_c53_from_kid hH 3 sid hsid_mem fun ab => ?_
        rw [k53Mem_3]
        dsimp only [elem53B]
        constructor
        · intro hmem
          have hne := hmixed ⟨ab.1 / 6, by omega⟩ ⟨ab.1 % 6, by omega⟩ hmem
          dsimp only at hne
          by_cases h1 : ab.1 / 6 < 3
          · exact ⟨h1, by omega⟩
          · exfalso
            have h2 : 3 ≤ ab.1 % 6 := by omega
            have hlt := hodd ⟨ab.1 / 6, by omega⟩ ⟨ab.1 % 6, by omega⟩ hmem (by dsimp; omega)
            dsimp only at hlt; omega
        · rintro ⟨h1, h2⟩
          rw [c53_c3x3_mul ⟨ab.1 / 6, by omega⟩ ⟨ab.1 % 6, by omega⟩ h1 h2]
          exact H.mul_mem (H.pow_mem h10 _) (H.pow_mem h01 _)
  · -- `¬ (C_3 × C_3 ≤ H)`: `K` has `elem53 1 1 false` or `elem53 1 2 false` (exclusively!)
    have hnot10 : elem53 1 0 false ∉ H := fun h10 => hc3x3 ⟨h10, h10_to_01 h10⟩
    have hnot01 : elem53 0 1 false ∉ H := fun h01 => hc3x3 ⟨h01_to_10 h01, h01⟩
    have hnot20 : elem53 2 0 false ∉ H := fun h20 => hnot10 (c53_pows_basic.2.1 ▸ H.pow_mem h20 2)
    have hnot02 : elem53 0 2 false ∉ H := fun h02 => hnot01 (c53_pows_basic.2.2.2.1 ▸ H.pow_mem h02 2)
    have hnot_both : ¬ (elem53 1 1 false ∈ H ∧ elem53 1 2 false ∈ H) := fun ⟨h11, h12⟩ =>
      hnot20 (c53_pows_basic.2.2.2.2.2.2.2.2.1 ▸ H.mul_mem h11 h12)
    have h11_or_12 : elem53 1 1 false ∈ H ∨ elem53 1 2 false ∈ H := by
      rcases ha0b0 with ⟨ha3, hb3, hne⟩
      interval_cases ha : a0.1 <;> interval_cases hb : b0.1
      · exfalso; rcases hne with h | h <;> exact h (Fin.ext (by omega))
      · exfalso; have : a0 = 0 := Fin.ext ha; have : b0 = 1 := Fin.ext hb; subst this; exact hnot01 (by simpa [‹a0 = 0›] using hk0_H)
      · exfalso; have : a0 = 0 := Fin.ext ha; have : b0 = 2 := Fin.ext hb; subst this; exact hnot02 (by simpa [‹a0 = 0›] using hk0_H)
      · exfalso; have : a0 = 1 := Fin.ext ha; have : b0 = 0 := Fin.ext hb; subst this; exact hnot10 (by simpa [‹a0 = 1›] using hk0_H)
      · left; have : a0 = 1 := Fin.ext ha; have : b0 = 1 := Fin.ext hb; subst this; simpa [‹a0 = 1›] using hk0_H
      · right; have : a0 = 1 := Fin.ext ha; have : b0 = 2 := Fin.ext hb; subst this; simpa [‹a0 = 1›] using hk0_H
      · exfalso; have : a0 = 2 := Fin.ext ha; have : b0 = 0 := Fin.ext hb; subst this; exact hnot20 (by simpa [‹a0 = 2›] using hk0_H)
      · right; have h21 : elem53 2 1 false ∈ H := by
          have : a0 = 2 := Fin.ext ha; have : b0 = 1 := Fin.ext hb; subst this; simpa [‹a0 = 2›] using hk0_H
        exact c53_pows_basic.2.2.2.2.2.2.2.1 ▸ H.pow_mem h21 2
      · left; have h22 : elem53 2 2 false ∈ H := by
          have : a0 = 2 := Fin.ext ha; have : b0 = 2 := Fin.ext hb; subst this; simpa [‹a0 = 2›] using hk0_H
        exact c53_pows_basic.2.2.2.2.2.1 ▸ H.pow_mem h22 2
    have hno_mixed : ∀ a b : Fin 6, elem53 a b false ∈ H → ((a.1 < 3) ↔ (b.1 < 3)) := by
      intro a b hab
      by_contra hne
      have hne' : (a.1 < 3) ≠ (b.1 < 3) := fun h => hne (iff_of_eq h)
      have hc := c53_odd_even_conj a b hne'
      rcases h11_or_12 with h11 | h12
      · have hconj : elem53 a b false * elem53 1 1 false * (elem53 a b false)⁻¹ ∈ H :=
          H.mul_mem (H.mul_mem hab h11) (H.inv_mem hab)
        rcases hc.1 with heq | heq
        · exact hnot_both ⟨h11, heq ▸ hconj⟩
        · have h21 : elem53 2 1 false ∈ H := heq ▸ hconj
          exact hnot_both ⟨h11, c53_pows_basic.2.2.2.2.2.2.2.1 ▸ H.pow_mem h21 2⟩
      · have hconj : elem53 a b false * elem53 1 2 false * (elem53 a b false)⁻¹ ∈ H :=
          H.mul_mem (H.mul_mem hab h12) (H.inv_mem hab)
        rcases hc.2 with heq | heq
        · exact hnot_both ⟨heq ▸ hconj, h12⟩
        · have h22 : elem53 2 2 false ∈ H := heq ▸ hconj
          exact hnot_both ⟨c53_pows_basic.2.2.2.2.2.1 ▸ H.pow_mem h22 2, h12⟩
    by_cases hodd : ∃ ao bo : Fin 6, elem53 ao bo false ∈ H ∧ 3 ≤ ao.1 ∧ 3 ≤ bo.1
    · -- `K` is conjugate inside `tcC53` to `S_3^diag` (`kid = 2`) via `τ = elem53 0 (c53NormT d ao bo) false`!
      rcases hodd with ⟨ao, bo, haoH, hao3, hbo3⟩
      let d : Fin 2 := if elem53 1 1 false ∈ H then 0 else 1
      let t : Fin 6 := c53NormT d ao bo
      let τ : Equiv.Perm (Fin 6) := elem53 0 t false
      let H' : Subgroup (Equiv.Perm (Fin 6)) := conjSubgroup τ H
      have hτ_mem : τ ∈ tcC53 := (mem_canonC53_iff _).mpr (by
        exact c53_pres_0t t)
      have hH'_le : H' ≤ tcC53 := by
        intro x hx; rcases (mem_conjSubgroup_iff' τ H x).mp hx with ⟨σ, hσ, rfl⟩
        exact tcC53.mul_mem (tcC53.mul_mem hτ_mem (hH hσ)) (tcC53.inv_mem hτ_mem)
      have hnorm := c53NormT_ok d ao bo hao3 hbo3
      have h11' : elem53 1 1 false ∈ H' := by
        rw [mem_conjSubgroup_iff']
        by_cases h11 : elem53 1 1 false ∈ H
        · have hd : d = 0 := if_pos h11
          have h1 : τ * elem53 1 1 false * τ⁻¹ = elem53 1 1 false := by simpa [τ, t, hd] using hnorm.1
          exact ⟨elem53 1 1 false, h11, h1⟩
        · have h12 : elem53 1 2 false ∈ H := h11_or_12.resolve_left h11
          have hd : d = 1 := if_neg h11
          have h1 : τ * elem53 1 2 false * τ⁻¹ = elem53 1 1 false := by simpa [τ, t, hd] using hnorm.1
          exact ⟨elem53 1 2 false, h12, h1⟩
      have h33' : elem53 3 3 false ∈ H' := by
        have hkk : elem53 3 3 false ∈ H' ∨ elem53 4 4 false ∈ H' ∨ elem53 5 5 false ∈ H' := by
          rcases hnorm.2 with h3 | h4 | h5
          · exact Or.inl ((mem_conjSubgroup_iff' τ H _).mpr ⟨elem53 ao bo false, haoH, h3⟩)
          · exact Or.inr (Or.inl ((mem_conjSubgroup_iff' τ H _).mpr ⟨elem53 ao bo false, haoH, h4⟩))
          · exact Or.inr (Or.inr ((mem_conjSubgroup_iff' τ H _).mpr ⟨elem53 ao bo false, haoH, h5⟩))
        rcases hkk with h3 | h4 | h5
        · exact h3
        · rcases c53_s3diag_gen 4 (by norm_num) with he | he <;>
          · rw [he]; exact H'.mul_mem h4 (H'.pow_mem h11' _)
        · rcases c53_s3diag_gen 5 (by norm_num) with he | he <;>
          · rw [he]; exact H'.mul_mem h5 (H'.pow_mem h11' _)
      have hnot01' : elem53 0 1 false ∉ H' := by
        intro hmem; rcases (mem_conjSubgroup_iff' τ H _).mp hmem with ⟨σ, hσ, hconj⟩
        have hσeq : σ = τ⁻¹ * elem53 0 1 false * τ := by rw [← hconj]; group
        rcases (c53_norm_conj_c3 t).2 with he | he
        · exact hnot01 (he ▸ hσeq ▸ hσ)
        · exact hnot02 (he ▸ hσeq ▸ hσ)
      have hnot02' : elem53 0 2 false ∉ H' := fun h02 =>
        hnot01' (c53_pows_basic.2.2.2.1 ▸ H'.pow_mem h02 2)
      have hnot10' : elem53 1 0 false ∉ H' := by
        intro hmem; rcases (mem_conjSubgroup_iff' τ H _).mp hmem with ⟨σ, hσ, hconj⟩
        have hσeq : σ = τ⁻¹ * elem53 1 0 false * τ := by rw [← hconj]; group
        exact hnot10 ((c53_norm_conj_c3 t).1 ▸ hσeq ▸ hσ)
      have hnot20' : elem53 2 0 false ∉ H' := fun h20 =>
        hnot10' (c53_pows_basic.2.1 ▸ H'.pow_mem h20 2)
      -- Get swap element `s' ∈ H'`
      have hs'_mem : τ * elem53 sa sb true * τ⁻¹ ∈ H' := (mem_conjSubgroup_iff' τ H _).mpr ⟨elem53 sa sb true, hsH, rfl⟩
      obtain ⟨sa', sb', sw', hs'_eq⟩ := elem53_surj ((mem_canonC53_iff _).mp (hH'_le hs'_mem))
      have hsw' : sw' = true := by
        cases sw'
        · exfalso
          have h1 := c53_conj_0t_S_notB33 t sa sb
          rw [show elem53 0 t false = τ from rfl, hs'_eq, elem53_B_isB33] at h1
          exact Bool.noConfusion h1
        · rfl
      subst hsw'
      let sid' : Fin 36 := ⟨6 * sa'.1 + sb'.1, by omega⟩
      have hsid'_mem : elem53S sid' ∈ H' := by
        have : elem53S sid' = elem53 sa' sb' true := by simp only [elem53S, sid']; congr 1 <;> (ext; dsimp; omega)
        rwa [this, ← hs'_eq]
      have hnot0r' : ∀ r : Fin 6, r.1 = 1 ∨ r.1 = 2 → elem53 0 r false ∉ H' := fun r hr => by
        rcases hr with h1 | h2
        · have : r = 1 := Fin.ext h1; rwa [this]
        · have : r = 2 := Fin.ext h2; rwa [this]
      have hK' : ∀ ab : Fin 36, elem53B ab ∈ H' ↔ k53Mem 2 ab = true := by
        intro ab
        rw [k53Mem_2]
        dsimp only [elem53B]
        constructor
        · intro hmem
          by_contra hne
          let a : Fin 6 := ⟨ab.1 / 6, by omega⟩
          let b : Fin 6 := ⟨ab.1 % 6, by omega⟩
          have hab_ne : a ≠ b := fun h => hne (congrArg Fin.val h)
          have hsame : (a.1 < 3) ↔ (b.1 < 3) := by
            rcases (mem_conjSubgroup_iff' τ H _).mp hmem with ⟨σ, hσ, hconj⟩
            obtain ⟨a', b', swσ, rfl⟩ := elem53_surj ((mem_canonC53_iff _).mp (hH hσ))
            have hswσ : swσ = false := by
              cases swσ; rfl
              exfalso
              have h1 := c53_conj_0t_S_notB33 t a' b'
              rw [show elem53 0 t false = τ from rfl, hconj, elem53_B_isB33] at h1; exact Bool.noConfusion h1
            subst hswσ
            exact (c53_conj_0t_pres_parity t a' b' a b hconj).mp (hno_mixed a' b' hσ)
          by_cases ha3 : a.1 < 3
          · have hb3 : b.1 < 3 := hsame.mp ha3
            have hprod := (c53_s3diag_mem_eq a b hab_ne).1 ⟨ha3, hb3⟩
            have h0m : elem53 0 ⟨(b.1 + 3 - a.1) % 3, by omega⟩ false ∈ H' :=
              hprod ▸ H'.mul_mem hmem (H'.pow_mem h11' _)
            exact hnot0r' ⟨(b.1 + 3 - a.1) % 3, by omega⟩ (by dsimp; omega) h0m
          · have ha_ge : 3 ≤ a.1 := by omega
            have ha_lt : a.1 < 6 := a.2
            have hb3 : 3 ≤ b.1 := by have := mt hsame.mpr ha3; omega
            have hb_lt : b.1 < 6 := b.2
            have hab_ne_v : a.1 ≠ b.1 := hne
            have hprod := (c53_s3diag_mem_eq a b hab_ne).2 ⟨ha_ge, hb3⟩
            have hmem2 : elem53 a b false * elem53 3 3 false ∈ H' := H'.mul_mem hmem h33'
            rcases hprod with he | he
            · rw [he] at hmem2
              let a1 : Fin 6 := ⟨(a.1 - 3) % 3, by omega⟩
              let b1 : Fin 6 := ⟨(b.1 - 3) % 3, by omega⟩
              have hne2 : a1 ≠ b1 := fun h => hab_ne_v (by have := congrArg Fin.val h; dsimp [a1, b1] at this; omega)
              have hprod2 := (c53_s3diag_mem_eq a1 b1 hne2).1 ⟨by dsimp [a1]; omega, by dsimp [b1]; omega⟩
              have h0m : elem53 0 ⟨(b1.1 + 3 - a1.1) % 3, by omega⟩ false ∈ H' :=
                hprod2 ▸ H'.mul_mem hmem2 (H'.pow_mem h11' _)
              exact hnot0r' ⟨(b1.1 + 3 - a1.1) % 3, by omega⟩ (by dsimp [a1, b1]; omega) h0m
            · rw [he] at hmem2
              let a1 : Fin 6 := ⟨(6 - a.1) % 3, by omega⟩
              let b1 : Fin 6 := ⟨(6 - b.1) % 3, by omega⟩
              have hne2 : a1 ≠ b1 := fun h => hab_ne_v (by have := congrArg Fin.val h; dsimp [a1, b1] at this; omega)
              have hprod2 := (c53_s3diag_mem_eq a1 b1 hne2).1 ⟨by dsimp [a1]; omega, by dsimp [b1]; omega⟩
              have h0m : elem53 0 ⟨(b1.1 + 3 - a1.1) % 3, by omega⟩ false ∈ H' :=
                hprod2 ▸ H'.mul_mem hmem2 (H'.pow_mem h11' _)
              exact hnot0r' ⟨(b1.1 + 3 - a1.1) % 3, by omega⟩ (by dsimp [a1, b1]; omega) h0m
        · intro heq
          have hab_eq : (⟨ab.1 / 6, by omega⟩ : Fin 6) = ⟨ab.1 % 6, by omega⟩ := Fin.ext heq
          rw [← hab_eq, c53_diag_decomp]
          split_ifs
          · exact H'.pow_mem h11' _
          · exact H'.mul_mem h33' (H'.pow_mem h11' _)
      obtain ⟨i, π, hπ⟩ := classify_c53_from_kid hH'_le 2 sid' hsid'_mem hK'
      exact ⟨i, π * τ, by rw [← conjSubgroup_conjSubgroup]; exact hπ⟩
    · -- No odd-odd element: `K` is `C_3^diag+` (`kid = 0`) or `C_3^diag-` (`kid = 1`)!
      push Not at hodd
      have hall_lt3 : ∀ a b : Fin 6, elem53 a b false ∈ H → a.1 < 3 ∧ b.1 < 3 := by
        intro a b hab
        have hsame := hno_mixed a b hab
        by_cases ha : a.1 < 3
        · exact ⟨ha, hsame.mp ha⟩
        · exfalso
          have hb : 3 ≤ b.1 := by have := mt hsame.mpr ha; omega
          have := hodd a b hab (by omega); omega
      have hnot0r : ∀ r : Fin 6, r.1 = 1 ∨ r.1 = 2 → elem53 0 r false ∉ H := fun r hr => by
        rcases hr with h1 | h2
        · have : r = 1 := Fin.ext h1; rwa [this]
        · have : r = 2 := Fin.ext h2; rwa [this]
      rcases h11_or_12 with h11 | h12
      · refine classify_c53_from_kid hH 0 sid hsid_mem fun ab => ?_
        rw [k53Mem_0]
        dsimp only [elem53B]
        constructor
        · intro hmem
          rcases hall_lt3 ⟨ab.1 / 6, by omega⟩ ⟨ab.1 % 6, by omega⟩ hmem with ⟨ha3, hb3⟩
          dsimp only at ha3 hb3
          refine ⟨ha3, ?_⟩
          by_contra hne
          have h1 := (c53_s3diag_mem_eq ⟨ab.1 / 6, by omega⟩ ⟨ab.1 % 6, by omega⟩
            (fun h => hne (congrArg Fin.val h))).1 ⟨ha3, hb3⟩
          have h0m : elem53 0 ⟨(ab.1 % 6 + 3 - ab.1 / 6) % 3, by omega⟩ false ∈ H :=
            h1 ▸ H.mul_mem hmem (H.pow_mem h11 _)
          exact hnot0r ⟨(ab.1 % 6 + 3 - ab.1 / 6) % 3, by omega⟩ (by dsimp; omega) h0m
        · rintro ⟨ha3, heq⟩
          have hab_eq : (⟨ab.1 / 6, by omega⟩ : Fin 6) = ⟨ab.1 % 6, by omega⟩ := Fin.ext heq
          rw [← hab_eq]
          rw [c53_diag_lt3 ⟨ab.1 / 6, by omega⟩ ha3]; exact H.pow_mem h11 _
      · refine classify_c53_from_kid hH 1 sid hsid_mem fun ab => ?_
        rw [k53Mem_1]
        dsimp only [elem53B]
        constructor
        · intro hmem
          rcases hall_lt3 ⟨ab.1 / 6, by omega⟩ ⟨ab.1 % 6, by omega⟩ hmem with ⟨ha3, hb3⟩
          dsimp only at ha3 hb3
          have hcheck : ∀ a b : Fin 6, a.1 < 3 → b.1 < 3 → elem53 a b false ∈ H →
              (a.1 = 0 ∧ b.1 = 0) ∨ (a.1 = 1 ∧ b.1 = 2) ∨ (a.1 = 2 ∧ b.1 = 1) := by
            intro a b ha hb hmb
            fin_cases a <;> fin_cases b <;> dsimp only at ha hb <;> try omega
            · left; exact ⟨rfl, rfl⟩
            · exact absurd hmb hnot01
            · exact absurd hmb hnot02
            · exact absurd hmb hnot10
            · exact absurd ⟨hmb, h12⟩ hnot_both
            · right; left; exact ⟨rfl, rfl⟩
            · exact absurd hmb hnot20
            · right; right; exact ⟨rfl, rfl⟩
            · exact absurd ⟨c53_pows_basic.2.2.2.2.2.1 ▸ H.pow_mem hmb 2, h12⟩ hnot_both
          exact hcheck ⟨ab.1 / 6, by omega⟩ ⟨ab.1 % 6, by omega⟩ ha3 hb3 hmem
        · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩)
          · have h1 : (⟨ab.1 / 6, by omega⟩ : Fin 6) = 0 := Fin.ext ha
            have h2 : (⟨ab.1 % 6, by omega⟩ : Fin 6) = 0 := Fin.ext hb
            rw [h1, h2, c53_pows_basic.2.2.2.2.2.2.2.2.2]; exact H.one_mem
          · have h1 : (⟨ab.1 / 6, by omega⟩ : Fin 6) = 1 := Fin.ext ha
            have h2 : (⟨ab.1 % 6, by omega⟩ : Fin 6) = 2 := Fin.ext hb
            rw [h1, h2]; exact h12
          · have h1 : (⟨ab.1 / 6, by omega⟩ : Fin 6) = 2 := Fin.ext ha
            have h2 : (⟨ab.1 % 6, by omega⟩ : Fin 6) = 1 := Fin.ext hb
            rw [h1, h2]; exact c53_pows_basic.2.2.2.2.2.2.1 ▸ H.pow_mem h12 2

private lemma classify_of_block3 {H : Subgroup (Equiv.Perm (Fin 6))}
    (htrans : IsTransitive6 H) {B : Finset (Fin 6)} (hB : IsBlock6 H B) (hcard : B.card = 3) :
    ∃ (i : Fin 16) (π : Equiv.Perm (Fin 6)), conjSubgroup π H = canonTransGroup i := by
  let S0 : Finset (Fin 6) := Finset.univ.filter fun x => inB0_53 x = true
  have hS0 : S0.card = 3 := by convert c53_S0_card
  have hBc : Bᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hcard]
  have hS0c : S0ᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hS0]
  let e1 : {x : Fin 6 // x ∈ B} ≃ {x : Fin 6 // x ∈ S0} :=
    Fintype.equivOfCardEq (by simp [hcard, hS0])
  let e2 : {x : Fin 6 // x ∈ Bᶜ} ≃ {x : Fin 6 // x ∈ S0ᶜ} :=
    Fintype.equivOfCardEq (by simp [hcard, hS0])
  let splitB : Fin 6 ≃ {x : Fin 6 // x ∈ B} ⊕ {x : Fin 6 // x ∈ Bᶜ} :=
    { toFun := fun x => if hx : x ∈ B then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      invFun := fun s => Sum.elim Subtype.val Subtype.val s
      left_inv := fun x => by by_cases hx : x ∈ B <;> simp [hx]
      right_inv := fun s => by
        rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
        · simp [hx]
        · have : x ∉ B := Finset.mem_compl.mp hx; simp [this] }
  let splitS : Fin 6 ≃ {x : Fin 6 // x ∈ S0} ⊕ {x : Fin 6 // x ∈ S0ᶜ} :=
    { toFun := fun x => if hx : x ∈ S0 then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      invFun := fun s => Sum.elim Subtype.val Subtype.val s
      left_inv := fun x => by by_cases hx : x ∈ S0 <;> simp [hx]
      right_inv := fun s => by
        rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
        · simp [hx]
        · have : x ∉ S0 := Finset.mem_compl.mp hx; simp [this] }
  let π : Equiv.Perm (Fin 6) := splitB.trans ((Equiv.sumCongr e1 e2).trans splitS.symm)
  have hπB : ∀ x : Fin 6, inB0_53 (π x) = true ↔ x ∈ B := by
    intro x
    by_cases hx : x ∈ B
    · have hm : π x ∈ S0 := by
        change splitS.symm ((Equiv.sumCongr e1 e2) (splitB x)) ∈ S0
        simp only [splitB, Equiv.coe_fn_mk, hx, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl,
          splitS, Equiv.coe_fn_symm_mk, Sum.elim_inl]
        exact (e1 ⟨x, hx⟩).2
      simp [(Finset.mem_filter.mp hm).2, hx]
    · have hm : π x ∈ S0ᶜ := by
        change splitS.symm ((Equiv.sumCongr e1 e2) (splitB x)) ∈ S0ᶜ
        simp only [splitB, Equiv.coe_fn_mk, hx, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr,
          splitS, Equiv.coe_fn_symm_mk, Sum.elim_inr]
        exact (e2 ⟨x, Finset.mem_compl.mpr hx⟩).2
      have hnot : π x ∉ S0 := Finset.mem_compl.mp hm
      have hf : inB0_53 (π x) ≠ true := fun ht => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      simp [hf, hx]
  have hle : conjSubgroup π H ≤ tcC53 := by
    intro τ hτ; rcases (mem_conjSubgroup_iff' π H τ).mp hτ with ⟨σ, hσ, rfl⟩
    rw [mem_canonC53_iff, pres53_iff]
    rcases hB.2 σ hσ with heq | hdis
    · left; intro y hy
      have hxB : π⁻¹ y ∈ B := (hπB (π⁻¹ y)).mp (by simpa using hy)
      have hσxB : σ (π⁻¹ y) ∈ B := by rw [← heq]; exact Finset.mem_image_of_mem σ hxB
      exact (hπB (σ (π⁻¹ y))).mpr hσxB
    · right; intro y hy
      have hxB : π⁻¹ y ∈ B := (hπB (π⁻¹ y)).mp (by simpa using hy)
      have hσx_notB : σ (π⁻¹ y) ∉ B :=
        Finset.disjoint_left.mp hdis (Finset.mem_image_of_mem σ hxB)
      have hf : inB0_53 (π (σ (π⁻¹ y))) ≠ true := fun ht => hσx_notB ((hπB _).mp ht)
      exact Bool.eq_false_iff.mpr hf
  obtain ⟨i, π₂, hπ₂⟩ := classify_le_canonC53 (htrans.conjSubgroup π) hle
  exact ⟨i, π₂ * π, by rw [← conjSubgroup_conjSubgroup]; exact hπ₂⟩

/-! ## 4. Case 2: Block of Size 2 (`tcC51 = C_2 ≀ S_3`) -/

private lemma pres51_iff (σ : Equiv.Perm (Fin 6)) :
    pres51 σ = true ↔ ∀ x y : Fin 6, blkId51 x = blkId51 y → blkId51 (σ x) = blkId51 (σ y) := by
  simp only [pres51, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨h01, h24⟩, h35⟩ x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [blkId51]
  · intro h
    exact ⟨⟨h 0 1 c51_blkId_pairs.1, h 2 4 c51_blkId_pairs.2.1⟩, h 3 5 c51_blkId_pairs.2.2⟩

private lemma elem51_surj {σ : Equiv.Perm (Fin 6)} (hp : pres51 σ = true) :
    ∃ (v : Fin 8) (s : Fin 6), σ = elem51 v s := by
  have hblk := (pres51_iff σ).mp hp
  have hfs_inj : Function.Injective (fun i : Fin 3 => blkId51 (σ (blk51 i 0))) := by
    intro i j hij
    by_contra hne
    -- All 3 images of `{blk51 i 0, blk51 i 1, blk51 j 0}` lie in the same 2-element block — impossible!
    have h1 : blkId51 (σ (blk51 i 1)) = blkId51 (σ (blk51 i 0)) := hblk _ _ (by simp [c51_blk_id])
    let T := Finset.univ.filter fun x : Fin 6 => blkId51 x = blkId51 (σ (blk51 i 0))
    have hTcard : T.card = 2 := by
      convert c51_blk_card (blkId51 (σ (blk51 i 0)))
    have h3 : ({σ (blk51 i 0), σ (blk51 i 1), σ (blk51 j 0)} : Finset (Fin 6)) ⊆ T := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩
    have hne1 : σ (blk51 i 0) ≠ σ (blk51 i 1) := fun h => by
      have := congrArg blkPos51 (σ.injective h); simp [c51_blk_id] at this
    have hne2 : σ (blk51 i 0) ≠ σ (blk51 j 0) := fun h => by
      have := congrArg blkId51 (σ.injective h); simp [c51_blk_id] at this; exact hne this
    have hne3 : σ (blk51 i 1) ≠ σ (blk51 j 0) := fun h => by
      have := congrArg blkId51 (σ.injective h); simp [c51_blk_id] at this; exact hne this
    have hc3 : ({σ (blk51 i 0), σ (blk51 i 1), σ (blk51 j 0)} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne3]
      simp [hne1, hne2]
    have hle := Finset.card_le_card h3
    omega
  let τ : Equiv.Perm (Fin 3) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hfs_inj)
  let s : Fin 6 := s3I τ
  let b0 : Fin 2 := blkPos51 (σ (blk51 (τ⁻¹ 0) 0))
  let b1 : Fin 2 := blkPos51 (σ (blk51 (τ⁻¹ 1) 0))
  let b2 : Fin 2 := blkPos51 (σ (blk51 (τ⁻¹ 2) 0))
  let v : Fin 8 := ⟨b0.1 + 2 * b1.1 + 4 * b2.1, by omega⟩
  refine ⟨v, s, ?_⟩
  apply Equiv.ext; intro x
  change σ x = elem51Fun v s x
  unfold elem51Fun
  rw [s3I_right]
  have hbit_eq : ∀ bj : Fin 3, bitAt v bj = blkPos51 (σ (blk51 (τ⁻¹ bj) 0)) := fun bj => by
    rw [bitAt_mk b0 b1 b2 bj]
    fin_cases bj <;> rfl
  have hbi : blkId51 (σ x) = τ (blkId51 x) := by
    have hx := hblk x (blk51 (blkId51 x) 0) (by simp [c51_blk_id])
    exact hx
  have hpos : blkPos51 (σ x) = blkPos51 x + blkPos51 (σ (blk51 (blkId51 x) 0)) := by
    have hrec := c51_blk_recon x
    by_cases hp0 : blkPos51 x = 0
    · rw [hp0, zero_add]; congr 2; rw [← hp0, hrec]
    · have hp1 : blkPos51 x = 1 := by omega
      have hne_σ : σ (blk51 (blkId51 x) 0) ≠ σ x := fun h => by
        have := congrArg blkPos51 (σ.injective h); rw [(c51_blk_id _ _).2, hp1] at this; norm_num at this
      have hne_pos : blkPos51 (σ (blk51 (blkId51 x) 0)) ≠ blkPos51 (σ x) := fun h => by
        apply hne_σ
        rw [← c51_blk_recon (σ (blk51 (blkId51 x) 0)), ← c51_blk_recon (σ x), h, ← hblk x (blk51 (blkId51 x) 0) (by simp [c51_blk_id])]
      rw [hp1]
      exact c51_fin2_ne _ _ hne_pos
  dsimp only; rw [hbit_eq, Equiv.Perm.inv_def, Equiv.symm_apply_apply, ← hpos, ← hbi, c51_blk_recon]

private lemma mem_canonC51_iff (σ : Equiv.Perm (Fin 6)) :
    σ ∈ tcC51 ↔ pres51 σ = true := by
  constructor
  · intro hσ
    refine Subgroup.closure_induction (p := fun x _ => pres51 x = true)
      (mem := fun g hg => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl
        · exact c51_g7_g320_pres.1
        · exact c51_g7_g320_pres.2)
      (one := c51_pres_one)
      (mul := fun x y _ _ hx hy => by
        rw [pres51_iff] at hx hy ⊢
        intro a b hab; exact hx _ _ (hy a b hab))
      (inv := fun x _ hx => by
        obtain ⟨v, s, rfl⟩ := elem51_surj hx
        obtain ⟨v', hv'⟩ := elem51_inv v s
        rw [hv', pres51_iff]
        intro a b hab
        rw [c51_elem_blkId, c51_elem_blkId, hab])
      hσ
  · intro hp
    obtain ⟨v, s, rfl⟩ := elem51_surj hp
    rw [c51_elem_word_ok]
    have hg7 : g7 ∈ tcC51 := Subgroup.subset_closure (by simp)
    have hg320 : g320 ∈ tcC51 := Subgroup.subset_closure (by simp)
    have hv1 : elem51 1 0 ∈ tcC51 := c51_b_gens_words.1 ▸ evalWord_mem _ hg7 hg320 _
    have hv2 : elem51 2 0 ∈ tcC51 := c51_b_gens_words.2.1 ▸ evalWord_mem _ hg7 hg320 _
    have hv4 : elem51 4 0 ∈ tcC51 := c51_b_gens_words.2.2.1 ▸ evalWord_mem _ hg7 hg320 _
    have hs1 : elem51 0 1 ∈ tcC51 := c51_b_gens_words.2.2.2.1 ▸ evalWord_mem _ hg7 hg320 _
    have hs3 : elem51 0 3 ∈ tcC51 := c51_b_gens_words.2.2.2.2 ▸ evalWord_mem _ hg7 hg320 _
    refine tcC51.mul_mem (tcC51.mul_mem (tcC51.mul_mem ?_ ?_) ?_) ?_
    · split_ifs; exact hv1; exact tcC51.one_mem
    · split_ifs; exact hv2; exact tcC51.one_mem
    · split_ifs; exact hv4; exact tcC51.one_mem
    · split_ifs
      · exact tcC51.pow_mem hs1 _
      · exact tcC51.mul_mem hs3 (tcC51.pow_mem hs1 _)

private lemma classify_le_canonC51 {H : Subgroup (Equiv.Perm (Fin 6))}
    (htrans : IsTransitive6 H) (hH : H ≤ tcC51) :
    ∃ (i : Fin 16) (π : Equiv.Perm (Fin 6)), conjSubgroup π H = canonTransGroup i := by
  -- Step 1: Produce `g3 = elem51 v3 1 ∈ H` (block 3-cycle)
  have hex_v3 : ∃ v3 : Fin 8, elem51 v3 1 ∈ H := by
    obtain ⟨h1, hh1, h102⟩ := htrans 0 2
    obtain ⟨h2, hh2, h203⟩ := htrans 0 3
    obtain ⟨v1, s1, rfl⟩ := elem51_surj ((mem_canonC51_iff _).mp (hH hh1))
    obtain ⟨v2, s2, rfl⟩ := elem51_surj ((mem_canonC51_iff _).mp (hH hh2))
    have hs1 : s3E s1 0 = 1 := by
      have := c51_elem_blkId v1 s1 0; rw [h102] at this; exact this.symm
    have hs2 : s3E s2 0 = 2 := by
      have := c51_elem_blkId v2 s2 0; rw [h203] at this; exact this.symm
    rcases c51_s3_zero_eq.1 s1 hs1 with rfl | rfl
    · exact ⟨v1, hh1⟩
    · rcases c51_s3_zero_eq.2.1 s2 hs2 with rfl | rfl
      · obtain ⟨v2', hv2'⟩ := elem51_inv v2 2
        rw [c51_s3_zero_eq.2.2.2] at hv2'
        exact ⟨v2', hv2' ▸ H.inv_mem hh2⟩
      · obtain ⟨v3, hv3⟩ := elem51_mul v2 v1 4 5
        rw [c51_s3_zero_eq.2.2.1] at hv3
        exact ⟨v3, hv3 ▸ H.mul_mem hh2 hh1⟩
  rcases hex_v3 with ⟨v3, hv3H⟩
  -- Step 2: Classify `K = {v : Fin 8 | elem51 v 0 ∈ H}` into `kid : Fin 4`
  have hrot : ∀ v : Fin 8, elem51 v 0 ∈ H →
      elem51 ⟨((v.1 % 2) * 2 + ((v.1 / 2) % 2) * 4 + (v.1 / 4)) % 8, by omega⟩ 0 ∈ H := fun v hv => by
    rw [← elem51_conj_g3 v3 v]
    exact H.mul_mem (H.mul_mem hv3H hv) (H.inv_mem hv3H)
  have hxor : ∀ v₁ v₂ : Fin 8, elem51 v₁ 0 ∈ H → elem51 v₂ 0 ∈ H →
      elem51 ⟨(v₁.1 ^^^ v₂.1) % 8, by omega⟩ 0 ∈ H := fun v₁ v₂ h1 h2 => by
    rw [← elem51_V_mul v₁ v₂]; exact H.mul_mem h1 h2
  have h0V : elem51 0 0 ∈ H := c51_elem00.symm ▸ H.one_mem
  have hex_kid : ∃ kid : Fin 4, ∀ v : Fin 8, elem51 v 0 ∈ H ↔ k51Mem kid v = true := by
    by_cases h1 : elem51 1 0 ∈ H ∨ elem51 2 0 ∈ H ∨ elem51 4 0 ∈ H
    · have h1' : elem51 1 0 ∈ H := by
        rcases h1 with h | h | h
        · exact h
        · exact hrot 4 (hrot 2 h)
        · exact hrot 4 h
      have h2' : elem51 2 0 ∈ H := hrot 1 h1'
      have h4' : elem51 4 0 ∈ H := hrot 2 h2'
      refine ⟨3, fun v => ?_⟩
      simp only [k51Mem_3, iff_true]
      fin_cases v
      · exact h0V
      · exact h1'
      · exact h2'
      · exact hxor 1 2 h1' h2'
      · exact h4'
      · exact hxor 1 4 h1' h4'
      · exact hxor 2 4 h2' h4'
      · exact hxor 1 6 h1' (hxor 2 4 h2' h4')
    · push Not at h1
      rcases h1 with ⟨hn1, hn2, hn4⟩
      by_cases h3 : elem51 3 0 ∈ H ∨ elem51 5 0 ∈ H ∨ elem51 6 0 ∈ H
      · have h3' : elem51 3 0 ∈ H := by
          rcases h3 with h | h | h
          · exact h
          · exact hrot 5 h
          · exact hrot 5 (hrot 6 h)
        have h6' : elem51 6 0 ∈ H := hrot 3 h3'
        have h5' : elem51 5 0 ∈ H := hrot 6 h6'
        have hn7 : elem51 7 0 ∉ H := fun h7 => hn4 (hxor 7 3 h7 h3')
        refine ⟨2, fun v => ?_⟩
        rw [k51Mem_2]
        fin_cases v <;> simp [h0V, hn1, hn2, h3', hn4, h5', h6', hn7]
      · push Not at h3
        rcases h3 with ⟨hn3, hn5, hn6⟩
        by_cases h7 : elem51 7 0 ∈ H
        · refine ⟨1, fun v => ?_⟩
          rw [k51Mem_1]
          fin_cases v <;> simp [h0V, hn1, hn2, hn3, hn4, hn5, hn6, h7]
        · refine ⟨0, fun v => ?_⟩
          rw [k51Mem_0]
          fin_cases v <;> simp [h0V, hn1, hn2, hn3, hn4, hn5, hn6, h7]
  rcases hex_kid with ⟨kid, hK⟩
  -- Step 3: Split on whether `H` contains an odd block permutation (`s ≥ 3`)
  by_cases hodd : ∃ (v : Fin 8) (s : Fin 6), 3 ≤ s.1 ∧ elem51 v s ∈ H
  · -- Block quotient is `S_3`: get `g2 = elem51 v2 3 ∈ H`
    rcases hodd with ⟨v, s, hs3, hvsH⟩
    obtain ⟨k, hk⟩ := c51_s3_ge3_to_3 s hs3
    have hex_v2 : ∃ v2 : Fin 8, elem51 v2 3 ∈ H := by
      have hpow : elem51 v3 1 ^ k.1 ∈ H := H.pow_mem hv3H k.1
      obtain ⟨vk, hvk⟩ := c51_gen_cover_c3 v3 ⟨k.1, by omega⟩ (by dsimp; omega)
      have hprod : elem51 v s * elem51 vk ⟨k.1, by omega⟩ ∈ H := hvk ▸ H.mul_mem hvsH hpow
      obtain ⟨v2, hv2⟩ := elem51_mul v vk s ⟨k.1, by omega⟩
      have hs3_eq : s3I (s3E s * s3E ⟨k.1, by omega⟩) = 3 := by
        rw [c51_s3_lt3_pow ⟨k.1, by omega⟩ (by dsimp; omega)]; exact hk
      rw [hs3_eq] at hv2
      exact ⟨v2, hv2 ▸ hprod⟩
    rcases hex_v2 with ⟨v2, hv2H⟩
    by_cases hkid3 : kid = 3
    · -- `K = C_2^3` and quotient `S_3` ⇒ `H = tcC51` (`canonTransGroup 10`)!
      have hallV : ∀ w : Fin 8, elem51 w 0 ∈ H := fun w => (hK w).mpr (by rw [hkid3]; exact k51Mem_3 w)
      have h01 : elem51 0 1 ∈ H := by
        have h := H.mul_mem (hallV v3) hv3H
        rw [c51_V_mul_s] at h; simpa using h
      have h03 : elem51 0 3 ∈ H := by
        have h := H.mul_mem (hallV v2) hv2H
        rw [c51_V_mul_s] at h; simpa using h
      have hHeq : H = tcC51 := by
        refine le_antisymm hH fun σ hσ => ?_
        obtain ⟨w, t, rfl⟩ := elem51_surj ((mem_canonC51_iff _).mp hσ)
        rw [c51_elem_word_ok]
        refine H.mul_mem (H.mul_mem (H.mul_mem ?_ ?_) ?_) ?_
        · split_ifs; exact hallV 1; exact H.one_mem
        · split_ifs; exact hallV 2; exact H.one_mem
        · split_ifs; exact hallV 4; exact H.one_mem
        · split_ifs
          · exact H.pow_mem h01 _
          · exact H.mul_mem h03 (H.pow_mem h01 _)
      exact ⟨10, 1, by rw [conjSubgroup_one, hHeq]; rfl⟩
    · -- `kid < 3`: apply `c51S3_cases_ok`!
      let kid3 : Fin 3 := ⟨kid.1, by omega⟩
      have hkid4 : (⟨kid3.1, by omega⟩ : Fin 4) = kid := Fin.ext rfl
      have hvalid : k51ValidS3Trans kid3 v3 v2 = true := by
        simp only [k51ValidS3Trans, k51ValidC3, hkid4, Bool.and_eq_true, Bool.or_eq_true,
          List.any_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · obtain ⟨w, hw⟩ := c51_rel_V.1 v3
          have hmem : elem51 w 0 ∈ H := hw ▸ H.mul_mem (H.mul_mem hv3H hv3H) hv3H
          exact ⟨w, List.mem_finRange w, (hK w).mp hmem, hw⟩
        · obtain ⟨w, hw⟩ := c51_rel_V.2.1 v2
          have hmem : elem51 w 0 ∈ H := hw ▸ H.mul_mem hv2H hv2H
          exact ⟨w, List.mem_finRange w, (hK w).mp hmem, hw⟩
        · obtain ⟨w, hw⟩ := c51_rel_V.2.2 v3 v2
          have hmem : elem51 w 0 ∈ H :=
            hw ▸ H.mul_mem (H.mul_mem (H.mul_mem hv2H hv3H) (H.inv_mem hv2H)) hv3H
          exact ⟨w, List.mem_finRange w, (hK w).mp hmem, hw⟩
        · by_cases h0 : kid3.1 = 0
          · obtain ⟨h, hhH, hh01⟩ := htrans 0 1
            obtain ⟨vh, sh, rfl⟩ := elem51_surj ((mem_canonC51_iff _).mp (hH hhH))
            -- Every element of `H` with `kid = 0` has the form `(elem51 v3 1)^k` or `(elem51 v3 1)^k * elem51 v2 3`
            have hgen_s := c51_gen_cover_s3_left v3 v2
            obtain ⟨u, hu⟩ := hgen_s sh
            have huH : elem51 u sh ∈ H := by
              rw [← hu]; split_ifs
              · exact H.pow_mem hv3H _
              · exact H.mul_mem (H.pow_mem hv3H _) hv2H
            have hdiff : elem51 vh sh * (elem51 u sh)⁻¹ ∈ H := H.mul_mem hhH (H.inv_mem huH)
            have hdv : ∃ w : Fin 8, elem51 vh sh * (elem51 u sh)⁻¹ = elem51 w 0 := by
              exact c51_same_s_diff vh u sh
            rcases hdv with ⟨w, hw⟩
            have hkw : k51Mem kid w = true := (hK w).mp (hw ▸ hdiff)
            have hw0 : w = 0 := by
              have hkid0 : kid = 0 := Fin.ext h0
              rw [hkid0, k51Mem_0] at hkw; exact hkw
            rw [hw0, c51_elem00] at hw
            have hvu : elem51 vh sh = elem51 u sh := mul_inv_eq_one.mp hw
            rw [hvu, ← hu] at hh01
            by_cases hsh3 : sh.1 < 3
            · rw [if_pos hsh3] at hh01
              interval_cases hsh : sh.1
              · simp at hh01
              · rw [pow_one] at hh01; exact absurd hh01 (c51_c3_not_zero_to_one v3).1
              · rw [sq] at hh01; exact absurd hh01 (c51_c3_not_zero_to_one v3).2
            · rw [if_neg hsh3] at hh01
              have hsh_lt : sh.1 < 6 := sh.2
              interval_cases hsh : sh.1
              · left; left; right; simpa using hh01
              · right; simpa [sq, mul_assoc] using hh01
              · left; right; simpa using hh01
          · left; left; left; exact h0
      have hok := c51S3_cases_ok kid3 v3 v2
      simp only [checkC51S3Case, hvalid, Bool.not_true, Bool.false_or] at hok
      cases hcase : c51S3Case kid3 v3 v2 with
      | none => rw [hcase] at hok; exact Bool.noConfusion hok
      | some p =>
        rcases p with ⟨v30, v20, cc⟩
        rw [hcase] at hok
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hd3, hd2⟩, hcc⟩
        rw [hkid4] at hd3 hd2 hcc
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd3 hd2
        rcases hd3 with ⟨w3, _, hkw3, heq3⟩
        rcases hd2 with ⟨w2, _, hkw2, heq2⟩
        have hv30H : elem51 v30 1 ∈ H := by
          have hm : (elem51 v3 1)⁻¹ * elem51 v30 1 ∈ H := heq3 ▸ (hK w3).mpr hkw3
          have hrec : elem51 v30 1 = elem51 v3 1 * ((elem51 v3 1)⁻¹ * elem51 v30 1) := by group
          exact hrec ▸ H.mul_mem hv3H hm
        have hv20H : elem51 v20 3 ∈ H := by
          have hm : (elem51 v2 3)⁻¹ * elem51 v20 3 ∈ H := heq2 ▸ (hK w2).mpr hkw2
          have hrec : elem51 v20 3 = elem51 v2 3 * ((elem51 v2 3)⁻¹ * elem51 v20 3) := by group
          exact hrec ▸ H.mul_mem hv2H hm
        refine ⟨cc.cls, cc.pi, conjSubgroup_eq_of_checkConjCase H (k51Gens kid ++ [elem51 v30 1, elem51 v20 3]) cc hcc ?_ ?_⟩
        · intro g hg
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with hgk | rfl | rfl
          · have hall := List.all_eq_true.mp (c51_k51Mem_gens_b kid) g hgk
            simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
            rcases hall with ⟨w, _, hkw, rfl⟩
            exact (hK w).mpr hkw
          · exact hv30H
          · exact hv20H
        · intro x hx
          let gs := k51Gens kid ++ [elem51 v30 1, elem51 v20 3]
          let G := Subgroup.closure (gs.toFinset : Set (Equiv.Perm (Fin 6)))
          have hgs_sub : ∀ g ∈ gs, g ∈ G := fun g hg => Subgroup.subset_closure (List.mem_toFinset.mpr hg)
          have hkg_sub : ∀ g ∈ k51Gens kid, g ∈ G := fun g hg => hgs_sub g (List.mem_append_left _ hg)
          have hv30G : elem51 v30 1 ∈ G := hgs_sub _ (List.mem_append_right _ (by simp))
          have hv20G : elem51 v20 3 ∈ G := hgs_sub _ (List.mem_append_right _ (by simp))
          obtain ⟨vx, sx, rfl⟩ := elem51_surj ((mem_canonC51_iff _).mp (hH hx))
          obtain ⟨u, hu⟩ := c51_gen_cover_s3 v30 v20 sx
          have huG : elem51 u sx ∈ G := by
            rw [← hu]; split_ifs
            · exact G.pow_mem hv30G _
            · exact G.mul_mem hv20G (G.pow_mem hv30G _)
          have huH : elem51 u sx ∈ H := by
            rw [← hu]; split_ifs
            · exact H.pow_mem hv30H _
            · exact H.mul_mem hv20H (H.pow_mem hv30H _)
          have hdv : ∃ w : Fin 8, elem51 vx sx * (elem51 u sx)⁻¹ = elem51 w 0 := by
            exact c51_same_s_diff vx u sx
          rcases hdv with ⟨w, hw⟩
          have hkw : k51Mem kid w = true := (hK w).mp (hw ▸ H.mul_mem hx (H.inv_mem huH))
          have hwG : elem51 w 0 ∈ G := by
            rw [← k51ElemWord_ok kid w hkw]
            exact evalIdx_mem G (k51Gens kid) hkg_sub _
          have hrec : elem51 vx sx = elem51 w 0 * elem51 u sx := by rw [← hw]; group
          rw [hrec]; exact G.mul_mem hwG huG
  · -- Block quotient is `C_3`: every `h ∈ H` has `s < 3`, and `kid ≠ 0`
    push Not at hodd
    have hkid_ne0 : kid.1 ≠ 0 := by
      intro h0
      obtain ⟨h, hhH, hh01⟩ := htrans 0 1
      obtain ⟨vh, sh, rfl⟩ := elem51_surj ((mem_canonC51_iff _).mp (hH hhH))
      have hsh3 : sh.1 < 3 := by by_contra hge; exact hodd vh sh (by omega) hhH
      rcases c51_lt3_zero_to_one vh sh hsh3 hh01 with ⟨rfl, hvhne⟩
      have hkw : k51Mem kid vh = true := (hK vh).mp hhH
      have hkid0 : kid = 0 := Fin.ext h0
      rw [hkid0, k51Mem_0] at hkw
      exact hvhne hkw
    have hvalid : k51ValidC3 kid v3 = true := by
      simp only [k51ValidC3, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      obtain ⟨w, hw⟩ := c51_rel_V.1 v3
      have hmem : elem51 w 0 ∈ H := hw ▸ H.mul_mem (H.mul_mem hv3H hv3H) hv3H
      exact ⟨w, List.mem_finRange w, (hK w).mp hmem, hw⟩
    have hok := c51C3_cases_ok kid v3
    have hne0_b : (kid.1 == 0) = false := beq_false_of_ne hkid_ne0
    simp only [checkC51C3Case, hne0_b, hvalid, Bool.not_true, Bool.false_or] at hok
    cases hcase : c51C3Case kid v3 with
    | none => rw [hcase] at hok; exact Bool.noConfusion hok
    | some p =>
      rcases p with ⟨v30, cc⟩
      rw [hcase, Bool.and_eq_true] at hok
      rcases hok with ⟨hd3, hcc⟩
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd3
      rcases hd3 with ⟨w3, _, hkw3, heq3⟩
      have hv30H : elem51 v30 1 ∈ H := by
        have hm : (elem51 v3 1)⁻¹ * elem51 v30 1 ∈ H := heq3 ▸ (hK w3).mpr hkw3
        have hrec : elem51 v30 1 = elem51 v3 1 * ((elem51 v3 1)⁻¹ * elem51 v30 1) := by group
        exact hrec ▸ H.mul_mem hv3H hm
      refine ⟨cc.cls, cc.pi, conjSubgroup_eq_of_checkConjCase H (k51Gens kid ++ [elem51 v30 1]) cc hcc ?_ ?_⟩
      · intro g hg
        rw [List.mem_append, List.mem_singleton] at hg
        rcases hg with hgk | rfl
        · have hall := List.all_eq_true.mp (c51_k51Mem_gens_b kid) g hgk
          simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
          rcases hall with ⟨w, _, hkw, rfl⟩
          exact (hK w).mpr hkw
        · exact hv30H
      · intro x hx
        let gs := k51Gens kid ++ [elem51 v30 1]
        let G := Subgroup.closure (gs.toFinset : Set (Equiv.Perm (Fin 6)))
        have hgs_sub : ∀ g ∈ gs, g ∈ G := fun g hg => Subgroup.subset_closure (List.mem_toFinset.mpr hg)
        have hkg_sub : ∀ g ∈ k51Gens kid, g ∈ G := fun g hg => hgs_sub g (List.mem_append_left _ hg)
        have hv30G : elem51 v30 1 ∈ G := hgs_sub _ (List.mem_append_right _ (List.mem_singleton_self _))
        obtain ⟨vx, sx, rfl⟩ := elem51_surj ((mem_canonC51_iff _).mp (hH hx))
        have hsx3 : sx.1 < 3 := by by_contra hge; exact hodd vx sx (by omega) hx
        obtain ⟨u, hu⟩ := c51_gen_cover_c3 v30 sx hsx3
        have huG : elem51 u sx ∈ G := hu ▸ G.pow_mem hv30G _
        have huH : elem51 u sx ∈ H := hu ▸ H.pow_mem hv30H _
        have hdv : ∃ w : Fin 8, elem51 vx sx * (elem51 u sx)⁻¹ = elem51 w 0 := by
          exact c51_same_s_diff vx u sx
        rcases hdv with ⟨w, hw⟩
        have hkw : k51Mem kid w = true := (hK w).mp (hw ▸ H.mul_mem hx (H.inv_mem huH))
        have hwG : elem51 w 0 ∈ G := by
          rw [← k51ElemWord_ok kid w hkw]
          exact evalIdx_mem G (k51Gens kid) hkg_sub _
        have hrec : elem51 vx sx = elem51 w 0 * elem51 u sx := by rw [← hw]; group
        rw [hrec]; exact G.mul_mem hwG huG

private lemma classify_of_block2 {H : Subgroup (Equiv.Perm (Fin 6))}
    (htrans : IsTransitive6 H) {B : Finset (Fin 6)} (hB : IsBlock6 H B) (hcard : B.card = 2) :
    ∃ (i : Fin 16) (π : Equiv.Perm (Fin 6)), conjSubgroup π H = canonTransGroup i := by
  -- Find 3 disjoint block translates `B0 = B`, `B1`, `B2` covering `Fin 6`
  rcases hB.1 with ⟨b0, hb0⟩
  have hB_lt : B.card < (Finset.univ : Finset (Fin 6)).card := by simp [hcard]
  obtain ⟨x1, hx1⟩ : (Finset.univ \ B).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin, hcard]; norm_num)
  obtain ⟨σ1, hσ1, hσ1_eq⟩ := htrans b0 x1
  let B1 := B.image σ1
  have hB1_card : B1.card = 2 := by rw [Finset.card_image_of_injective _ σ1.injective, hcard]
  have hdis01 : Disjoint B1 B := by
    rcases hB.2 σ1 hσ1 with heq | hdis
    · exfalso; have hx1B1 : x1 ∈ B.image σ1 := Finset.mem_image.mpr ⟨b0, hb0, hσ1_eq⟩
      rw [heq] at hx1B1; exact (Finset.mem_sdiff.mp hx1).2 hx1B1
    · exact hdis
  have hB01_card : (B ∪ B1).card = 4 := by
    rw [Finset.card_union_of_disjoint hdis01.symm, hcard, hB1_card]
  obtain ⟨x2, hx2⟩ : (Finset.univ \ (B ∪ B1)).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hB01_card]; norm_num)
  obtain ⟨σ2, hσ2, hσ2_eq⟩ := htrans b0 x2
  let B2 := B.image σ2
  have hB2_card : B2.card = 2 := by rw [Finset.card_image_of_injective _ σ2.injective, hcard]
  have hdis02 : Disjoint B2 B := by
    rcases hB.2 σ2 hσ2 with heq | hdis
    · exfalso; have hx2B2 : x2 ∈ B.image σ2 := Finset.mem_image.mpr ⟨b0, hb0, hσ2_eq⟩
      rw [heq] at hx2B2; exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_left _ hx2B2)
    · exact hdis
  have hdis12 : Disjoint B2 B1 := by
    rcases hB.2 (σ1⁻¹ * σ2) (H.mul_mem (H.inv_mem hσ1) hσ2) with heq | hdis
    · exfalso
      have hB21 : B2 = B1 := by
        have h1 : (B.image (σ1⁻¹ * σ2)).image σ1 = B.image σ1 := by rw [heq]
        rw [Finset.image_image] at h1
        have hcomp : (⇑σ1 ∘ ⇑(σ1⁻¹ * σ2)) = ⇑σ2 := by funext x; change σ1 (σ1⁻¹ (σ2 x)) = σ2 x; simp
        rwa [hcomp] at h1
      have hx2B2 : x2 ∈ B2 := Finset.mem_image.mpr ⟨b0, hb0, hσ2_eq⟩
      rw [hB21] at hx2B2; exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_right _ hx2B2)
    · rw [Finset.disjoint_left] at hdis ⊢
      intro y hy2 hy1
      rcases Finset.mem_image.mp hy2 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy1 with ⟨b, hb, hab⟩
      have h1 : (σ1⁻¹ * σ2) a ∈ B.image (σ1⁻¹ * σ2) := Finset.mem_image_of_mem _ ha
      have h2 : (σ1⁻¹ * σ2) a ∈ B := by
        have : (σ1⁻¹ * σ2) a = b := by change σ1⁻¹ (σ2 a) = b; rw [← hab]; simp
        rwa [this]
      exact hdis h1 h2
  rcases Finset.card_eq_two.mp hcard with ⟨a0, b0', hab0, hB0eq⟩
  rcases Finset.card_eq_two.mp hB1_card with ⟨a1, b1', hab1, hB1eq⟩
  rcases Finset.card_eq_two.mp hB2_card with ⟨a2, b2', hab2, hB2eq⟩
  let arr : Fin 6 → Fin 6 := ![a0, b0', a1, a2, b1', b2']
  have harr_inj : Function.Injective arr := by
    have ha0B : a0 ∈ B := hB0eq ▸ by simp
    have hb0B : b0' ∈ B := hB0eq ▸ by simp
    have ha1B : a1 ∈ B1 := hB1eq ▸ by simp
    have hb1B : b1' ∈ B1 := hB1eq ▸ by simp
    have ha2B : a2 ∈ B2 := hB2eq ▸ by simp
    have hb2B : b2' ∈ B2 := hB2eq ▸ by simp
    let blkOf : Fin 3 → Finset (Fin 6) := ![B, B1, B2]
    let idxBlk : Fin 6 → Fin 3 := ![0, 0, 1, 2, 1, 2]
    have harr_mem : ∀ i : Fin 6, arr i ∈ blkOf (idxBlk i) := by
      intro i; fin_cases i <;> assumption
    have hblk_dis : ∀ r t : Fin 3, r ≠ t → Disjoint (blkOf r) (blkOf t) := by
      intro r t hrt
      fin_cases r <;> fin_cases t <;> first
        | exact absurd rfl hrt | exact hdis01.symm | exact hdis02.symm
        | exact hdis01 | exact hdis12.symm | exact hdis02 | exact hdis12
    intro i j hij
    by_contra hne
    by_cases hbk : idxBlk i = idxBlk j
    · fin_cases i <;> fin_cases j <;> simp [idxBlk, arr] at hbk hij hne
      · exact hab0 hij
      · exact hab0 hij.symm
      · exact hab1 hij
      · exact hab2 hij
      · exact hab1 hij.symm
      · exact hab2 hij.symm
    · exact Finset.disjoint_left.mp (hblk_dis _ _ hbk) (harr_mem i) (hij ▸ harr_mem j)
  let πinv : Equiv.Perm (Fin 6) := Equiv.ofBijective arr (Finite.injective_iff_bijective.mp harr_inj)
  let π : Equiv.Perm (Fin 6) := πinv⁻¹
  have hπ_img : ∀ (σ : Equiv.Perm (Fin 6)) (hσ : σ ∈ H) (T : Finset (Fin 6)),
      (T = B ∨ T = B1 ∨ T = B2) →
      T.image σ = B ∨ T.image σ = B1 ∨ T.image σ = B2 := by
    intro σ hσ T hT
    have hT_eq : ∃ τ ∈ H, T = B.image τ := by
      rcases hT with rfl | rfl | rfl
      · exact ⟨1, H.one_mem, by simp⟩
      · exact ⟨σ1, hσ1, rfl⟩
      · exact ⟨σ2, hσ2, rfl⟩
    rcases hT_eq with ⟨τ, hτ, rfl⟩
    have himg : (B.image τ).image σ = B.image (σ * τ) := by
      rw [Finset.image_image]; rfl
    rw [himg]
    have hcov : B ∪ B1 ∪ B2 = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      have hdis012 : Disjoint (B ∪ B1) B2 :=
        Finset.disjoint_union_left.mpr ⟨hdis02.symm, hdis12.symm⟩
      rw [Finset.card_union_of_disjoint hdis012, hB01_card, hB2_card]; simp
    have hne : (B.image (σ * τ)).Nonempty := (hB.1).image _
    rcases hne with ⟨y, hy⟩
    have hyU : y ∈ B ∪ B1 ∪ B2 := by rw [hcov]; exact Finset.mem_univ y
    have hcheck : ∀ ρ ∈ H, y ∈ B.image ρ → B.image (σ * τ) = B.image ρ := fun ρ hρ hyρ => by
      rcases hB.2 (ρ⁻¹ * (σ * τ)) (H.mul_mem (H.inv_mem hρ) (H.mul_mem hσ hτ)) with heq | hdis
      · have h1 : (B.image (ρ⁻¹ * (σ * τ))).image ρ = B.image ρ := by rw [heq]
        rw [Finset.image_image] at h1
        have hcomp : (⇑ρ ∘ ⇑(ρ⁻¹ * (σ * τ))) = ⇑(σ * τ) := by funext x; change ρ (ρ⁻¹ ((σ * τ) x)) = (σ * τ) x; simp
        rwa [hcomp] at h1
      · exfalso
        rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hyρ with ⟨b, hb, hab⟩
        have h1 : (ρ⁻¹ * (σ * τ)) a ∈ B.image (ρ⁻¹ * (σ * τ)) := Finset.mem_image_of_mem _ ha
        have h2 : (ρ⁻¹ * (σ * τ)) a ∈ B := by
          have : (ρ⁻¹ * (σ * τ)) a = b := by change ρ⁻¹ ((σ * τ) a) = b; rw [← hab]; simp
          rwa [this]
        exact Finset.disjoint_left.mp hdis h1 h2
    simp only [Finset.mem_union] at hyU
    rcases hyU with (hyB | hyB1) | hyB2
    · left; simpa using hcheck 1 H.one_mem (by simpa using hyB)
    · right; left; exact hcheck σ1 hσ1 hyB1
    · right; right; exact hcheck σ2 hσ2 hyB2
  have hle : conjSubgroup π H ≤ tcC51 := by
    intro τ hτ; rcases (mem_conjSubgroup_iff' π H τ).mp hτ with ⟨σ, hσ, rfl⟩
    rw [mem_canonC51_iff]
    have hpair : ∀ x y : Fin 6, (∃ T, (T = B ∨ T = B1 ∨ T = B2) ∧ x ∈ T ∧ y ∈ T) →
        blkId51 (π x) = blkId51 (π y) := by
      rintro x y ⟨T, hT, hxT, hyT⟩
      have h0 : π a0 = 0 := by change πinv⁻¹ (πinv 0) = 0; simp
      have h1 : π b0' = 1 := by change πinv⁻¹ (πinv 1) = 1; simp
      have h2 : π a1 = 2 := by change πinv⁻¹ (πinv 2) = 2; simp
      have h3 : π a2 = 3 := by change πinv⁻¹ (πinv 3) = 3; simp
      have h4 : π b1' = 4 := by change πinv⁻¹ (πinv 4) = 4; simp
      have h5 : π b2' = 5 := by change πinv⁻¹ (πinv 5) = 5; simp
      rcases hT with rfl | rfl | rfl
      · rw [hB0eq] at hxT hyT; simp at hxT hyT; rcases hxT with rfl | rfl <;> rcases hyT with rfl | rfl <;> simp [h0, h1, blkId51]
      · rw [hB1eq] at hxT hyT; simp at hxT hyT; rcases hxT with rfl | rfl <;> rcases hyT with rfl | rfl <;> simp [h2, h4, blkId51]
      · rw [hB2eq] at hxT hyT; simp at hxT hyT; rcases hxT with rfl | rfl <;> rcases hyT with rfl | rfl <;> simp [h3, h5, blkId51]
    simp only [pres51, Bool.and_eq_true, beq_iff_eq]
    have hp01 : blkId51 (π (σ (π⁻¹ 0))) = blkId51 (π (σ (π⁻¹ 1))) := by
      have h0 : π⁻¹ 0 = a0 := rfl; have h1 : π⁻¹ 1 = b0' := rfl
      rw [h0, h1]
      refine hpair _ _ ⟨B.image σ, hπ_img σ hσ B (Or.inl rfl),
        Finset.mem_image_of_mem σ (hB0eq ▸ by simp), Finset.mem_image_of_mem σ (hB0eq ▸ by simp)⟩
    have hp24 : blkId51 (π (σ (π⁻¹ 2))) = blkId51 (π (σ (π⁻¹ 4))) := by
      have h2 : π⁻¹ 2 = a1 := rfl; have h4 : π⁻¹ 4 = b1' := rfl
      rw [h2, h4]
      refine hpair _ _ ⟨B1.image σ, hπ_img σ hσ B1 (Or.inr (Or.inl rfl)),
        Finset.mem_image_of_mem σ (hB1eq ▸ by simp), Finset.mem_image_of_mem σ (hB1eq ▸ by simp)⟩
    have hp35 : blkId51 (π (σ (π⁻¹ 3))) = blkId51 (π (σ (π⁻¹ 5))) := by
      have h3 : π⁻¹ 3 = a2 := rfl; have h5 : π⁻¹ 5 = b2' := rfl
      rw [h3, h5]
      refine hpair _ _ ⟨B2.image σ, hπ_img σ hσ B2 (Or.inr (Or.inr rfl)),
        Finset.mem_image_of_mem σ (hB2eq ▸ by simp), Finset.mem_image_of_mem σ (hB2eq ▸ by simp)⟩
    exact ⟨⟨hp01, hp24⟩, hp35⟩
  obtain ⟨i, π₂, hπ₂⟩ := classify_le_canonC51 (htrans.conjSubgroup π) hle
  exact ⟨i, π₂ * π, by rw [← conjSubgroup_conjSubgroup]; exact hπ₂⟩

/-! ## 5. Order Divisible by 5 (`C52`, `C54`, `C55 = A_6`, `C56 = S_6`) and Main Classification -/

private lemma isInC54_iff_exists_elem54 (σ : Equiv.Perm (Fin 6)) :
    isInC54 σ = true ↔ ∃ (k : Fin 6) (a : Fin 5) (b : Fin 4), σ = elem54 k a b := by
  constructor
  · intro hin
    simp only [isInC54, inC5_54, List.any_eq_true, decide_eq_true_eq] at hin
    rcases hin with ⟨r, _, hr⟩
    set k := σ 1
    set h := (rep54 k)⁻¹ * σ
    have hh1 : h 1 = 1 := by
      change (rep54 k)⁻¹ (σ 1) = 1
      have : rep54 k 1 = σ 1 := c54_rep54_one k
      rw [← this]; simp
    have hr0 : r ≠ 0 := by
      intro h0; subst h0; simp only [Fin.val_zero, pow_zero] at hr
      have hc1 : c5_54 = 1 := by
        have := congrArg (fun x => h⁻¹ * x * h) hr
        simpa [mul_assoc] using this
      exact c54_c5_pow5.2 hc1
    let b : Fin 4 := f4PowFor r
    have hfb : f4_54 ^ b.1 * c5_54 * (f4_54 ^ b.1)⁻¹ = h * c5_54 * h⁻¹ :=
      (c54_f4_conj r hr0).trans hr.symm
    let u := (f4_54 ^ b.1)⁻¹ * h
    have hu1 : u 1 = 1 := by
      change (f4_54 ^ b.1)⁻¹ (h 1) = 1
      rw [hh1]
      calc (f4_54 ^ b.1)⁻¹ 1 = (f4_54 ^ b.1)⁻¹ ((f4_54 ^ b.1) 1) := congrArg (fun z => (f4_54 ^ b.1)⁻¹ z) (c54_f4_pow_fix_one b).symm
        _ = 1 := by simp
    have hu_comm : u * c5_54 = c5_54 * u := by
      have h1 : u * c5_54 * u⁻¹ = c5_54 := by
        have he : u * c5_54 * u⁻¹ = (f4_54 ^ b.1)⁻¹ * (h * c5_54 * h⁻¹) * f4_54 ^ b.1 := by
          dsimp [u]; group
        rw [he, ← hfb]; group
      calc u * c5_54 = u * c5_54 * u⁻¹ * u := by group
        _ = c5_54 * u := by rw [h1]
    have hu0_ne1 : u 0 ≠ 1 := fun h0 => by
      have : u 0 = u 1 := by rw [h0, hu1]
      exact absurd (congrArg Fin.val (u.injective this)) (by norm_num)
    obtain ⟨a', ha'⟩ := c54_c5_orbit (u 0) hu0_ne1
    have hu_eq : u = c5_54 ^ a'.1 := by
      let v := (c5_54 ^ a'.1)⁻¹ * u
      have hv1 : v 1 = 1 := by
        change (c5_54 ^ a'.1)⁻¹ (u 1) = 1
        rw [hu1]
        calc (c5_54 ^ a'.1)⁻¹ 1 = (c5_54 ^ a'.1)⁻¹ ((c5_54 ^ a'.1) 1) := congrArg (fun z => (c5_54 ^ a'.1)⁻¹ z) (c54_c5_pow_eq a').symm
          _ = 1 := by simp
      have hv0 : v 0 = 0 := by
        change (c5_54 ^ a'.1)⁻¹ (u 0) = 0
        rw [← ha']; simp
      have hv_comm : ∀ m : ℕ, v * c5_54 ^ m = c5_54 ^ m * v := fun m => by
        have h1 : v * c5_54 = c5_54 * v := by
          dsimp [v]
          have hc : c5_54 ^ a'.1 * c5_54 = c5_54 * c5_54 ^ a'.1 := by rw [← pow_succ, ← pow_succ']
          calc (c5_54 ^ a'.1)⁻¹ * u * c5_54 = (c5_54 ^ a'.1)⁻¹ * (u * c5_54) := by group
            _ = (c5_54 ^ a'.1)⁻¹ * (c5_54 * u) := by rw [hu_comm]
            _ = c5_54 * ((c5_54 ^ a'.1)⁻¹ * u) := by
              have hinv : (c5_54 ^ a'.1)⁻¹ * c5_54 = c5_54 * (c5_54 ^ a'.1)⁻¹ := by
                calc (c5_54 ^ a'.1)⁻¹ * c5_54 = (c5_54 ^ a'.1)⁻¹ * (c5_54 * c5_54 ^ a'.1) * (c5_54 ^ a'.1)⁻¹ := by group
                  _ = (c5_54 ^ a'.1)⁻¹ * (c5_54 ^ a'.1 * c5_54) * (c5_54 ^ a'.1)⁻¹ := by rw [← hc]
                  _ = c5_54 * (c5_54 ^ a'.1)⁻¹ := by group
              rw [← mul_assoc, hinv, mul_assoc]
        induction m with
        | zero => simp
        | succ n ih =>
          calc v * c5_54 ^ (n + 1) = (v * c5_54 ^ n) * c5_54 := by rw [pow_succ, ← mul_assoc]
            _ = c5_54 ^ n * (v * c5_54) := by rw [ih, mul_assoc]
            _ = c5_54 ^ (n + 1) * v := by rw [h1, ← mul_assoc, ← pow_succ]
      have hv_id : v = 1 := by
        apply Equiv.ext; intro x
        by_cases hx1 : x = 1
        · subst hx1; exact hv1
        · obtain ⟨m, hm⟩ := c54_c5_orbit x hx1
          rw [← hm]
          have := Equiv.congr_fun (hv_comm m.1) 0
          change v ((c5_54 ^ m.1) 0) = (c5_54 ^ m.1) (v 0) at this
          rw [this, hv0]; rfl
      exact (inv_mul_eq_one.mp hv_id).symm
    obtain ⟨a, ha⟩ := c54_f4_c5_comm a' b
    refine ⟨k, a, b, ?_⟩
    have hh_eq : h = c5_54 ^ a.1 * f4_54 ^ b.1 := by
      calc h = f4_54 ^ b.1 * u := by dsimp [u]; group
        _ = f4_54 ^ b.1 * c5_54 ^ a'.1 := by rw [hu_eq]
        _ = c5_54 ^ a.1 * f4_54 ^ b.1 := ha
    calc σ = rep54 k * h := by dsimp [h]; group
      _ = rep54 k * c5_54 ^ a.1 * f4_54 ^ b.1 := by rw [hh_eq, mul_assoc]
  · rintro ⟨k, a, b, rfl⟩
    exact (c54_closed_g10_g148 k a b).1

private lemma mem_canonC54_iff (σ : Equiv.Perm (Fin 6)) :
    σ ∈ tcC54 ↔ isInC54 σ = true := by
  constructor
  · intro hσ
    have hact : (∀ x, isInC54 x = true → isInC54 (σ * x) = true) ∧
        (∀ x, isInC54 x = true → isInC54 (σ⁻¹ * x) = true) := by
      refine Subgroup.closure_induction
        (p := fun g _ => (∀ x, isInC54 x = true → isInC54 (g * x) = true) ∧
          (∀ x, isInC54 x = true → isInC54 (g⁻¹ * x) = true))
        (mem := fun g hg => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
          rcases hg with rfl | rfl
          · exact ⟨fun x hx => by obtain ⟨k, a, b, rfl⟩ := (isInC54_iff_exists_elem54 x).mp hx; exact (c54_closed_g10_g148 k a b).2.1,
                   fun x hx => by obtain ⟨k, a, b, rfl⟩ := (isInC54_iff_exists_elem54 x).mp hx; exact (c54_closed_g10_g148 k a b).2.2.2.1⟩
          · exact ⟨fun x hx => by obtain ⟨k, a, b, rfl⟩ := (isInC54_iff_exists_elem54 x).mp hx; exact (c54_closed_g10_g148 k a b).2.2.1,
                   fun x hx => by obtain ⟨k, a, b, rfl⟩ := (isInC54_iff_exists_elem54 x).mp hx; exact (c54_closed_g10_g148 k a b).2.2.2.2⟩)
        (one := ⟨fun x hx => by simpa using hx, fun x hx => by simpa using hx⟩)
        (mul := fun x y _ _ hx hy =>
          ⟨fun z hz => by rw [mul_assoc]; exact hx.1 _ (hy.1 z hz),
           fun z hz => by rw [mul_inv_rev, mul_assoc]; exact hy.2 _ (hx.2 z hz)⟩)
        (inv := fun x _ hx => ⟨hx.2, fun z hz => by simpa using hx.1 z hz⟩)
        hσ
    simpa using hact.1 1 c54_isInC54_one
  · intro hin
    obtain ⟨k, a, b, rfl⟩ := (isInC54_iff_exists_elem54 σ).mp hin
    have hg10 : g10 ∈ tcC54 := Subgroup.subset_closure (by simp)
    have hg148 : g148 ∈ tcC54 := Subgroup.subset_closure (by simp)
    have hc5 : c5_54 ∈ tcC54 := c54_gen_words.1 ▸ evalWord_mem _ hg10 hg148 _
    have hf4 : f4_54 ∈ tcC54 := c54_gen_words.2.1 ▸ evalWord_mem _ hg10 hg148 _
    have hrep : rep54 k ∈ tcC54 := by
      fin_cases k
      · exact c54_gen_words.2.2.1 ▸ evalWord_mem _ hg10 hg148 _
      · exact c54_gen_words.2.2.2.1 ▸ evalWord_mem _ hg10 hg148 _
      · exact c54_gen_words.2.2.2.2.1 ▸ evalWord_mem _ hg10 hg148 _
      · exact c54_gen_words.2.2.2.2.2.1 ▸ evalWord_mem _ hg10 hg148 _
      · exact c54_gen_words.2.2.2.2.2.2.1 ▸ evalWord_mem _ hg10 hg148 _
      · exact c54_gen_words.2.2.2.2.2.2.2 ▸ evalWord_mem _ hg10 hg148 _
    exact tcC54.mul_mem (tcC54.mul_mem hrep (tcC54.pow_mem hc5 _)) (tcC54.pow_mem hf4 _)

private lemma conjSubgroup_g3_c52p :
    conjSubgroup g3 (tcC54 ⊓ alternatingGroup (Fin 6)) = tcC52 := by
  have hg7 : g7 ∈ tcC52 := Subgroup.subset_closure (by simp)
  have hg148 : g148 ∈ tcC52 := Subgroup.subset_closure (by simp)
  apply le_antisymm
  · intro τ hτ; rcases (mem_conjSubgroup_iff' g3 _ τ).mp hτ with ⟨σ, ⟨hσ54, hσA⟩, rfl⟩
    obtain ⟨k, a, b, rfl⟩ := (isInC54_iff_exists_elem54 σ).mp ((mem_canonC54_iff σ).mp hσ54)
    have hsgn : Equiv.Perm.sign (elem54 k a b) = 1 := Equiv.Perm.mem_alternatingGroup.mp hσA
    rw [c52p_even_decomp k a b hsgn]
    have hsplit : g3 * (rep54Even k * c5_54 ^ (if Equiv.Perm.sign (rep54 k) = 1 then a.1 else (3 * a.1) % 5) *
        (f4_54 ^ 2) ^ (b.1 / 2)) * g3⁻¹ =
        (g3 * rep54Even k * g3⁻¹) * (g3 * c5_54 * g3⁻¹) ^ (if Equiv.Perm.sign (rep54 k) = 1 then a.1 else (3 * a.1) % 5) *
        (g3 * (f4_54 ^ 2) * g3⁻¹) ^ (b.1 / 2) := by
      have hp : ∀ (x : Equiv.Perm (Fin 6)) (n : ℕ), g3 * x ^ n * g3⁻¹ = (g3 * x * g3⁻¹) ^ n := fun x n => by
        induction n with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ, ← ih]; group
      rw [← hp, ← hp]; group
    rw [hsplit]
    have hc5 : g3 * c5_54 * g3⁻¹ ∈ tcC52 := c52p_conj_words.1 ▸ evalWord_mem _ hg7 hg148 _
    have hf2 : g3 * (f4_54 ^ 2) * g3⁻¹ ∈ tcC52 := c52p_conj_words.2.1 ▸ evalWord_mem _ hg7 hg148 _
    have hrep : g3 * rep54Even k * g3⁻¹ ∈ tcC52 := by
      fin_cases k
      · exact c52p_conj_words.2.2.1 ▸ evalWord_mem _ hg7 hg148 _
      · exact c52p_conj_words.2.2.2.1 ▸ evalWord_mem _ hg7 hg148 _
      · exact c52p_conj_words.2.2.2.2.1 ▸ evalWord_mem _ hg7 hg148 _
      · exact c52p_conj_words.2.2.2.2.2.1 ▸ evalWord_mem _ hg7 hg148 _
      · exact c52p_conj_words.2.2.2.2.2.2.1 ▸ evalWord_mem _ hg7 hg148 _
      · exact c52p_conj_words.2.2.2.2.2.2.2 ▸ evalWord_mem _ hg7 hg148 _
    exact tcC52.mul_mem (tcC52.mul_mem hrep (tcC52.pow_mem hc5 _)) (tcC52.pow_mem hf2 _)
  · rw [tcC52, Subgroup.closure_le]
    intro x hx
    rw [SetLike.mem_coe, mem_conjSubgroup_iff']
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine ⟨g3⁻¹ * g7 * g3, ⟨(mem_canonC54_iff _).mpr c52p_gens_in_c54.1,
        Equiv.Perm.mem_alternatingGroup.mpr c52p_gens_in_c54.2.1⟩, by group⟩
    · refine ⟨g3⁻¹ * g148 * g3, ⟨(mem_canonC54_iff _).mpr c52p_gens_in_c54.2.2.1,
        Equiv.Perm.mem_alternatingGroup.mpr c52p_gens_in_c54.2.2.2⟩, by group⟩

private lemma conj_five_cycle_to_c5 {c : Equiv.Perm (Fin 6)} (hc : orderOf c = 5) :
    ∃ π : Equiv.Perm (Fin 6), π * c * π⁻¹ = c5_54 := by
  have hc5 : c ^ 5 = 1 := by rw [← hc]; exact pow_orderOf_eq_one c
  have hc1 : c ≠ 1 := fun h => by rw [h, orderOf_one] at hc; omega
  have hex_move : ∃ x0 : Fin 6, c x0 ≠ x0 := by
    by_contra hall; push Not at hall
    exact hc1 (Equiv.ext hall)
  rcases hex_move with ⟨x0, hx0⟩
  -- `k ↦ (c ^ k.1) x0` is injective on `Fin 5`
  have hpow_inj : Function.Injective (fun k : Fin 5 => (c ^ k.1) x0) := by
    have hlt_false : ∀ a b : Fin 5, (c ^ a.1) x0 = (c ^ b.1) x0 → a.1 < b.1 → False := by
      intro a b hab hlt
      let d := b.1 - a.1
      have hd_pos : 0 < d := by omega
      have hd_lt5 : d < 5 := by omega
      have hfix_d : (c ^ d) x0 = x0 := by
        have h1 : (c ^ a.1) ((c ^ d) x0) = (c ^ a.1) x0 := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, show a.1 + d = b.1 by omega]; exact hab.symm
        exact (c ^ a.1).injective h1
      have hbez : ∃ m : ℕ, (d * m) % 5 = 1 := by
        obtain ⟨m, hm⟩ := c54_mod5_inv ⟨d, hd_lt5⟩ (by dsimp; omega)
        exact ⟨m.1, hm⟩
      rcases hbez with ⟨m, hm⟩
      have hfix_pow : ∀ k : ℕ, ((c ^ d) ^ k) x0 = x0 := fun k => by
        induction k with
        | zero => rfl
        | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix_d]
      have hfix_dm : (c ^ (d * m)) x0 = x0 := by rw [pow_mul]; exact hfix_pow m
      have hmod : c ^ (d * m) = c ^ ((d * m) % 5) := by
        conv_lhs => rw [← Nat.div_add_mod (d * m) 5]
        rw [pow_add, pow_mul, hc5, one_pow, one_mul]
      rw [hmod, hm, pow_one] at hfix_dm
      exact hx0 hfix_dm
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hlt_false a b hab hlt
    · exact hlt_false b a hab.symm hlt
  let O : Finset (Fin 6) := Finset.univ.image (fun k : Fin 5 => (c ^ k.1) x0)
  have hO5 : O.card = 5 := by rw [Finset.card_image_of_injective _ hpow_inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨f, hf⟩ : (Finset.univ \ O).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ O), Finset.card_univ, Fintype.card_fin, hO5]; norm_num)
  have hf_notO : f ∉ O := (Finset.mem_sdiff.mp hf).2
  have hcf : c f = f := by
    by_contra hne
    have hcf_notO : c f ∉ O := fun hmem => by
      rcases Finset.mem_image.mp hmem with ⟨k, _, hkeq⟩
      have hfO : f ∈ O := by
        refine Finset.mem_image.mpr ⟨⟨(k.1 + 4) % 5, by omega⟩, Finset.mem_univ _, ?_⟩
        apply c.injective
        rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hkeq]
        have h1 : c ^ ((k.1 + 4) % 5 + 1) = c ^ k.1 := by
          have hm : ((k.1 + 4) % 5 + 1) % 5 = k.1 % 5 := by omega
          have hpowmod : ∀ n : ℕ, c ^ n = c ^ (n % 5) := fun n => by
            conv_lhs => rw [← Nat.div_add_mod n 5]
            rw [pow_add, pow_mul, hc5, one_pow, one_mul]
          rw [hpowmod, hm, ← hpowmod]
        rw [h1]
      exact hf_notO hfO
    have hcompl1 : (Finset.univ \ O).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ O), Finset.card_univ, Fintype.card_fin, hO5]
    rcases Finset.card_eq_one.mp hcompl1 with ⟨u, hu⟩
    have hf1 : f = u := Finset.mem_singleton.mp (hu ▸ hf)
    have hcf1 : c f = u := Finset.mem_singleton.mp (hu ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcf_notO⟩)
    exact hne (hcf1.trans hf1.symm)
  -- Build bijection `πinv : Fin 6 → Fin 6` sending `1 ↦ f` and `(c5_54 ^ k) 0 ↦ (c ^ k) x0`
  let g : Fin 6 → Fin 6 := fun y =>
    if hy : y = 1 then f else (c ^ (Classical.choose (c54_c5_orbit y hy)).1) x0
  have hg_inj : Function.Injective g := by
    intro y₁ y₂ heq
    by_cases h1 : y₁ = 1 <;> by_cases h2 : y₂ = 1
    · exact h1.trans h2.symm
    · exfalso; simp only [g, h1, h2, ↓reduceDIte] at heq
      exact hf_notO (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, heq.symm⟩)
    · exfalso; simp only [g, h1, h2, ↓reduceDIte] at heq
      exact hf_notO (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, heq⟩)
    · simp only [g, h1, h2, ↓reduceDIte] at heq
      have hkeq := hpow_inj heq
      rw [← Classical.choose_spec (c54_c5_orbit y₁ h1), ← Classical.choose_spec (c54_c5_orbit y₂ h2), hkeq]
  let πinv : Equiv.Perm (Fin 6) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨πinv⁻¹, ?_⟩
  have hcomm : c * πinv = πinv * c5_54 := by
    apply Equiv.ext; intro y
    change c (g y) = g (c5_54 y)
    by_cases hy : y = 1
    · subst hy
      simp only [g, ↓reduceDIte, c54_c5_fix_one.1, hcf]
    · have hcy : c5_54 y ≠ 1 := fun h => by
        have : c5_54 y = c5_54 1 := by rw [h, c54_c5_fix_one.1]
        exact hy (c5_54.injective this)
      simp only [g, hy, hcy, ↓reduceDIte]
      set k1 := Classical.choose (c54_c5_orbit y hy)
      set k2 := Classical.choose (c54_c5_orbit (c5_54 y) hcy)
      have hk1 : (c5_54 ^ k1.1) 0 = y := Classical.choose_spec (c54_c5_orbit y hy)
      have hk2 : (c5_54 ^ k2.1) 0 = c5_54 y := Classical.choose_spec (c54_c5_orbit (c5_54 y) hcy)
      have hk2_eq : k2 = ⟨(k1.1 + 1) % 5, by omega⟩ := by
        apply c54_c5_pow_0_inj
        have hpowmod : ∀ n : ℕ, c5_54 ^ n = c5_54 ^ (n % 5) := fun n => by
          conv_lhs => rw [← Nat.div_add_mod n 5]
          rw [pow_add, pow_mul, c54_c5_pow5.1, one_pow, one_mul]
        calc (c5_54 ^ k2.1) 0 = c5_54 y := hk2
          _ = c5_54 ((c5_54 ^ k1.1) 0) := congrArg c5_54 hk1.symm
          _ = (c5_54 ^ (k1.1 + 1)) 0 := by rw [← Equiv.Perm.mul_apply, ← pow_succ']
          _ = (c5_54 ^ ((k1.1 + 1) % 5)) 0 := by rw [hpowmod (k1.1 + 1)]
      rw [hk2_eq, ← Equiv.Perm.mul_apply, ← pow_succ']
      have hpowmod : ∀ n : ℕ, c ^ n = c ^ (n % 5) := fun n => by
        conv_lhs => rw [← Nat.div_add_mod n 5]
        rw [pow_add, pow_mul, hc5, one_pow, one_mul]
      rw [hpowmod (k1.1 + 1)]
  calc πinv⁻¹ * c * (πinv⁻¹)⁻¹ = πinv⁻¹ * (c * πinv) := by group
    _ = πinv⁻¹ * (πinv * c5_54) := by rw [hcomm]
    _ = c5_54 := by group

private lemma card_alt5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  have h1 := (alternatingGroup (Fin 5)).card_mul_index
  have hidx : (alternatingGroup (Fin 5)).index = 2 := by
    have hsurj : Function.Surjective (Equiv.Perm.sign (α := Fin 5)) := fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨Equiv.swap 0 1, by simp⟩
    have hker : (Equiv.Perm.sign (α := Fin 5)).ker = alternatingGroup (Fin 5) := rfl
    change Nat.card (Equiv.Perm (Fin 5) ⧸ alternatingGroup (Fin 5)) = 2
    rw [← hker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv]
    simp
  rw [hidx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h1
  have hf5 : Nat.factorial 5 = 120 := by decide
  rw [hf5] at h1; omega

private lemma card_alt6 : Fintype.card (alternatingGroup (Fin 6)) = 360 := by
  have h1 := (alternatingGroup (Fin 6)).card_mul_index
  have hidx : (alternatingGroup (Fin 6)).index = 2 := by
    have hsurj : Function.Surjective (Equiv.Perm.sign (α := Fin 6)) := fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨Equiv.swap 0 1, by simp⟩
    have hker : (Equiv.Perm.sign (α := Fin 6)).ker = alternatingGroup (Fin 6) := rfl
    change Nat.card (Equiv.Perm (Fin 6) ⧸ alternatingGroup (Fin 6)) = 2
    rw [← hker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv]
    simp
  rw [hidx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h1
  have hf6 : Nat.factorial 6 = 720 := by decide
  rw [hf6] at h1; omega

private lemma stab_five_ge_alt5 {H : Subgroup (Equiv.Perm (Fin 6))}
    (hc5 : c5_54 ∈ H) {w : Equiv.Perm (Fin 6)} (hw : w ∈ H)
    (hw1 : w 1 = 1) (hwnot : inC5_54 (w * c5_54 * w⁻¹) = false) :
    60 ∣ Fintype.card (stabH H 1) := by
  have hfact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  -- Embed `stabH H 1` into `Equiv.Perm (Fin 5)` by removing `1 : Fin 6`
  let e5 : Fin 5 ≃ {x : Fin 6 // x ≠ 1} :=
    { toFun := fun i => ⟨if i.1 = 0 then 0 else ⟨i.1 + 1, by omega⟩, by fin_cases i <;> simp⟩
      invFun := fun x => ⟨if x.1.1 = 0 then 0 else x.1.1 - 1, by
        rcases x with ⟨⟨n, hn⟩, hne⟩; dsimp; have : n ≠ 1 := fun h => hne (Fin.ext h); split_ifs <;> omega⟩
      left_inv := fun i => by fin_cases i <;> simp
      right_inv := fun ⟨x, hx⟩ => by fin_cases x <;> first | exact absurd rfl hx | (apply Subtype.ext; simp) }
  let toP5 : stabH H 1 →* Equiv.Perm (Fin 5) :=
    { toFun := fun s =>
        { toFun := fun i => e5.symm ⟨s.1.1 (e5 i).1, fun h => (e5 i).2 (s.1.1.injective (h.trans s.2.symm))⟩
          invFun := fun i => e5.symm ⟨s.1.1⁻¹ (e5 i).1, fun h => by
            have : s.1.1 (s.1.1⁻¹ (e5 i).1) = s.1.1 1 := by rw [h]
            have h1 : s.1.1 (s.1.1⁻¹ (e5 i).1) = (e5 i).1 := by simp
            rw [h1, s.2] at this; exact (e5 i).2 this⟩
          left_inv := fun i => by dsimp; simp
          right_inv := fun i => by dsimp; simp }
      map_one' := by ext i; simp
      map_mul' := fun a b => by ext i; simp }
  have htoP5_inj : Function.Injective toP5 := by
    intro a b heq
    apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
    by_cases hx1 : x = 1
    · subst hx1; rw [a.2, b.2]
    · have h1 := Equiv.congr_fun heq (e5.symm ⟨x, hx1⟩)
      have h2 := congrArg (fun j => (e5 j).1) h1
      dsimp only [toP5, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk] at h2
      simpa using h2
  let S5 : Subgroup (Equiv.Perm (Fin 5)) := toP5.range
  have hcard_S5 : Fintype.card S5 = Fintype.card (stabH H 1) :=
    (Fintype.card_congr (Equiv.ofBijective (fun s : stabH H 1 => (⟨toP5 s, ⟨s, rfl⟩⟩ : S5))
      ⟨fun a b h => htoP5_inj (congrArg Subtype.val h), fun ⟨_, s, hs⟩ => ⟨s, Subtype.ext hs⟩⟩)).symm
  let c5S : stabH H 1 := ⟨⟨c5_54, hc5⟩, c54_c5_fix_one.1⟩
  let wS : stabH H 1 := ⟨⟨w, hw⟩, hw1⟩
  let c5' : Equiv.Perm (Fin 5) := toP5 c5S
  let w' : Equiv.Perm (Fin 5) := toP5 wS
  let C5 : Subgroup (Equiv.Perm (Fin 5)) := Subgroup.zpowers c5'
  have hc5'_pow5 : c5' ^ 5 = 1 := by
    rw [← map_pow]
    have : c5S ^ 5 = 1 := Subtype.ext (Subtype.ext c54_c5_pow5.1)
    rw [this, map_one]
  have hc5'_ord : orderOf c5' = 5 := by
    have hne : c5' ≠ 1 := fun h => c54_c5_pow5.2 (congrArg (fun x : stabH H 1 => x.1.1) (htoP5_inj (h.trans (map_one toP5).symm)))
    have hdvd : orderOf c5' ∣ 5 := orderOf_dvd_of_pow_eq_one hc5'_pow5
    have hne1 : orderOf c5' ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
    have hle5 : orderOf c5' ≤ 5 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases h : orderOf c5' <;> simp_all
  have hC5_card : Fintype.card C5 = 5 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hc5'_ord]
  have hC5_le_A5 : C5 ≤ alternatingGroup (Fin 5) := by
    rw [Subgroup.zpowers_le, Equiv.Perm.mem_alternatingGroup]
    have h5 : (Equiv.Perm.sign c5') ^ 5 = 1 := by rw [← map_pow, hc5'_pow5, map_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign c5') with h | h
    · exact h
    · rw [h] at h5; norm_num at h5
  let K : Subgroup (Equiv.Perm (Fin 5)) := S5 ⊓ alternatingGroup (Fin 5)
  have hC5_le_K : C5 ≤ K := le_inf (Subgroup.zpowers_le.mpr ⟨c5S, rfl⟩) hC5_le_A5
  have hconjC5_le_K : conjSubgroup w' C5 ≤ K := by
    intro τ hτ; rcases (mem_conjSubgroup_iff' w' C5 τ).mp hτ with ⟨σ, hσ, rfl⟩
    refine ⟨?_, ?_⟩
    · have hwS : w' ∈ S5 := ⟨wS, rfl⟩
      exact S5.mul_mem (S5.mul_mem hwS (hC5_le_K hσ).1) (S5.inv_mem hwS)
    · exact Equiv.Perm.mem_alternatingGroup.mpr (by
        rw [map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp (hC5_le_A5 hσ)]; simp)
  have hC5_ne_conj : conjSubgroup w' C5 ≠ C5 := by
    intro heq
    have hmem : w' * c5' * w'⁻¹ ∈ C5 := by
      rw [← heq]; exact (mem_conjSubgroup_iff' w' C5 _).mpr ⟨c5', Subgroup.mem_zpowers c5', rfl⟩
    have hmem_pow : ∃ r : Fin 5, w' * c5' * w'⁻¹ = c5' ^ r.1 := by
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨z, hz⟩
      let r : Fin 5 := ⟨(z % 5).toNat, by omega⟩
      have hpow5 : c5' ^ (5 : ℤ) = 1 := by
        rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, zpow_natCast, hc5'_pow5]
      have hz_eq : c5' ^ z = c5' ^ r.1 := by
        have h1 : z = 5 * (z / 5) + z % 5 := by omega
        conv_lhs => rw [h1]
        rw [zpow_add, zpow_mul, hpow5, one_zpow, one_mul]
        have hnn : 0 ≤ z % 5 := Int.emod_nonneg z (by norm_num)
        rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
      exact ⟨r, hz.symm.trans hz_eq⟩
    rcases hmem_pow with ⟨r, hr⟩
    have hmap : toP5 (wS * c5S * wS⁻¹) = toP5 (c5S ^ r.1) := by
      simp only [map_mul, map_inv, map_pow]; exact hr
    have heq6 : w * c5_54 * w⁻¹ = c5_54 ^ r.1 :=
      congrArg (fun x : stabH H 1 => x.1.1) (htoP5_inj hmap)
    have htrue : inC5_54 (w * c5_54 * w⁻¹) = true := by
      simp only [inC5_54, List.any_eq_true, decide_eq_true_eq]
      exact ⟨r, List.mem_finRange r, heq6⟩
    exact Bool.noConfusion (htrue.symm.trans hwnot)
  -- Exact Sylow-5 + simplicity of `A_5` argument (same as `Order5Complete.lean`)
  have hK_dvd60 : Fintype.card K ∣ 60 := by
    have := Subgroup.card_dvd_of_le (inf_le_right : K ≤ alternatingGroup (Fin 5))
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_alt5] at this
  have h5_dvd_K : 5 ∣ Fintype.card K := by
    have := Subgroup.card_dvd_of_le hC5_le_K
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hC5_card] at this
  have h25_ndvd_K : ¬ (25 ∣ Fintype.card K) := fun h => by
    have h60 := dvd_trans h hK_dvd60; omega
  let P1_sub : Subgroup K := C5.subgroupOf K
  let P2_sub : Subgroup K := (conjSubgroup w' C5).subgroupOf K
  have hP1_card : Nat.card P1_sub = 5 := by
    let e : P1_sub ≃* C5 :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hC5_le_K y.2⟩, y.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, hC5_card]
  have hP2_card : Nat.card P2_sub = 5 := by
    let e : P2_sub ≃* conjSubgroup w' C5 :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hconjC5_le_K y.2⟩, y.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
      ← Fintype.card_congr (conjSubgroupEquiv w' C5).toEquiv, hC5_card]
  have hP1_ne_P2 : P1_sub ≠ P2_sub := by
    intro h; apply hC5_ne_conj; ext σ
    constructor
    · intro hσ; have : (⟨σ, hconjC5_le_K hσ⟩ : K) ∈ P2_sub := hσ; rw [← h] at this; exact this
    · intro hσ; have : (⟨σ, hC5_le_K hσ⟩ : K) ∈ P1_sub := hσ; rw [h] at this; exact this
  obtain ⟨S1, hS1⟩ := (IsPGroup.of_card (n := 1) (by rw [hP1_card]; norm_num) : IsPGroup 5 P1_sub).exists_le_sylow
  obtain ⟨S2, hS2⟩ := (IsPGroup.of_card (n := 1) (by rw [hP2_card]; norm_num) : IsPGroup 5 P2_sub).exists_le_sylow
  have hS_card : ∀ S : Sylow 5 K, Nat.card S = 5 := fun S => by
    have hc := Sylow.card_eq_multiplicity S
    have hfac : (Nat.card K).factorization 5 = 1 := by
      rw [Nat.card_eq_fintype_card]
      have hKpos : Fintype.card K ≠ 0 := Fintype.card_ne_zero
      have hge1 : 1 ≤ (Fintype.card K).factorization 5 :=
        (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hKpos).mp (by simpa using h5_dvd_K)
      have hlt2 : (Fintype.card K).factorization 5 < 2 := by
        by_contra hge2; push Not at hge2
        have h25 : 5 ^ 2 ∣ Fintype.card K :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hKpos).mpr hge2
        exact h25_ndvd_K (by norm_num at h25; exact h25)
      omega
    rw [hfac, pow_one] at hc; exact hc
  have hS1_eq : (S1 : Subgroup K) = P1_sub :=
    (Subgroup.eq_of_le_of_card_ge hS1 (by rw [hS_card S1, hP1_card])).symm
  have hS2_eq : (S2 : Subgroup K) = P2_sub :=
    (Subgroup.eq_of_le_of_card_ge hS2 (by rw [hS_card S2, hP2_card])).symm
  have hS1_ne_S2 : S1 ≠ S2 := fun h => hP1_ne_P2 (by rw [← hS1_eq, ← hS2_eq, h])
  have hnsyl_ge2 : 2 ≤ Fintype.card (Sylow 5 K) := by
    have : ({S1, S2} : Finset (Sylow 5 K)).card = 2 := Finset.card_pair hS1_ne_S2
    exact this ▸ Finset.card_le_univ _
  have hnsyl_mod : Fintype.card (Sylow 5 K) ≡ 1 [MOD 5] := by
    simpa [Nat.card_eq_fintype_card] using card_sylow_modEq_one 5 K
  have hnsyl_dvd_idx : Fintype.card (Sylow 5 K) ∣ S1.1.index := by
    simpa [Nat.card_eq_fintype_card] using S1.card_dvd_index
  have hnsyl_ge6 : 6 ≤ Fintype.card (Sylow 5 K) := by
    have hm : Fintype.card (Sylow 5 K) % 5 = 1 := hnsyl_mod; omega
  have hmul_dvd : 5 * Fintype.card (Sylow 5 K) ∣ Fintype.card K := by
    have hmul := S1.1.card_mul_index
    rw [hS_card S1, Nat.card_eq_fintype_card] at hmul
    rw [← hmul]; exact Nat.mul_dvd_mul_left 5 hnsyl_dvd_idx
  have hK_ge30 : 30 ≤ Fintype.card K := by
    have hle := Nat.le_of_dvd Fintype.card_pos hmul_dvd; omega
  have hK_30_or_60 : Fintype.card K = 30 ∨ Fintype.card K = 60 := by
    have hle := Nat.le_of_dvd (by norm_num) hK_dvd60
    rcases h5_dvd_K with ⟨q, hq⟩
    have hq_lo : 6 ≤ q := by omega
    have hq_hi : q ≤ 12 := by omega
    interval_cases q <;> simp_all
  have hK_eq60 : Fintype.card K = 60 := by
    rcases hK_30_or_60 with h30 | h60
    · exfalso
      let L : Subgroup (alternatingGroup (Fin 5)) := K.subgroupOf (alternatingGroup (Fin 5))
      have hL_card : Nat.card L = 30 := by
        let e : L ≃* K :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, y.2.2⟩, y.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
        rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, h30]
      have hL_idx : L.index = 2 := by
        have hmul := L.card_mul_index
        rw [hL_card, Nat.card_eq_fintype_card, card_alt5] at hmul; omega
      have : L.Normal := Subgroup.normal_of_index_eq_two hL_idx
      rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Fin 5) (by simp) (N := L) with hbot | htop
      · rw [hbot, Subgroup.card_bot] at hL_card; omega
      · rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, card_alt5] at hL_card; omega
    · exact h60
  have hdvd : Fintype.card K ∣ Fintype.card S5 := by
    have := Subgroup.card_dvd_of_le (inf_le_left : K ≤ S5)
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  rwa [hK_eq60, hcard_S5] at hdvd

private lemma classify_of_c5_mem {H : Subgroup (Equiv.Perm (Fin 6))}
    (htrans : IsTransitive6 H) (hc5 : c5_54 ∈ H) :
    (∃ π : Equiv.Perm (Fin 6), conjSubgroup π H = tcC52) ∨
    H = tcC54 ∨ H = alternatingGroup (Fin 6) ∨ H = ⊤ := by
  have hfact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  by_cases hle54 : H ≤ tcC54
  · -- `H ≤ tcC54`: show `H = C52'` (conjugate to `tcC52` via `g3`) or `H = tcC54`
    let C52p : Subgroup (Equiv.Perm (Fin 6)) := tcC54 ⊓ alternatingGroup (Fin 6)
    have hcard54 : Fintype.card tcC54 = 120 := by
      let e : Fin 6 × Fin 5 × Fin 4 ≃ tcC54 :=
        Equiv.ofBijective (fun p => ⟨elem54 p.1 p.2.1 p.2.2, (mem_canonC54_iff _).mpr (c54_closed_g10_g148 _ _ _).1⟩)
          ⟨fun p q h => c54_elem_inj p q (congrArg Subtype.val h),
           fun ⟨σ, hσ⟩ => by
             obtain ⟨k, a, b, rfl⟩ := (isInC54_iff_exists_elem54 σ).mp ((mem_canonC54_iff σ).mp hσ)
             exact ⟨(k, a, b), rfl⟩⟩
      rw [← Fintype.card_congr e]; simp [Fintype.card_prod]
    have hcard52p : Fintype.card C52p = 60 := by
      let S_ev := Finset.univ.filter fun p : Fin 6 × Fin 5 × Fin 4 =>
        Equiv.Perm.sign (elem54 p.1 p.2.1 p.2.2) = 1
      let e : S_ev ≃ C52p :=
        Equiv.ofBijective (fun p => ⟨elem54 p.1.1 p.1.2.1 p.1.2.2,
            (mem_canonC54_iff _).mpr (c54_closed_g10_g148 _ _ _).1,
            Equiv.Perm.mem_alternatingGroup.mpr (Finset.mem_filter.mp p.2).2⟩)
          ⟨fun p q h => Subtype.ext (c54_elem_inj p.1 q.1 (congrArg Subtype.val h)),
           fun ⟨σ, hσ54, hσA⟩ => by
             obtain ⟨k, a, b, rfl⟩ := (isInC54_iff_exists_elem54 σ).mp ((mem_canonC54_iff σ).mp hσ54)
             exact ⟨⟨(k, a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.mem_alternatingGroup.mp hσA⟩⟩, rfl⟩⟩
      rw [← Fintype.card_congr e, Fintype.card_coe]
      dsimp only [S_ev]
      rw [Finset.card_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      convert c54_even_sum
    let K : Subgroup (Equiv.Perm (Fin 6)) := H ⊓ alternatingGroup (Fin 6)
    have hK_le_52p : K ≤ C52p := inf_le_inf_right _ hle54
    have hH_dvd120 : Fintype.card H ∣ 120 := by
      have := Subgroup.card_dvd_of_le hle54
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard54] at this
    have h6_dvd_H : 6 ∣ Fintype.card H := ⟨Fintype.card (stabH H 0), card_eq_six_mul_stab htrans 0⟩
    have h5_dvd_H : 5 ∣ Fintype.card H := by
      have hc5_ord : orderOf (⟨c5_54, hc5⟩ : H) = 5 := by
        have hp : (⟨c5_54, hc5⟩ : H) ^ 5 = 1 := Subtype.ext c54_c5_pow5.1
        have hne : (⟨c5_54, hc5⟩ : H) ≠ 1 := fun h => c54_c5_pow5.2 (congrArg Subtype.val h)
        have hd := orderOf_dvd_of_pow_eq_one hp
        have hne1 : orderOf (⟨c5_54, hc5⟩ : H) ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
        have hle5 := Nat.le_of_dvd (by norm_num) hd
        interval_cases h : orderOf (⟨c5_54, hc5⟩ : H) <;> simp_all
      rw [← hc5_ord]; exact orderOf_dvd_card
    have h30_dvd_H : 30 ∣ Fintype.card H :=
      (by norm_num : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6_dvd_H h5_dvd_H
    -- Index `[H : K] ≤ 2`
    let KH : Subgroup H := K.subgroupOf H
    have hKH_card : Fintype.card KH = Fintype.card K := by
      let e : KH ≃* K :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
      exact Fintype.card_congr e.toEquiv
    have hKH_idx_le2 : KH.index ≤ 2 := by
      let sgnH : H →* ℤˣ := Equiv.Perm.sign.comp H.subtype
      have hker : sgnH.ker = KH := by
        ext h; simp [sgnH, KH, K, Subgroup.mem_subgroupOf, Equiv.Perm.mem_alternatingGroup]
      have hidx : KH.index = Fintype.card sgnH.range := by
        rw [← hker]; change Nat.card (H ⧸ sgnH.ker) = _
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange sgnH).toEquiv, Nat.card_eq_fintype_card]
      rw [hidx]
      have hle := Fintype.card_le_of_injective (Subtype.val : sgnH.range → ℤˣ) Subtype.val_injective
      simpa using hle
    have hK_dvd60 : Fintype.card K ∣ 60 := by
      have := Subgroup.card_dvd_of_le hK_le_52p
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard52p] at this
    have hmulKH := KH.card_mul_index
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hKH_card] at hmulKH
    have hK_cases : Fintype.card K = 15 ∨ Fintype.card K = 30 ∨ Fintype.card K = 60 := by
      have hH_cases : Fintype.card H = 30 ∨ Fintype.card H = 60 ∨ Fintype.card H = 120 := by
        rcases h30_dvd_H with ⟨q, hq⟩
        have hle := Nat.le_of_dvd (by norm_num) hH_dvd120
        have hpos : 0 < Fintype.card H := Fintype.card_pos
        have hq_pos : 1 ≤ q := by omega
        have hq_le : q ≤ 4 := by omega
        interval_cases q <;> simp_all
      have hidx_pos : 0 < KH.index := Nat.pos_of_ne_zero fun h0 => by
        have hpos : 0 < Fintype.card H := Fintype.card_pos
        rw [h0, mul_zero] at hmulKH; omega
      interval_cases hidx : KH.index <;> rcases hH_cases with h30 | h60 | h120 <;> simp_all <;> omega
    rcases hK_cases with hK15 | hK30 | hK60
    · -- `|K| = 15`: unique Sylow-5 `P` of `K` is characteristic in `K ⊴ H`, hence normal in `H`, fixing `1` — contradicts transitivity!
      exfalso
      let P : Sylow 5 KH := default
      have hP5 : Nat.card P = 5 := by
        have hc := Sylow.card_eq_multiplicity P
        rw [Nat.card_eq_fintype_card (α := KH), hKH_card, hK15] at hc
        have hf : (15 : ℕ).factorization 5 = 1 := factorization_eq_of_dvd_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        rw [hf] at hc; simpa using hc
      have hPidx : P.1.index = 3 := by
        have hmul := P.1.card_mul_index
        rw [hP5, Nat.card_eq_fintype_card, hKH_card, hK15] at hmul; omega
      have hn5_1 : Nat.card (Sylow 5 KH) = 1 := by
        have hm : Nat.card (Sylow 5 KH) % 5 = 1 := card_sylow_modEq_one 5 KH
        have hd : Nat.card (Sylow 5 KH) ∣ 3 := hPidx ▸ P.card_dvd_index
        have hle := Nat.le_of_dvd (by norm_num) hd
        omega
      have : Subsingleton (Sylow 5 KH) :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
      have hPchar : P.1.Characteristic := P.characteristic_of_subsingleton
      -- Show `c5_54 ∈ P.1` (since `⟨c5_54⟩` is a Sylow-5 of `KH`, hence equals `P`!)
      have hc5_A6 : c5_54 ∈ alternatingGroup (Fin 6) := Equiv.Perm.mem_alternatingGroup.mpr c54_c5_sign
      let c5KH : KH := ⟨⟨c5_54, hc5⟩, ⟨hc5, hc5_A6⟩⟩
      have hc5_ord : orderOf c5KH = 5 := by
        have hp : c5KH ^ 5 = 1 := Subtype.ext (Subtype.ext c54_c5_pow5.1)
        have hne : c5KH ≠ 1 := fun h => c54_c5_pow5.2 (congrArg (fun x : KH => x.1.1) h)
        have hd := orderOf_dvd_of_pow_eq_one hp
        have hne1 : orderOf c5KH ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
        have hle5 := Nat.le_of_dvd (by norm_num) hd
        interval_cases h : orderOf c5KH <;> simp_all
      have hzp_card : Nat.card (Subgroup.zpowers c5KH) = 5 := by rw [Nat.card_zpowers, hc5_ord]
      obtain ⟨Q, hQ⟩ := (IsPGroup.of_card (n := 1) (by rw [hzp_card]; norm_num) :
        IsPGroup 5 (Subgroup.zpowers c5KH)).exists_le_sylow
      have hQP : Q = P := Subsingleton.elim Q P
      have hP_eq_zp : P.1 = Subgroup.zpowers c5KH := by
        rw [← hQP]
        exact (Subgroup.eq_of_le_of_card_ge hQ (by rw [hQP, hP5, hzp_card])).symm
      -- Pick `h ∈ H` with `h 1 = 0`; conjugation by `h` fixes `P.1`, hence `h * c5_54 * h⁻¹ = c5_54^r`!
      obtain ⟨h, hhH, hh10⟩ := htrans 1 0
      let hH : H := ⟨h, hhH⟩
      have hKH_norm : ∀ g : H, ∀ x ∈ KH, g * x * g⁻¹ ∈ KH := fun g x hx =>
        ⟨(g * x * g⁻¹).2, Equiv.Perm.mem_alternatingGroup.mpr (by
          change Equiv.Perm.sign (g.1 * x.1 * g.1⁻¹) = 1
          have hxA : Equiv.Perm.sign x.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp hx.2
          rw [map_mul, map_mul, map_inv, hxA]; simp)⟩
      let eConj : KH ≃* KH :=
        { toFun := fun x => ⟨hH * x.1 * hH⁻¹, hKH_norm hH x.1 x.2⟩
          invFun := fun x => ⟨hH⁻¹ * x.1 * hH, by simpa using hKH_norm hH⁻¹ x.1 x.2⟩
          left_inv := fun x => Subtype.ext (by dsimp; group)
          right_inv := fun x => Subtype.ext (by dsimp; group)
          map_mul' := fun x y => Subtype.ext (by dsimp; group) }
      have hmap := Subgroup.characteristic_iff_map_eq.mp hPchar eConj
      have hmemP : eConj c5KH ∈ P.1 := by
        rw [← hmap]; exact ⟨c5KH, hP_eq_zp.symm ▸ Subgroup.mem_zpowers c5KH, rfl⟩
      rw [hP_eq_zp] at hmemP
      rcases Subgroup.mem_zpowers_iff.mp hmemP with ⟨z, hz⟩
      let r : Fin 5 := ⟨(z % 5).toNat, by omega⟩
      have hz_eq : c5KH ^ z = c5KH ^ r.1 := by
        have hpow5 : c5KH ^ (5 : ℤ) = 1 := by
          rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, zpow_natCast]
          exact Subtype.ext (Subtype.ext c54_c5_pow5.1)
        have h1 : z = 5 * (z / 5) + z % 5 := by omega
        conv_lhs => rw [h1]
        rw [zpow_add, zpow_mul, hpow5, one_zpow, one_mul]
        have hnn : 0 ≤ z % 5 := Int.emod_nonneg z (by norm_num)
        rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
      have hconj_eq : h * c5_54 * h⁻¹ = c5_54 ^ r.1 :=
        congrArg (fun x : KH => x.1.1) (hz.symm.trans hz_eq)
      have hr_ne0 : r ≠ 0 := by
        intro h0; rw [h0] at hconj_eq; simp only [Fin.val_zero, pow_zero] at hconj_eq
        have : c5_54 = 1 := by
          have := congrArg (fun x => h⁻¹ * x * h) hconj_eq; simpa [mul_assoc] using this
        exact c54_c5_pow5.2 this
      have hfix0 : (c5_54 ^ r.1) 0 = 0 := by
        rw [← hconj_eq]; change h (c5_54 (h⁻¹ 0)) = 0
        have : h⁻¹ 0 = 1 := by rw [← hh10]; simp
        rw [this, c54_c5_fix_one.1, hh10]
      have h0eq1 : (0 : Fin 6) = 1 := (c54_c5_unique_fix r hr_ne0 0).mp hfix0
      exact absurd (congrArg Fin.val h0eq1) (by norm_num)
    · -- `|K| = 30`: index 2 in `C52p` ⇒ contains all squares ⇒ contains all 45 odd-order elements of `C52p`, impossible!
      exfalso
      let KC : Subgroup C52p := K.subgroupOf C52p
      have hKC_card : Fintype.card KC = 30 := by
        let e : KC ≃* K :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, hK_le_52p y.2⟩, y.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
        rw [Fintype.card_congr e.toEquiv, hK30]
      have hKC_idx : KC.index = 2 := by
        have hmul := KC.card_mul_index
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hKC_card, hcard52p] at hmul; omega
      have hKC_norm : KC.Normal := Subgroup.normal_of_index_eq_two hKC_idx
      have hsq_mem : ∀ x : C52p, x ^ 2 ∈ KC := fun x => by
        have hq2 : (QuotientGroup.mk (s := KC) x) ^ 2 = 1 := by
          have hc : Fintype.card (C52p ⧸ KC) = 2 := by rw [← Nat.card_eq_fintype_card]; exact hKC_idx
          rw [← hc]; exact pow_card_eq_one
        rw [← QuotientGroup.mk_pow] at hq2
        have hinv : (x ^ 2)⁻¹ * 1 ∈ KC := QuotientGroup.eq.mp (hq2.trans (QuotientGroup.mk_one KC).symm)
        simpa using KC.inv_mem hinv
      have hodd_mem : ∀ x : C52p, (x.1 ^ 3 = 1 ∨ x.1 ^ 5 = 1) → x ∈ KC := fun x hx => by
        rcases hx with h3 | h5
        · have hx4 : (x ^ 2) ^ 2 = x := by
            apply Subtype.ext; change x.1 ^ 2 * x.1 ^ 2 = x.1
            calc x.1 ^ 2 * x.1 ^ 2 = x.1 ^ 3 * x.1 := by group
              _ = x.1 := by rw [h3, one_mul]
          rw [← hx4]; exact KC.pow_mem (hsq_mem x) 2
        · have hx6 : (x ^ 3) ^ 2 = x := by
            apply Subtype.ext; change (x.1 ^ 3) ^ 2 = x.1
            calc (x.1 ^ 3) ^ 2 = x.1 ^ 5 * x.1 := by group
              _ = x.1 := by rw [h5, one_mul]
          rw [← hx6]; exact hsq_mem (x ^ 3)
      let S_odd := Finset.univ.filter fun p : Fin 6 × Fin 5 × Fin 4 =>
        Equiv.Perm.sign (elem54 p.1 p.2.1 p.2.2) = 1 ∧
        (elem54 p.1 p.2.1 p.2.2 ^ 3 = 1 ∨ elem54 p.1 p.2.1 p.2.2 ^ 5 = 1)
      let f : S_odd → KC := fun p =>
        ⟨⟨elem54 p.1.1 p.1.2.1 p.1.2.2,
          (mem_canonC54_iff _).mpr (c54_closed_g10_g148 _ _ _).1,
          Equiv.Perm.mem_alternatingGroup.mpr (Finset.mem_filter.mp p.2).2.1⟩,
         hodd_mem _ (Finset.mem_filter.mp p.2).2.2⟩
      have hf_inj : Function.Injective f := fun p q h =>
        Subtype.ext (c54_elem_inj p.1 q.1 (congrArg (fun x : KC => x.1.1) h))
      have hle := Fintype.card_le_of_injective f hf_inj
      have hodd45 : S_odd.card = 45 := by
        dsimp only [S_odd]
        rw [Finset.card_filter, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        convert c54_even_odd_order_sum
      rw [Fintype.card_coe, hodd45, hKC_card] at hle
      omega
    · -- `|K| = 60`: `C52p ≤ H ≤ tcC54`, so `H = C52p` or `H = tcC54`!
      have hK_eq_52p : K = C52p :=
        Subgroup.eq_of_le_of_card_ge hK_le_52p
          (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hK60, hcard52p])
      have h52p_le_H : C52p ≤ H := hK_eq_52p ▸ inf_le_left
      have h60_dvd_H : 60 ∣ Fintype.card H := by
        have := Subgroup.card_dvd_of_le h52p_le_H
        rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard52p] at this
      have hH_60_120 : Fintype.card H = 60 ∨ Fintype.card H = 120 := by
        rcases h60_dvd_H with ⟨q, hq⟩
        have hle := Nat.le_of_dvd (by norm_num) hH_dvd120
        have hpos : 0 < Fintype.card H := Fintype.card_pos
        have hq_pos : 1 ≤ q := by omega
        have hq_le : q ≤ 2 := by omega
        interval_cases q <;> simp_all
      rcases hH_60_120 with h60 | h120
      · left
        have hHeq : H = C52p :=
          (Subgroup.eq_of_le_of_card_ge h52p_le_H
            (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h60, hcard52p])).symm
        exact ⟨g3, hHeq ▸ conjSubgroup_g3_c52p⟩
      · right; left
        exact Subgroup.eq_of_le_of_card_ge hle54
          (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h120, hcard54])
  · -- `¬ H ≤ tcC54`: pick `g ∈ H \ tcC54`, reduce to `w ∈ Stab_H(1) \ N(C_5)`, get `A_6` or `S_6`!
    have hex_g : ∃ g ∈ H, g ∉ tcC54 := by
      by_contra hall; push Not at hall; exact hle54 hall
    rcases hex_g with ⟨g, hgH, hg54⟩
    have hex_w : ∃ w ∈ H, w 1 = 1 ∧ inC5_54 (w * c5_54 * w⁻¹) = false := by
      by_cases hg1 : g 1 = 1
      · refine ⟨g, hgH, hg1, ?_⟩
        have hfalse : isInC54 g = false := Bool.eq_false_iff.mpr fun ht => hg54 ((mem_canonC54_iff g).mpr ht)
        simpa [isInC54, hg1, rep54] using hfalse
      · obtain ⟨u, hu⟩ := c54_inv_c5_orbit (g 1) hg1
        let g1 := c5_54 ^ u.1 * g
        have hg1H : g1 ∈ H := H.mul_mem (H.pow_mem hc5 u.1) hgH
        have hg1_not54 : g1 ∉ tcC54 := fun h =>
          hg54 (by
            have hc5_54 : c5_54 ∈ tcC54 := (mem_canonC54_iff _).mpr c54_c5_isInC54
            have hrec : g = (c5_54 ^ u.1)⁻¹ * g1 := by dsimp [g1]; group
            exact hrec ▸ tcC54.mul_mem (tcC54.inv_mem (tcC54.pow_mem hc5_54 u.1)) h)
        have hg1_1 : g1 1 = 0 := hu
        have hg1_inv1_ne1 : g1⁻¹ 1 ≠ 1 := fun h => by
          have : g1 (g1⁻¹ 1) = g1 1 := congrArg g1 h
          simp [hg1_1] at this
        obtain ⟨v, hv⟩ := c54_c5_orbit (g1⁻¹ 1) hg1_inv1_ne1
        let g2 := g1 * c5_54 ^ v.1
        have hg2H : g2 ∈ H := H.mul_mem hg1H (H.pow_mem hc5 v.1)
        have hg2_not54 : g2 ∉ tcC54 := fun h =>
          hg1_not54 (by
            have hc5_54 : c5_54 ∈ tcC54 := (mem_canonC54_iff _).mpr c54_c5_isInC54
            have hrec : g1 = g2 * (c5_54 ^ v.1)⁻¹ := by dsimp [g2]; group
            exact hrec ▸ tcC54.mul_mem h (tcC54.inv_mem (tcC54.pow_mem hc5_54 v.1)))
        have hg2_1 : g2 1 = 0 := by
          change g1 ((c5_54 ^ v.1) 1) = 0; rw [c54_c5_pow_eq v, hg1_1]
        have hg2_0 : g2 0 = 1 := by
          change g1 ((c5_54 ^ v.1) 0) = 1; rw [hv]; simp
        -- Extract `τ : Equiv.Perm (Fin 4)` so `g2 = lift24 τ`
        have hg2_ge2 : ∀ i : Fin 4, 2 ≤ (g2 ⟨i.1 + 2, by omega⟩).1 := by
          intro i
          have hne0 : g2 ⟨i.1 + 2, by omega⟩ ≠ 0 := fun h => by
            have := g2.injective (h.trans hg2_1.symm)
            have := congrArg Fin.val this; dsimp at this; omega
          have hne1 : g2 ⟨i.1 + 2, by omega⟩ ≠ 1 := fun h => by
            have := g2.injective (h.trans hg2_0.symm)
            have := congrArg Fin.val this; dsimp at this; omega
          have := (g2 ⟨i.1 + 2, by omega⟩).2
          have hne0' : (g2 ⟨i.1 + 2, by omega⟩).1 ≠ 0 := fun h => hne0 (Fin.ext h)
          have hne1' : (g2 ⟨i.1 + 2, by omega⟩).1 ≠ 1 := fun h => hne1 (Fin.ext h)
          omega
        have hτ_inj : Function.Injective (fun i : Fin 4 =>
            (⟨(g2 ⟨i.1 + 2, by omega⟩).1 - 2, by have := (g2 ⟨i.1 + 2, by omega⟩).2; omega⟩ : Fin 4)) := by
          intro i j hij
          have h1 : (g2 ⟨i.1 + 2, by omega⟩).1 - 2 = (g2 ⟨j.1 + 2, by omega⟩).1 - 2 := congrArg Fin.val hij
          have hi2 := hg2_ge2 i; have hj2 := hg2_ge2 j
          have h2 : g2 ⟨i.1 + 2, by omega⟩ = g2 ⟨j.1 + 2, by omega⟩ := Fin.ext (by omega)
          have h3 := congrArg Fin.val (g2.injective h2); dsimp at h3
          exact Fin.ext (by omega)
        let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hτ_inj)
        have hg2_eq : g2 = lift24 τ := by
          apply Equiv.ext; intro x
          match x with
          | ⟨0, _⟩ => exact hg2_0
          | ⟨1, _⟩ => exact hg2_1
          | ⟨n + 2, h⟩ =>
            apply Fin.ext
            change (g2 ⟨n + 2, h⟩).1 = (g2 ⟨n + 2, h⟩).1 - 2 + 2
            have hge := hg2_ge2 ⟨n, by omega⟩; dsimp only at hge; omega
        let idx := s4Idx τ
        have hg2_s4 : g2 = lift24 (s4Elem idx) := by rw [hg2_eq, s4Elem_s4Idx]
        have hfalse : isInC54 (lift24 (s4Elem idx)) = false :=
          Bool.eq_false_iff.mpr fun ht => hg2_not54 ((mem_canonC54_iff g2).mpr (hg2_s4 ▸ ht))
        have hwit := p24_out_c54_witness idx hfalse
        rw [← hg2_s4] at hwit
        refine ⟨evalP24Wit g2 (p24Wit idx), ?_, hwit.1, hwit.2⟩
        unfold evalP24Wit
        split
        · exact H.mul_mem (H.mul_mem hg2H (H.pow_mem hc5 _)) hg2H
        · exact H.mul_mem (H.mul_mem hg2H (H.pow_mem hc5 _)) (H.inv_mem hg2H)
        · exact H.mul_mem (H.mul_mem (H.inv_mem hg2H) (H.pow_mem hc5 _)) hg2H
        · exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hg2H (H.pow_mem hc5 _)) hg2H) (H.pow_mem hc5 _)) hg2H
    rcases hex_w with ⟨w, hwH, hw1, hwnot⟩
    have h60_dvd_stab : 60 ∣ Fintype.card (stabH H 1) := stab_five_ge_alt5 hc5 hwH hw1 hwnot
    have h360_dvd_H : 360 ∣ Fintype.card H := by
      rw [card_eq_six_mul_stab htrans 1]
      exact Nat.mul_dvd_mul_left 6 h60_dvd_stab
    have hH_dvd720 : Fintype.card H ∣ 720 := by
      have h := Subgroup.card_subgroup_dvd_card H
      have h720 : Fintype.card (Equiv.Perm (Fin 6)) = 720 := by rw [Fintype.card_perm, Fintype.card_fin]; norm_num [Nat.factorial]
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h720] at h
    have hH_360_720 : Fintype.card H = 360 ∨ Fintype.card H = 720 := by
      rcases h360_dvd_H with ⟨q, hq⟩
      have hle := Nat.le_of_dvd (by norm_num) hH_dvd720
      have hpos : 0 < Fintype.card H := Fintype.card_pos
      have hq_pos : 1 ≤ q := by omega
      have hq_le : q ≤ 2 := by omega
      interval_cases q <;> simp_all
    rcases hH_360_720 with h360 | h720
    · right; right; left
      -- `|H| = 360`: `H ⊓ A_6` has card `180` or `360`; `180` contradicts simplicity of `A_6`!
      let K : Subgroup (Equiv.Perm (Fin 6)) := H ⊓ alternatingGroup (Fin 6)
      let KH : Subgroup H := K.subgroupOf H
      have hKH_card : Fintype.card KH = Fintype.card K := by
        let e : KH ≃* K :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
        exact Fintype.card_congr e.toEquiv
      have hKH_idx_le2 : KH.index ≤ 2 := by
        let sgnH : H →* ℤˣ := Equiv.Perm.sign.comp H.subtype
        have hker : sgnH.ker = KH := by ext h; simp [sgnH, KH, K, Subgroup.mem_subgroupOf, Equiv.Perm.mem_alternatingGroup]
        have hidx : KH.index = Fintype.card sgnH.range := by
          rw [← hker]; change Nat.card (H ⧸ sgnH.ker) = _
          rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange sgnH).toEquiv, Nat.card_eq_fintype_card]
        rw [hidx]
        simpa using Fintype.card_le_of_injective (Subtype.val : sgnH.range → ℤˣ) Subtype.val_injective
      have hmul := KH.card_mul_index
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hKH_card, h360] at hmul
      have hidx_pos : 0 < KH.index := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
      have hK_180_360 : Fintype.card K = 180 ∨ Fintype.card K = 360 := by
        by_cases h1 : KH.index = 1
        · rw [h1] at hmul; right; omega
        · have h2 : KH.index = 2 := by omega
          rw [h2] at hmul; left; omega
      rcases hK_180_360 with h180 | hK360
      · exfalso
        let L : Subgroup (alternatingGroup (Fin 6)) := K.subgroupOf (alternatingGroup (Fin 6))
        have hL_card : Nat.card L = 180 := by
          let e : L ≃* K :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, y.2.2⟩, y.2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
          rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, h180]
        have hL_idx : L.index = 2 := by
          have hm := L.card_mul_index
          rw [hL_card, Nat.card_eq_fintype_card, card_alt6] at hm; omega
        have : L.Normal := Subgroup.normal_of_index_eq_two hL_idx
        rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Fin 6) (by simp) (N := L) with hbot | htop
        · rw [hbot, Subgroup.card_bot] at hL_card; omega
        · rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, card_alt6] at hL_card; omega
      · have hK_eq_H : K = H :=
          Subgroup.eq_of_le_of_card_ge inf_le_left
            (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hK360, h360])
        have hH_le_A6 : H ≤ alternatingGroup (Fin 6) := hK_eq_H ▸ inf_le_right
        exact Subgroup.eq_of_le_of_card_ge hH_le_A6
          (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h360, card_alt6])
    · right; right; right
      exact Subgroup.eq_of_le_of_card_ge le_top (by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h720]
        rw [Fintype.card_congr Subgroup.topEquiv.toEquiv, Fintype.card_perm, Fintype.card_fin]; norm_num [Nat.factorial])

private lemma fix_card_conj (π σ : Equiv.Perm (Fin 6)) :
    (Finset.univ.filter fun x : Fin 6 => (π * σ * π⁻¹) x = x).card =
    (Finset.univ.filter fun x : Fin 6 => σ x = x).card := by
  refine Finset.card_bij (fun x _ => π⁻¹ x) ?_ ?_ ?_
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have : π (σ (π⁻¹ x)) = π (π⁻¹ x) := by simpa using h
    exact π.injective this
  · intro x _ y _ hxy; exact π⁻¹.injective hxy
  · intro y hy
    refine ⟨π y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    have h := (Finset.mem_filter.mp hy).2
    change π (σ (π⁻¹ (π y))) = π y
    simp [h]

private lemma not_le_conj_canonC54_of_three_fixed {H : Subgroup (Equiv.Perm (Fin 6))}
    {σ : Equiv.Perm (Fin 6)} (hσH : σ ∈ H) (hσ1 : σ ≠ 1)
    (hfix : 3 ≤ (Finset.univ.filter fun x : Fin 6 => σ x = x).card) (π : Equiv.Perm (Fin 6)) :
    ¬ conjSubgroup π H ≤ tcC54 := by
  intro hle
  have hmem : π * σ * π⁻¹ ∈ tcC54 := hle ((mem_conjSubgroup_iff' π H _).mpr ⟨σ, hσH, rfl⟩)
  obtain ⟨k, a, b, heq⟩ := (isInC54_iff_exists_elem54 _).mp ((mem_canonC54_iff _).mp hmem)
  have hne1 : elem54 k a b ≠ 1 := fun h1 => hσ1 (by
    have : π * σ * π⁻¹ = 1 := heq.trans h1
    have h2 := congrArg (fun x => π⁻¹ * x * π) this
    simpa [mul_assoc] using h2)
  have hle2 : (Finset.univ.filter fun x : Fin 6 => elem54 k a b x = x).card ≤ 2 := by
    convert c54_max_two_fixed k a b hne1
  rw [← heq, fix_card_conj] at hle2
  omega

/-- `tcC55 = ⟨g3, g151⟩` equals the alternating group `A_6`. -/
theorem tcC55_eq_alternating : tcC55 = alternatingGroup (Fin 6) := by
  have hg3 : g3 ∈ tcC55 := Subgroup.subset_closure (by simp)
  have hg151 : g151 ∈ tcC55 := Subgroup.subset_closure (by simp)
  have hleA6 : tcC55 ≤ alternatingGroup (Fin 6) := by
    rw [tcC55, Subgroup.closure_le]
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Equiv.Perm.mem_alternatingGroup.mpr c55_c56_facts.1
    · exact Equiv.Perm.mem_alternatingGroup.mpr c55_c56_facts.2.1
  have htrans : IsTransitive6 tcC55 := by
    have h0 : ∀ y : Fin 6, ∃ σ ∈ tcC55, σ 0 = y := fun y => by
      fin_cases y
      · exact ⟨evalWord g3 g151 [], evalWord_mem _ hg3 hg151 _, c55_orbit_words.1⟩
      · exact ⟨evalWord g3 g151 [true], evalWord_mem _ hg3 hg151 _, c55_orbit_words.2.1⟩
      · exact ⟨evalWord g3 g151 [true, true], evalWord_mem _ hg3 hg151 _, c55_orbit_words.2.2.1⟩
      · exact ⟨evalWord g3 g151 [true, true, true], evalWord_mem _ hg3 hg151 _, c55_orbit_words.2.2.2.1⟩
      · exact ⟨evalWord g3 g151 [false, true, true, true], evalWord_mem _ hg3 hg151 _, c55_orbit_words.2.2.2.2.1⟩
      · exact ⟨evalWord g3 g151 [false, false, true, true, true], evalWord_mem _ hg3 hg151 _, c55_orbit_words.2.2.2.2.2⟩
    intro x y
    obtain ⟨σ, hσ, hσ0⟩ := h0 x
    obtain ⟨τ, hτ, hτ0⟩ := h0 y
    refine ⟨τ * σ⁻¹, tcC55.mul_mem hτ (tcC55.inv_mem hσ), ?_⟩
    change τ (σ⁻¹ x) = y; rw [← hσ0]; simpa using hτ0
  have hord5 : orderOf (g151 * g3) = 5 := by
    have hd := orderOf_dvd_of_pow_eq_one c55_c56_facts.2.2.2.1
    have hne1 : orderOf (g151 * g3) ≠ 1 := fun h => c55_c56_facts.2.2.2.2.1 (orderOf_eq_one_iff.mp h)
    have hle5 := Nat.le_of_dvd (by norm_num) hd
    interval_cases h : orderOf (g151 * g3) <;> simp_all
  obtain ⟨π, hπ⟩ := conj_five_cycle_to_c5 hord5
  have hc5_mem : c5_54 ∈ conjSubgroup π tcC55 := (mem_conjSubgroup_iff' π tcC55 _).mpr ⟨g151 * g3, tcC55.mul_mem hg151 hg3, hπ⟩
  rcases classify_of_c5_mem (htrans.conjSubgroup π) hc5_mem with ⟨π₂, h52⟩ | h54 | hA6 | htop
  · exfalso
    have hle : conjSubgroup (g3⁻¹ * π₂ * π) tcC55 ≤ tcC54 := by
      rw [← conjSubgroup_conjSubgroup, ← conjSubgroup_conjSubgroup, h52, ← conjSubgroup_g3_c52p,
        conjSubgroup_conjSubgroup, inv_mul_cancel, conjSubgroup_one]
      exact inf_le_left
    have hf3 : (Finset.univ.filter fun x : Fin 6 => g3 x = x).card = 3 := by convert c55_c56_facts.2.2.2.2.2.2.2.2.1
    exact not_le_conj_canonC54_of_three_fixed hg3 c55_c56_facts.2.2.2.2.2.2.2.1 (by omega) _ hle
  · exfalso
    have hf3 : (Finset.univ.filter fun x : Fin 6 => g3 x = x).card = 3 := by convert c55_c56_facts.2.2.2.2.2.2.2.2.1
    exact not_le_conj_canonC54_of_three_fixed hg3 c55_c56_facts.2.2.2.2.2.2.2.1 (by omega) π (le_of_eq h54)
  · ext σ
    constructor
    · intro hσ; exact hleA6 hσ
    · intro hσ
      have hconj : π * σ * π⁻¹ ∈ alternatingGroup (Fin 6) :=
        Equiv.Perm.mem_alternatingGroup.mpr (by
          rw [map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp hσ]; simp)
      rw [← hA6, mem_conjSubgroup_iff'] at hconj
      rcases hconj with ⟨τ, hτ, hτeq⟩
      have : σ = τ := by
        have := congrArg (fun x => π⁻¹ * x * π) hτeq; simpa [mul_assoc] using this.symm
      exact this ▸ hτ
  · exfalso
    have hg1_mem : g1 ∈ conjSubgroup π tcC55 := by rw [htop]; trivial
    rcases (mem_conjSubgroup_iff' π tcC55 _).mp hg1_mem with ⟨σ, hσ, hσeq⟩
    have hsgn1 : Equiv.Perm.sign g1 = 1 := by
      rw [← hσeq, map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp (hleA6 hσ)]; simp
    rw [c55_c56_facts.2.2.1] at hsgn1; norm_num at hsgn1

/-- `tcC56 = ⟨g1, g152⟩` equals the full symmetric group `⊤ = S_6`. -/
theorem tcC56_eq_top : tcC56 = ⊤ := by
  have hg1 : g1 ∈ tcC56 := Subgroup.subset_closure (by simp)
  have hg152 : g152 ∈ tcC56 := Subgroup.subset_closure (by simp)
  have htrans : IsTransitive6 tcC56 := by
    have h0 : ∀ y : Fin 6, ∃ σ ∈ tcC56, σ 0 = y := fun y => by
      fin_cases y
      · exact ⟨evalWord g1 g152 [], evalWord_mem _ hg1 hg152 _, c56_orbit_words.1⟩
      · exact ⟨evalWord g1 g152 [true], evalWord_mem _ hg1 hg152 _, c56_orbit_words.2.1⟩
      · exact ⟨evalWord g1 g152 [true, true], evalWord_mem _ hg1 hg152 _, c56_orbit_words.2.2.1⟩
      · exact ⟨evalWord g1 g152 [true, true, true], evalWord_mem _ hg1 hg152 _, c56_orbit_words.2.2.2.1⟩
      · exact ⟨evalWord g1 g152 [true, true, true, true], evalWord_mem _ hg1 hg152 _, c56_orbit_words.2.2.2.2.1⟩
      · exact ⟨evalWord g1 g152 [false, true, true, true, true], evalWord_mem _ hg1 hg152 _, c56_orbit_words.2.2.2.2.2⟩
    intro x y
    obtain ⟨σ, hσ, hσ0⟩ := h0 x
    obtain ⟨τ, hτ, hτ0⟩ := h0 y
    refine ⟨τ * σ⁻¹, tcC56.mul_mem hτ (tcC56.inv_mem hσ), ?_⟩
    change τ (σ⁻¹ x) = y; rw [← hσ0]; simpa using hτ0
  have hord5 : orderOf g152 = 5 := by
    have hd := orderOf_dvd_of_pow_eq_one c55_c56_facts.2.2.2.2.2.1
    have hne1 : orderOf g152 ≠ 1 := fun h => c55_c56_facts.2.2.2.2.2.2.1 (orderOf_eq_one_iff.mp h)
    have hle5 := Nat.le_of_dvd (by norm_num) hd
    interval_cases h : orderOf g152 <;> simp_all
  obtain ⟨π, hπ⟩ := conj_five_cycle_to_c5 hord5
  have hc5_mem : c5_54 ∈ conjSubgroup π tcC56 := (mem_conjSubgroup_iff' π tcC56 _).mpr ⟨g152, hg152, hπ⟩
  rcases classify_of_c5_mem (htrans.conjSubgroup π) hc5_mem with ⟨π₂, h52⟩ | h54 | hA6 | htop
  · exfalso
    have hle : conjSubgroup (g3⁻¹ * π₂ * π) tcC56 ≤ tcC54 := by
      rw [← conjSubgroup_conjSubgroup, ← conjSubgroup_conjSubgroup, h52, ← conjSubgroup_g3_c52p,
        conjSubgroup_conjSubgroup, inv_mul_cancel, conjSubgroup_one]
      exact inf_le_left
    have hf4 : (Finset.univ.filter fun x : Fin 6 => g1 x = x).card = 4 := by convert c55_c56_facts.2.2.2.2.2.2.2.2.2.2
    exact not_le_conj_canonC54_of_three_fixed hg1 c55_c56_facts.2.2.2.2.2.2.2.2.2.1 (by omega) _ hle
  · exfalso
    have hf4 : (Finset.univ.filter fun x : Fin 6 => g1 x = x).card = 4 := by convert c55_c56_facts.2.2.2.2.2.2.2.2.2.2
    exact not_le_conj_canonC54_of_three_fixed hg1 c55_c56_facts.2.2.2.2.2.2.2.2.2.1 (by omega) π (le_of_eq h54)
  · exfalso
    have hg1_in : π * g1 * π⁻¹ ∈ alternatingGroup (Fin 6) := hA6 ▸ (mem_conjSubgroup_iff' π tcC56 _).mpr ⟨g1, hg1, rfl⟩
    have hsgn := Equiv.Perm.mem_alternatingGroup.mp hg1_in
    rw [map_mul, map_mul, map_inv, c55_c56_facts.2.2.1] at hsgn
    simp at hsgn
  · ext σ
    simp only [Subgroup.mem_top, iff_true]
    have hmem : π * σ * π⁻¹ ∈ conjSubgroup π tcC56 := by rw [htop]; trivial
    rcases (mem_conjSubgroup_iff' π tcC56 _).mp hmem with ⟨τ, hτ, hτeq⟩
    have : σ = τ := by
      have := congrArg (fun x => π⁻¹ * x * π) hτeq; simpa [mul_assoc] using this.symm
    exact this ▸ hτ

/-- Complete Classification Theorem for Transitive Subgroups of `S_6`:
Every transitive subgroup `H ≤ S_6` is conjugate in `S_6` to one of the 16 canonical
transitive subgroups `canonTransGroup 0 .. 15` (`tcC41 .. tcC56`). -/
theorem transitive_subgroup_S6_classify (H : Subgroup (Equiv.Perm (Fin 6)))
    (htrans : IsTransitive6 H) :
    ∃ (i : Fin 16) (π : Equiv.Perm (Fin 6)), conjSubgroup π H = canonTransGroup i := by
  by_cases h5 : 5 ∣ Fintype.card H
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    obtain ⟨c, hc_ord⟩ := exists_prime_orderOf_dvd_card 5 h5
    have hc1_ord : orderOf c.1 = 5 := by
      have h : orderOf c.1 = orderOf c := Subgroup.orderOf_coe c
      rw [h, hc_ord]
    obtain ⟨π, hπ⟩ := conj_five_cycle_to_c5 hc1_ord
    have hc5_mem : c5_54 ∈ conjSubgroup π H := (mem_conjSubgroup_iff' π H _).mpr ⟨c.1, c.2, hπ⟩
    rcases classify_of_c5_mem (htrans.conjSubgroup π) hc5_mem with ⟨π₂, h52⟩ | h54 | hA6 | htop
    · exact ⟨11, π₂ * π, by rw [← conjSubgroup_conjSubgroup]; exact h52⟩
    · exact ⟨13, π, h54⟩
    · exact ⟨14, π, hA6.trans tcC55_eq_alternating.symm⟩
    · exact ⟨15, π, htop.trans tcC56_eq_top.symm⟩
  · rcases imprimitive_of_not_five_dvd htrans h5 with ⟨B, hB, h2⟩ | ⟨B, hB, h3⟩
    · exact classify_of_block2 htrans hB h2
    · exact classify_of_block3 htrans hB h3

end Classification

end LiebOrder6
