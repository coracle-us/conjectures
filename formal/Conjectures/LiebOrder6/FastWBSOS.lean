import Conjectures.LiebOrder6.Defs6

/-!
# Fast Pure-Kernel Walled-Brauer SOS Engine (`Conjectures.LiebOrder6.FastWBSOS`)

Call-by-value strict kernel evaluator for degree-6 Walled-Brauer SOS certificates,
built cleanly on top of `Conjectures.LiebOrder6.Defs6` (zero changes to `Defs6.lean`):
1. Pre-materialized concrete `P6` lists (`mkPreCs blk piIdx cs = preCs_lit := by decide`,
   checked once per term in O(L) with L ≤ 120).
2. Zero-arithmetic, zero-`ite`, zero-`Decidable` `wbStepFast` + direct 5-digit `orb5`
   dispatch (eliminates `P6.lehmer` and 10-level `Nat.ble` trees completely).
3. Strictly forced `addAtFastInt` / `addAtFastGauss` over `BT` using raw `Nat.mod`,
   `Nat.div`, `Int.add`, `Int.mul`, `strictNat`, `strictInt`, `strictBT` — zero call-by-name
   thunk accumulation and O(d) stack depth.
4. Per-term and per-chunk nonnegativity combinators connecting directly into
   `Defs6.OrbitData6` and `Defs6.WB6Canon.sos_nonneg`.

100% pure Lean 4 kernel proofs — ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5

namespace LiebOrder6

/-! ### Section 1: Strict Kernel Evaluation Combinators -/

/-- Force a `Nat` to constructor WHNF before passing it to `f` (eliminates call-by-name thunk duplication). -/
def strictNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | m + 1 => f (m + 1)

lemma strictNat_eq {α : Type} (n : Nat) (f : Nat → α) : strictNat n f = f n := by
  cases n <;> rfl

/-- Force an `Int` to constructor WHNF (O(1) literal) before passing it to `f`. -/
def strictInt {α : Type} (z : ℤ) (f : ℤ → α) : α :=
  match z with
  | Int.ofNat 0 => f (Int.ofNat 0)
  | Int.ofNat (n + 1) => f (Int.ofNat (n + 1))
  | Int.negSucc 0 => f (Int.negSucc 0)
  | Int.negSucc (n + 1) => f (Int.negSucc (n + 1))

lemma strictInt_eq {α : Type} (z : ℤ) (f : ℤ → α) : strictInt z f = f z := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

/-- Force a `ZGauss` to literal integer components before passing it to `f`. -/
def strictZGauss {α : Type} (z : ZGauss) (f : ZGauss → α) : α :=
  match z with
  | ⟨a, b⟩ => strictInt a fun a' => strictInt b fun b' => f ⟨a', b'⟩

lemma strictZGauss_eq {α : Type} (z : ZGauss) (f : ZGauss → α) : strictZGauss z f = f z := by
  rcases z with ⟨a, b⟩
  dsimp only [strictZGauss]
  rw [strictInt_eq, strictInt_eq]

/-- Force a `BT` outer constructor to WHNF before passing it to `f`. -/
def strictBT {α β : Type} : {d : ℕ} → BT α d → (BT α d → β) → β
  | 0, .leaf v, f => f (.leaf v)
  | _ + 1, .node l r, f => f (.node l r)

lemma strictBT_eq {α β : Type} : ∀ {d : ℕ} (t : BT α d) (f : BT α d → β), strictBT t f = f t
  | 0, .leaf _, _ => rfl
  | _ + 1, .node _ _, _ => rfl

/-! ### Section 2: Strict Zero-Typeclass `BT` Accumulators -/

/-- Strict O(d) `ℤ`-valued `BT` point update with zero `HAdd`/`BEq`/`ite` overhead. -/
def addAtFastInt : {d : ℕ} → BT ℤ d → Nat → ℤ → BT ℤ d
  | 0, .leaf cur, _, v => strictInt (Int.add cur v) BT.leaf
  | _ + 1, .node l r, i, v =>
    match Nat.mod i 2 with
    | 0 => strictNat (Nat.div i 2) fun i2 => strictBT (addAtFastInt l i2 v) fun l' => .node l' r
    | _ => strictNat (Nat.div i 2) fun i2 => strictBT (addAtFastInt r i2 v) fun r' => .node l r'

lemma addAtFastInt_eq : ∀ {d : ℕ} (t : BT ℤ d) (i : Nat) (v : ℤ),
    addAtFastInt t i v = t.addAt (· + ·) i v
  | 0, .leaf cur, _, v => by
    dsimp only [addAtFastInt, BT.addAt]
    rw [strictInt_eq]; rfl
  | _ + 1, .node l r, i, v => by
    have hmod : Nat.mod i 2 = i % 2 := rfl
    have hdiv : Nat.div i 2 = i / 2 := rfl
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · simp only [addAtFastInt, BT.addAt, hmod, h0, beq_self_eq_true, ↓reduceIte, strictNat_eq,
        strictBT_eq, hdiv]
      rw [addAtFastInt_eq l (i / 2) v]
    · simp only [addAtFastInt, BT.addAt, hmod, h1, show ((1 : Nat) == 0) = false by decide,
        Bool.false_eq_true, ↓reduceIte, strictNat_eq, strictBT_eq, hdiv]
      rw [addAtFastInt_eq r (i / 2) v]

/-- Raw-primitive `ZGauss` arithmetic with zero typeclass indirection. -/
def zgAddFast (x y : ZGauss) : ZGauss := ⟨Int.add x.re y.re, Int.add x.im y.im⟩
def zgMulFast (x y : ZGauss) : ZGauss :=
  ⟨Int.sub (Int.mul x.re y.re) (Int.mul x.im y.im), Int.add (Int.mul x.re y.im) (Int.mul x.im y.re)⟩
def zgConjFast (x : ZGauss) : ZGauss := ⟨x.re, Int.neg x.im⟩

lemma zgAddFast_eq (x y : ZGauss) : zgAddFast x y = ZGauss.add x y := rfl
lemma zgMulFast_eq (x y : ZGauss) : zgMulFast x y = ZGauss.mul x y := rfl
lemma zgConjFast_eq (x : ZGauss) : zgConjFast x = ZGauss.conj x := rfl

/-- Strict O(d) `ZGauss`-valued `BT` point update. -/
def addAtFastGauss : {d : ℕ} → BT ZGauss d → Nat → ZGauss → BT ZGauss d
  | 0, .leaf cur, _, v => strictZGauss (zgAddFast cur v) BT.leaf
  | _ + 1, .node l r, i, v =>
    match Nat.mod i 2 with
    | 0 => strictNat (Nat.div i 2) fun i2 => strictBT (addAtFastGauss l i2 v) fun l' => .node l' r
    | _ => strictNat (Nat.div i 2) fun i2 => strictBT (addAtFastGauss r i2 v) fun r' => .node l r'

lemma addAtFastGauss_eq : ∀ {d : ℕ} (t : BT ZGauss d) (i : Nat) (v : ZGauss),
    addAtFastGauss t i v = t.addAt ZGauss.add i v
  | 0, .leaf cur, _, v => by
    dsimp only [addAtFastGauss, BT.addAt]
    rw [strictZGauss_eq, zgAddFast_eq]
  | _ + 1, .node l r, i, v => by
    have hmod : Nat.mod i 2 = i % 2 := rfl
    have hdiv : Nat.div i 2 = i / 2 := rfl
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · simp only [addAtFastGauss, BT.addAt, hmod, h0, beq_self_eq_true, ↓reduceIte, strictNat_eq,
        strictBT_eq, hdiv]
      rw [addAtFastGauss_eq l (i / 2) v]
    · simp only [addAtFastGauss, BT.addAt, hmod, h1, show ((1 : Nat) == 0) = false by decide,
        Bool.false_eq_true, ↓reduceIte, strictNat_eq, strictBT_eq, hdiv]
      rw [addAtFastGauss_eq r (i / 2) v]

/-! ### Section 3: Zero-Arithmetic `wbStepFast` & Direct 5-Digit Orbit Dispatch -/

/-- Pre-materialize `(pa, pa.inv, c)` for one WB-SOS term (`O(L)` with `L ≤ 120`). -/
def mkPreCs {R : Type} (blk : WB6Canon) (piIdx : Fin 720) (cs : List (Fin blk.rd × R)) :
    List (P6 × P6 × R) :=
  let piP6 := p6OfNat piIdx.1
  cs.map fun p =>
    let pa := piP6.comp (p6OfNat (blk.tauIdx p.1).1)
    (pa, pa.inv, p.2)

/-- Zero-arithmetic coordinate evaluator for all 6 canonical degree-6 Walled-Brauer blocks. -/
def wbStepFast : WB6Canon → P6 → P6 → Nat → Nat → Nat
  | .B51_1, pa, pb, ia, _ =>
    match ia with
    | 0 => pb.p1 | 1 => pa.p0 | 2 => pb.p2 | 3 => pb.p3 | 4 => pb.p4 | _ => pb.p5
  | .B42_1, pa, pb, ia, ib =>
    match ia with
    | 0 | 1 => match ib with | 0 => pb.p2 | _ => pa.p1
    | 2 => pa.p0 | 3 => pb.p3 | 4 => pb.p4 | _ => pb.p5
  | .B42_2, pa, pb, ia, ib =>
    match ia with
    | 0 | 1 => match ib with | 0 => pb.p2 | _ => pb.p3
    | 2 => pa.p0 | 3 => pa.p1 | 4 => pb.p4 | _ => pb.p5
  | .B33_1, pa, pb, ia, ib =>
    match ia with
    | 0 | 1 | 2 => match ib with | 0 => pb.p3 | 1 => pa.p1 | _ => pa.p2
    | 3 => pa.p0 | 4 => pb.p4 | _ => pb.p5
  | .B33_2, pa, pb, ia, ib =>
    match ia with
    | 0 | 1 | 2 => match ib with | 0 => pb.p3 | 1 => pb.p4 | _ => pa.p2
    | 3 => pa.p0 | 4 => pa.p1 | _ => pb.p5
  | .B33_3, pa, pb, ia, ib =>
    match ia with
    | 0 | 1 | 2 => match ib with | 0 => pb.p3 | 1 => pb.p4 | _ => pb.p5
    | 3 => pa.p0 | 4 => pa.p1 | _ => pa.p2

/-- Direct 5-digit orbit dispatch: skips `P6.lehmer` and 10-level `Nat.ble` trees completely. -/
def wbOrbFast (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon)
    (pa ipa pb ipb : P6) : Nat :=
  orb5
    (wbStepFast blk pa pb ipa.p0 ipb.p0)
    (wbStepFast blk pa pb ipa.p1 ipb.p1)
    (wbStepFast blk pa pb ipa.p2 ipb.p2)
    (wbStepFast blk pa pb ipa.p3 ipb.p3)
    (wbStepFast blk pa pb ipa.p4 ipb.p4)

private lemma wbStepFast_eq (blk : WB6Canon) (pa pb : P6) (ia ib : Nat)
    (hia : ia < 6) (hib : ib < 6) (hiff : ia < blk.k ↔ ib < blk.k) :
    wbStepFast blk pa pb ia ib =
      let r := if ia < blk.k then ib else ia
      let r' := if r < blk.t then r + blk.k else if blk.k ≤ r && r < blk.k + blk.t then r - blk.k else r
      if r' < blk.k then pa.get r' else pb.get r' := by
  cases blk <;> interval_cases ia <;> interval_cases ib <;>
    simp_all [wbStepFast, WB6Canon.k, WB6Canon.t, P6.get]

private lemma perm_inv_lt_iff_fast {k : ℕ} (σ : Equiv.Perm (Fin 6))
    (hσ : ∀ i : Fin 6, i.1 < k → (σ i).1 < k) (i : Fin 6) :
    (σ⁻¹ i).1 < k ↔ i.1 < k := by
  let S : Finset (Fin 6) := Finset.univ.filter fun j : Fin 6 => j.1 < k
  have himg : S.image σ ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ x (Finset.mem_filter.mp hx).2⟩
  have heq : S.image σ = S :=
    Finset.eq_of_subset_of_card_le himg (by rw [Finset.card_image_of_injective _ σ.injective])
  constructor
  · intro hi
    have hmem : σ⁻¹ i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hmem' : σ (σ⁻¹ i) ∈ S.image σ := Finset.mem_image_of_mem σ hmem
    have hcancel : σ (σ⁻¹ i) = i := by change (σ * σ⁻¹) i = i; rw [mul_inv_cancel]; rfl
    rw [heq, hcancel] at hmem'
    exact (Finset.mem_filter.mp hmem').2
  · intro hi
    have hmem : i ∈ S.image σ := by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hxi⟩
    have hinv : σ⁻¹ i = x := by rw [← hxi]; change (σ⁻¹ * σ) x = x; rw [inv_mul_cancel]; rfl
    rw [hinv]
    exact (Finset.mem_filter.mp hx).2

lemma wbOrbFast_eq {H : Subgroup (Equiv.Perm (Fin 6))} {norb d : ℕ}
    (O : OrbitData6 H norb d) (orb5 : Nat → Nat → Nat → Nat → Nat → Nat)
    (horb5 : ∀ k : Fin 720,
      orb5 (p6OfNat k.1).p0 (p6OfNat k.1).p1 (p6OfNat k.1).p2 (p6OfNat k.1).p3 (p6OfNat k.1).p4 =
        O.orb k.1)
    (blk : WB6Canon) (piIdx : Fin 720) (a b : Fin blk.rd) :
    let piP6 := p6OfNat piIdx.1
    let pa := piP6.comp (p6OfNat (blk.tauIdx a).1)
    let pb := piP6.comp (p6OfNat (blk.tauIdx b).1)
    wbOrbFast orb5 blk pa pa.inv pb pb.inv =
      O.orb (finOfPerm6 (perm6OfFin piIdx * blk.tbl a b * (perm6OfFin piIdx)⁻¹)).1 := by
  dsimp only
  set π := perm6OfFin piIdx
  have hpa : (p6OfNat piIdx.1).comp (p6OfNat (blk.tauIdx a).1) = P6.ofPerm (π * blk.tau a) := by
    rw [P6.ofPerm_mul, p6_ofPerm_perm6OfFin, WB6Canon.tau, p6_ofPerm_perm6OfFin]
  have hpb : (p6OfNat piIdx.1).comp (p6OfNat (blk.tauIdx b).1) = P6.ofPerm (π * blk.tau b) := by
    rw [P6.ofPerm_mul, p6_ofPerm_perm6OfFin, WB6Canon.tau, p6_ofPerm_perm6OfFin]
  rw [hpa, hpb]
  set pa := P6.ofPerm (π * blk.tau a)
  set pb := P6.ofPerm (π * blk.tau b)
  have hinv_a : pa.inv = P6.ofPerm (π * blk.tau a)⁻¹ := (p6_ofPerm_inv _).symm
  have hinv_b : pb.inv = P6.ofPerm (π * blk.tau b)⁻¹ := (p6_ofPerm_inv _).symm
  have hcoord : ∀ x : Fin 6,
      wbStepFast blk pa pb (pa.inv.get x.1) (pb.inv.get x.1) =
        (wbPairP6 blk.k blk.t pa pa.inv pb pb.inv).get x.1 := by
    intro x
    have hia : pa.inv.get x.1 < 6 := by rw [hinv_a, P6.get_ofPerm]; exact ((π * blk.tau a)⁻¹ x).2
    have hib : pb.inv.get x.1 < 6 := by rw [hinv_b, P6.get_ofPerm]; exact ((π * blk.tau b)⁻¹ x).2
    have hiff : pa.inv.get x.1 < blk.k ↔ pb.inv.get x.1 < blk.k := by
      rw [hinv_a, hinv_b, P6.get_ofPerm, P6.get_ofPerm, _root_.mul_inv_rev, _root_.mul_inv_rev,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        perm_inv_lt_iff_fast (blk.tau a) (blk.tau_pres a),
        perm_inv_lt_iff_fast (blk.tau b) (blk.tau_pres b)]
    rw [wbStepFast_eq blk pa pb (pa.inv.get x.1) (pb.inv.get x.1) hia hib hiff]
    fin_cases x <;> rfl
  have hpair : wbPairP6 blk.k blk.t pa pa.inv pb pb.inv =
      p6OfNat (finOfPerm6 (π * blk.tbl a b * π⁻¹)).1 := by
    rw [wbPairP6_eq blk.k blk.t blk.hk blk.ht blk.tau blk.tau_pres π a b,
      ← p6_ofPerm_perm6OfFin, perm6OfFin_finOfPerm6]
    rfl
  have h0 : wbStepFast blk pa pb pa.inv.p0 pb.inv.p0 =
      (p6OfNat (finOfPerm6 (π * blk.tbl a b * π⁻¹)).1).p0 := by
    simpa [P6.get, hpair] using hcoord 0
  have h1 : wbStepFast blk pa pb pa.inv.p1 pb.inv.p1 =
      (p6OfNat (finOfPerm6 (π * blk.tbl a b * π⁻¹)).1).p1 := by
    simpa [P6.get, hpair] using hcoord 1
  have h2 : wbStepFast blk pa pb pa.inv.p2 pb.inv.p2 =
      (p6OfNat (finOfPerm6 (π * blk.tbl a b * π⁻¹)).1).p2 := by
    simpa [P6.get, hpair] using hcoord 2
  have h3 : wbStepFast blk pa pb pa.inv.p3 pb.inv.p3 =
      (p6OfNat (finOfPerm6 (π * blk.tbl a b * π⁻¹)).1).p3 := by
    simpa [P6.get, hpair] using hcoord 3
  have h4 : wbStepFast blk pa pb pa.inv.p4 pb.inv.p4 =
      (p6OfNat (finOfPerm6 (π * blk.tbl a b * π⁻¹)).1).p4 := by
    simpa [P6.get, hpair] using hcoord 4
  unfold wbOrbFast
  rw [h0, h1, h2, h3, h4]
  exact horb5 (finOfPerm6 (π * blk.tbl a b * π⁻¹))

/-! ### Section 4: Strict Upper-Triangular Folds (`ℤ` Self-Inverse & `ZGauss`) -/

/-- Strict off-diagonal row fold for `ℤ` coefficients on self-inverse orbits (`O.invOrb = id`). -/
def foldRowIntSym {d : ℕ} (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon)
    (pa ipa : P6) (ca2 : ℤ) : List (P6 × P6 × ℤ) → BT ℤ d → BT ℤ d
  | [], acc => acc
  | (pb, ipb, cb) :: rest, acc =>
    strictNat (wbOrbFast orb5 blk pa ipa pb ipb) fun o =>
      strictInt (Int.mul ca2 cb) fun v =>
        strictBT (addAtFastInt acc o v) fun acc' =>
          foldRowIntSym orb5 blk pa ipa ca2 rest acc'

/-- Strict upper-triangular fold for `ℤ` coefficients on self-inverse orbits (`O.invOrb = id`). -/
def foldUpperIntSym {d : ℕ} (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon) :
    List (P6 × P6 × ℤ) → BT ℤ d → BT ℤ d
  | [], acc => acc
  | (pa, ipa, ca) :: rest, acc =>
    strictNat (wbOrbFast orb5 blk pa ipa pa ipa) fun o0 =>
      strictInt (Int.mul ca ca) fun v0 =>
        strictBT (addAtFastInt acc o0 v0) fun acc1 =>
          strictInt (Int.mul 2 ca) fun ca2 =>
            strictBT (foldRowIntSym orb5 blk pa ipa ca2 rest acc1) fun acc2 =>
              foldUpperIntSym orb5 blk rest acc2

/-- Evaluate one pre-materialized `ℤ` term on self-inverse orbits into `BT ℤ d`. -/
def evalPreCsIntSym {d : ℕ} (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon)
    (preCs : List (P6 × P6 × ℤ)) : BT ℤ d :=
  foldUpperIntSym orb5 blk preCs (BT.zero 0 d)

/-- Strict off-diagonal row fold for `ZGauss` coefficients with arbitrary `invOrb`. -/
def foldRowGauss {d : ℕ} (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (invOrb : Nat → Nat)
    (blk : WB6Canon) (pa ipa : P6) (conjCa : ZGauss) :
    List (P6 × P6 × ZGauss) → BT ZGauss d → BT ZGauss d
  | [], acc => acc
  | (pb, ipb, cb) :: rest, acc =>
    strictNat (wbOrbFast orb5 blk pa ipa pb ipb) fun o =>
      strictNat (invOrb o) fun o' =>
        strictZGauss (zgMulFast conjCa cb) fun v =>
          match Nat.beq o o' with
          | true =>
            strictZGauss (zgAddFast v (zgConjFast v)) fun vv =>
              strictBT (addAtFastGauss acc o vv) fun acc' =>
                foldRowGauss orb5 invOrb blk pa ipa conjCa rest acc'
          | false =>
            strictBT (addAtFastGauss acc o v) fun acc1 =>
              strictZGauss (zgConjFast v) fun cv =>
                strictBT (addAtFastGauss acc1 o' cv) fun acc2 =>
                  foldRowGauss orb5 invOrb blk pa ipa conjCa rest acc2

/-- Strict upper-triangular fold for `ZGauss` coefficients with arbitrary `invOrb`. -/
def foldUpperGauss {d : ℕ} (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (invOrb : Nat → Nat)
    (blk : WB6Canon) : List (P6 × P6 × ZGauss) → BT ZGauss d → BT ZGauss d
  | [], acc => acc
  | (pa, ipa, ca) :: rest, acc =>
    strictNat (wbOrbFast orb5 blk pa ipa pa ipa) fun o0 =>
      strictZGauss (zgConjFast ca) fun conjCa =>
        strictZGauss (zgMulFast conjCa ca) fun v0 =>
          strictBT (addAtFastGauss acc o0 v0) fun acc1 =>
            strictBT (foldRowGauss orb5 invOrb blk pa ipa conjCa rest acc1) fun acc2 =>
              foldUpperGauss orb5 invOrb blk rest acc2

/-- Evaluate one pre-materialized `ZGauss` term into `BT ZGauss d`. -/
def evalPreCsGauss {d : ℕ} (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (invOrb : Nat → Nat)
    (blk : WB6Canon) (preCs : List (P6 × P6 × ZGauss)) : BT ZGauss d :=
  foldUpperGauss orb5 invOrb blk preCs (BT.zero ZGauss.zero d)

/-! ### Section 5: Dot-Product Invariants & Single-Term Soundness -/

private lemma list_map_add_sum_fast {α : Type} (f g : α → ℂ) :
    ∀ l : List α, (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | x :: xs => by simp only [List.map_cons, List.sum_cons, list_map_add_sum_fast f g xs]; ring

private lemma sparse_double_sum_eq_fast {rd : ℕ} (cs : List (Fin rd × ℂ))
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

private lemma foldRowIntSym_dotC {d : ℕ}
    (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon) (val : Nat → ℂ)
    (pa ipa : P6) (ca : ℤ) (rest : List (P6 × P6 × ℤ))
    (hbound : ∀ q ∈ rest,
      wbOrbFast orb5 blk pa ipa q.1 q.2.1 < 2 ^ d ∧
      wbOrbFast orb5 blk q.1 q.2.1 pa ipa = wbOrbFast orb5 blk pa ipa q.1 q.2.1)
    (acc : BT ℤ d) :
    (foldRowIntSym orb5 blk pa ipa (Int.mul 2 ca) rest acc).dotC (fun x : ℤ => (x : ℂ)) val =
      acc.dotC (fun x : ℤ => (x : ℂ)) val +
        (rest.map fun q =>
          star (ca : ℂ) * (q.2.2 : ℂ) * val (wbOrbFast orb5 blk pa ipa q.1 q.2.1) +
          star (q.2.2 : ℂ) * (ca : ℂ) * val (wbOrbFast orb5 blk q.1 q.2.1 pa ipa)).sum := by
  induction rest generalizing acc with
  | nil => simp [foldRowIntSym]
  | cons q qs ih =>
    rcases q with ⟨pb, ipb, cb⟩
    have hq := hbound (pb, ipb, cb) (by simp)
    have hqs : ∀ x ∈ qs,
        wbOrbFast orb5 blk pa ipa x.1 x.2.1 < 2 ^ d ∧
        wbOrbFast orb5 blk x.1 x.2.1 pa ipa = wbOrbFast orb5 blk pa ipa x.1 x.2.1 :=
      fun x hx => hbound x (by simp [hx])
    dsimp only [foldRowIntSym]
    rw [strictNat_eq, strictInt_eq, strictBT_eq, addAtFastInt_eq]
    rw [ih hqs, BT.dotC_addAt (· + ·) (fun x : ℤ => (x : ℂ)) (fun x y => by simp) acc _ hq.1]
    simp only [List.map_cons, List.sum_cons, hq.2, Complex.star_def, map_intCast]
    have hmul2 : ((Int.mul (Int.mul 2 ca) cb : ℤ) : ℂ) = 2 * (ca : ℂ) * (cb : ℂ) := by
      change (((2 * ca) * cb : ℤ) : ℂ) = _
      push_cast; ring
    rw [hmul2]; ring

private lemma foldUpperIntSym_dotC {d : ℕ}
    (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB6Canon) (val : Nat → ℂ)
    (l : List (P6 × P6 × ℤ))
    (hbound : ∀ p ∈ l, ∀ q ∈ l,
      wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1 < 2 ^ d ∧
      wbOrbFast orb5 blk q.1 q.2.1 p.1 p.2.1 = wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1)
    (acc : BT ℤ d) :
    (foldUpperIntSym orb5 blk l acc).dotC (fun x : ℤ => (x : ℂ)) val =
      acc.dotC (fun x : ℤ => (x : ℂ)) val +
        (l.map fun p => (l.map fun q =>
          star (p.2.2 : ℂ) * (q.2.2 : ℂ) * val (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1)).sum).sum := by
  induction l generalizing acc with
  | nil => simp [foldUpperIntSym]
  | cons p rest ih =>
    rcases p with ⟨pa, ipa, ca⟩
    have hpp := hbound (pa, ipa, ca) (by simp) (pa, ipa, ca) (by simp)
    have hrest : ∀ x ∈ rest, ∀ y ∈ rest,
        wbOrbFast orb5 blk x.1 x.2.1 y.1 y.2.1 < 2 ^ d ∧
        wbOrbFast orb5 blk y.1 y.2.1 x.1 x.2.1 = wbOrbFast orb5 blk x.1 x.2.1 y.1 y.2.1 :=
      fun x hx y hy => hbound x (by simp [hx]) y (by simp [hy])
    have hrow : ∀ q ∈ rest,
        wbOrbFast orb5 blk pa ipa q.1 q.2.1 < 2 ^ d ∧
        wbOrbFast orb5 blk q.1 q.2.1 pa ipa = wbOrbFast orb5 blk pa ipa q.1 q.2.1 :=
      fun q hq => hbound (pa, ipa, ca) (by simp) q (by simp [hq])
    dsimp only [foldUpperIntSym]
    rw [strictNat_eq, strictInt_eq, strictBT_eq, strictInt_eq, strictBT_eq, addAtFastInt_eq]
    rw [ih hrest, foldRowIntSym_dotC orb5 blk val pa ipa ca rest hrow,
      BT.dotC_addAt (· + ·) (fun x : ℤ => (x : ℂ)) (fun x y => by simp) acc _ hpp.1]
    simp only [List.map_cons, List.sum_cons, Complex.star_def, map_intCast]
    have hsq : ((Int.mul ca ca : ℤ) : ℂ) = (ca : ℂ) * (ca : ℂ) := by
      change ((ca * ca : ℤ) : ℂ) = _; push_cast; rfl
    rw [hsq]
    rw [list_map_add_sum_fast
      (fun q : P6 × P6 × ℤ => (ca : ℂ) * (q.2.2 : ℂ) * val (wbOrbFast orb5 blk pa ipa q.1 q.2.1))
      (fun q : P6 × P6 × ℤ => (q.2.2 : ℂ) * (ca : ℂ) * val (wbOrbFast orb5 blk q.1 q.2.1 pa ipa)) rest]
    rw [list_map_add_sum_fast
      (fun x : P6 × P6 × ℤ => (x.2.2 : ℂ) * (ca : ℂ) * val (wbOrbFast orb5 blk x.1 x.2.1 pa ipa))
      (fun x : P6 × P6 × ℤ => (rest.map fun y => (x.2.2 : ℂ) * (y.2.2 : ℂ) *
        val (wbOrbFast orb5 blk x.1 x.2.1 y.1 y.2.1)).sum) rest]
    ring

private lemma foldRowGauss_dotC {d : ℕ}
    (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (invOrb : Nat → Nat) (blk : WB6Canon)
    (val : Nat → ℂ) (pa ipa : P6) (ca : ZGauss) (rest : List (P6 × P6 × ZGauss))
    (hbound : ∀ q ∈ rest,
      wbOrbFast orb5 blk pa ipa q.1 q.2.1 < 2 ^ d ∧
      invOrb (wbOrbFast orb5 blk pa ipa q.1 q.2.1) < 2 ^ d ∧
      wbOrbFast orb5 blk q.1 q.2.1 pa ipa = invOrb (wbOrbFast orb5 blk pa ipa q.1 q.2.1))
    (acc : BT ZGauss d) :
    (foldRowGauss orb5 invOrb blk pa ipa (zgConjFast ca) rest acc).dotC ZGauss.toC val =
      acc.dotC ZGauss.toC val +
        (rest.map fun q =>
          star ca.toC * q.2.2.toC * val (wbOrbFast orb5 blk pa ipa q.1 q.2.1) +
          star q.2.2.toC * ca.toC * val (wbOrbFast orb5 blk q.1 q.2.1 pa ipa)).sum := by
  induction rest generalizing acc with
  | nil => simp [foldRowGauss]
  | cons q qs ih =>
    rcases q with ⟨pb, ipb, cb⟩
    have hq := hbound (pb, ipb, cb) (by simp)
    have hqs : ∀ x ∈ qs,
        wbOrbFast orb5 blk pa ipa x.1 x.2.1 < 2 ^ d ∧
        invOrb (wbOrbFast orb5 blk pa ipa x.1 x.2.1) < 2 ^ d ∧
        wbOrbFast orb5 blk x.1 x.2.1 pa ipa = invOrb (wbOrbFast orb5 blk pa ipa x.1 x.2.1) :=
      fun x hx => hbound x (by simp [hx])
    dsimp only [foldRowGauss]
    rw [strictNat_eq, strictNat_eq, strictZGauss_eq]
    set o := wbOrbFast orb5 blk pa ipa pb ipb
    set o' := invOrb o
    set v := zgMulFast (zgConjFast ca) cb
    have hv : v.toC = star ca.toC * cb.toC := by
      dsimp only [v]; rw [zgMulFast_eq, zgConjFast_eq, ZGauss.toC_mul, ZGauss.toC_conj]
    have hcv : (zgConjFast v).toC = star cb.toC * ca.toC := by
      rw [zgConjFast_eq, ZGauss.toC_conj, hv, star_mul', star_star, mul_comm]
    by_cases heq : o = o'
    · have ht : Nat.beq o o' = true := by rw [heq]; exact Nat.beq_refl o'
      rw [ht]; dsimp only
      rw [strictZGauss_eq, strictBT_eq, addAtFastGauss_eq, ih hqs,
        BT.dotC_addAt ZGauss.add ZGauss.toC ZGauss.toC_add acc o hq.1,
        zgAddFast_eq, ZGauss.toC_add, hv, hcv]
      simp only [List.map_cons, List.sum_cons, hq.2.2, ← heq]; ring
    · have hf : Nat.beq o o' = false := by
        cases h : Nat.beq o o'
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) heq
      rw [hf]; dsimp only
      rw [strictBT_eq, strictZGauss_eq, strictBT_eq, addAtFastGauss_eq, addAtFastGauss_eq,
        ih hqs, BT.dotC_addAt ZGauss.add ZGauss.toC ZGauss.toC_add _ o' hq.2.1,
        BT.dotC_addAt ZGauss.add ZGauss.toC ZGauss.toC_add acc o hq.1, hv, hcv]
      simp only [List.map_cons, List.sum_cons, hq.2.2]; ring

private lemma foldUpperGauss_dotC {d : ℕ}
    (orb5 : Nat → Nat → Nat → Nat → Nat → Nat) (invOrb : Nat → Nat) (blk : WB6Canon)
    (val : Nat → ℂ) (l : List (P6 × P6 × ZGauss))
    (hbound : ∀ p ∈ l, ∀ q ∈ l,
      wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1 < 2 ^ d ∧
      invOrb (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1) < 2 ^ d ∧
      wbOrbFast orb5 blk q.1 q.2.1 p.1 p.2.1 = invOrb (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1))
    (acc : BT ZGauss d) :
    (foldUpperGauss orb5 invOrb blk l acc).dotC ZGauss.toC val =
      acc.dotC ZGauss.toC val +
        (l.map fun p => (l.map fun q =>
          star p.2.2.toC * q.2.2.toC * val (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1)).sum).sum := by
  induction l generalizing acc with
  | nil => simp [foldUpperGauss]
  | cons p rest ih =>
    rcases p with ⟨pa, ipa, ca⟩
    have hpp := hbound (pa, ipa, ca) (by simp) (pa, ipa, ca) (by simp)
    have hrest : ∀ x ∈ rest, ∀ y ∈ rest,
        wbOrbFast orb5 blk x.1 x.2.1 y.1 y.2.1 < 2 ^ d ∧
        invOrb (wbOrbFast orb5 blk x.1 x.2.1 y.1 y.2.1) < 2 ^ d ∧
        wbOrbFast orb5 blk y.1 y.2.1 x.1 x.2.1 = invOrb (wbOrbFast orb5 blk x.1 x.2.1 y.1 y.2.1) :=
      fun x hx y hy => hbound x (by simp [hx]) y (by simp [hy])
    have hrow : ∀ q ∈ rest,
        wbOrbFast orb5 blk pa ipa q.1 q.2.1 < 2 ^ d ∧
        invOrb (wbOrbFast orb5 blk pa ipa q.1 q.2.1) < 2 ^ d ∧
        wbOrbFast orb5 blk q.1 q.2.1 pa ipa = invOrb (wbOrbFast orb5 blk pa ipa q.1 q.2.1) :=
      fun q hq => hbound (pa, ipa, ca) (by simp) q (by simp [hq])
    dsimp only [foldUpperGauss]
    rw [strictNat_eq, strictZGauss_eq, strictZGauss_eq, strictBT_eq, strictBT_eq, addAtFastGauss_eq]
    rw [ih hrest, foldRowGauss_dotC orb5 invOrb blk val pa ipa ca rest hrow,
      BT.dotC_addAt ZGauss.add ZGauss.toC ZGauss.toC_add acc _ hpp.1,
      zgMulFast_eq, zgConjFast_eq, ZGauss.toC_mul, ZGauss.toC_conj]
    simp only [List.map_cons, List.sum_cons]
    rw [list_map_add_sum_fast
      (fun q : P6 × P6 × ZGauss => star ca.toC * q.2.2.toC * val (wbOrbFast orb5 blk pa ipa q.1 q.2.1))
      (fun q : P6 × P6 × ZGauss => star q.2.2.toC * ca.toC * val (wbOrbFast orb5 blk q.1 q.2.1 pa ipa)) rest]
    rw [list_map_add_sum_fast
      (fun x : P6 × P6 × ZGauss => star x.2.2.toC * ca.toC * val (wbOrbFast orb5 blk x.1 x.2.1 pa ipa))
      (fun x : P6 × P6 × ZGauss => (rest.map fun y => star x.2.2.toC * y.2.2.toC *
        val (wbOrbFast orb5 blk x.1 x.2.1 y.1 y.2.1)).sum) rest]
    ring

/-! ### Section 6: Orbit-Sum Nonnegativity Bridge & Combining Theorems -/

open scoped Classical in
/-- `H`-conjugacy orbit sum `orbSum6 O A c = ∑_{g ∈ H} permProd A (g * rep(c) * g⁻¹)`. -/
noncomputable def orbSum6 {H : Subgroup (Equiv.Perm (Fin 6))} {norb d : ℕ}
    (O : OrbitData6 H norb d) (A : Matrix (Fin 6) (Fin 6) ℂ) (c : Nat) : ℂ :=
  if h : c < norb then ∑ g : H, permProd A (g.1 * perm6OfFin (O.rep ⟨c, h⟩) * g.1⁻¹) else 0

open scoped Classical in
private lemma orbSum6_eq {H : Subgroup (Equiv.Perm (Fin 6))} {norb d : ℕ}
    (O : OrbitData6 H norb d) (A : Matrix (Fin 6) (Fin 6) ℂ) (k : Fin 720) :
    ∑ g : H, permProd A (g.1 * perm6OfFin k * g.1⁻¹) = orbSum6 O A (O.orb k.1) := by
  have hlt : O.orb k.1 < norb := O.orb_lt k
  simp only [orbSum6, dif_pos hlt]
  let h0 : H := ⟨perm6OfFin (O.toRep k), O.toRep_mem k⟩
  refine (Fintype.sum_equiv (Equiv.mulRight h0⁻¹) _ _ fun g => ?_).symm
  change permProd A (g.1 * perm6OfFin (O.rep ⟨O.orb k.1, hlt⟩) * g.1⁻¹) =
    permProd A ((g * h0⁻¹).1 * perm6OfFin k * (g * h0⁻¹).1⁻¹)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, h0]
  rw [← O.toRep_conj k]
  apply congrArg (permProd A)
  group

open scoped Classical in
/-- **Single-term soundness (`ℤ`, self-inverse orbits):**
proves `0 ≤ (resBT.dotC (fun x : ℤ => (x : ℂ)) (orbSum6 O A)).re` from a single fast `by decide` check! -/
theorem termIntSym_dotC_nonneg {H : Subgroup (Equiv.Perm (Fin 6))} {norb d : ℕ}
    (O : OrbitData6 H norb d)
    (hinv : ∀ c : Fin norb, O.invOrb c.1 = c.1)
    (orb5 : Nat → Nat → Nat → Nat → Nat → Nat)
    (horb5 : ∀ k : Fin 720,
      orb5 (p6OfNat k.1).p0 (p6OfNat k.1).p1 (p6OfNat k.1).p2 (p6OfNat k.1).p3 (p6OfNat k.1).p4 =
        O.orb k.1)
    (blk : WB6Canon) (piIdx : Fin 720) (cs : List (Fin blk.rd × ℤ))
    (preCs : List (P6 × P6 × ℤ)) (hpre : mkPreCs blk piIdx cs = preCs)
    (resBT : BT ℤ d) (hbt : evalPreCsIntSym (d := d) orb5 blk preCs = resBT)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (resBT.dotC (fun x : ℤ => (x : ℂ)) (orbSum6 O A)).re := by
  subst hbt; subst hpre
  unfold evalPreCsIntSym
  have hbd : ∀ p ∈ mkPreCs blk piIdx cs, ∀ q ∈ mkPreCs blk piIdx cs,
      wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1 < 2 ^ d ∧
      wbOrbFast orb5 blk q.1 q.2.1 p.1 p.2.1 = wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1 := by
    intro p hp q hq
    rcases List.mem_map.mp hp with ⟨⟨a, ca⟩, _, rfl⟩
    rcases List.mem_map.mp hq with ⟨⟨b, cb⟩, _, rfl⟩
    dsimp only
    rw [wbOrbFast_eq O orb5 horb5 blk piIdx a b, wbOrbFast_eq O orb5 horb5 blk piIdx b a]
    let k_ab := finOfPerm6 (perm6OfFin piIdx * blk.tbl a b * (perm6OfFin piIdx)⁻¹)
    have hlt : O.orb k_ab.1 < norb := O.orb_lt k_ab
    refine ⟨lt_of_lt_of_le hlt O.hnorb, ?_⟩
    have hinv_ab :
        perm6OfFin piIdx * blk.tbl b a * (perm6OfFin piIdx)⁻¹ = (perm6OfFin k_ab)⁻¹ := by
      dsimp only [k_ab]; rw [perm6OfFin_finOfPerm6, ← blk.tbl_inv a b]; group
    rw [hinv_ab, O.invOrb_spec k_ab, hinv ⟨O.orb k_ab.1, hlt⟩]
  rw [foldUpperIntSym_dotC orb5 blk (orbSum6 O A) _ hbd,
    BT.dotC_zero (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp), zero_add]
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
    rw [wbOrbFast_eq O orb5 horb5 blk piIdx p.1 q.1, ← orbSum6_eq O A]
    congr 1; refine Finset.sum_congr rfl fun g _ => ?_
    rw [perm6OfFin_finOfPerm6]; apply congrArg (permProd A); group
  rw [hmap, sparse_double_sum_eq_fast (cs.map fun p => (p.1, (p.2 : ℂ))) fPair]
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

open scoped Classical in
/-- **Single-term soundness (`ZGauss`, general `invOrb`):**
proves `0 ≤ (resBT.dotC ZGauss.toC (orbSum6 O A)).re` from a single fast `by decide` check! -/
theorem termGauss_dotC_nonneg {H : Subgroup (Equiv.Perm (Fin 6))} {norb d : ℕ}
    (O : OrbitData6 H norb d)
    (orb5 : Nat → Nat → Nat → Nat → Nat → Nat)
    (horb5 : ∀ k : Fin 720,
      orb5 (p6OfNat k.1).p0 (p6OfNat k.1).p1 (p6OfNat k.1).p2 (p6OfNat k.1).p3 (p6OfNat k.1).p4 =
        O.orb k.1)
    (invOrbFast : Nat → Nat)
    (hinvFast : ∀ c : Fin norb, invOrbFast c.1 = O.invOrb c.1)
    (blk : WB6Canon) (piIdx : Fin 720) (cs : List (Fin blk.rd × ZGauss))
    (preCs : List (P6 × P6 × ZGauss)) (hpre : mkPreCs blk piIdx cs = preCs)
    (resBT : BT ZGauss d) (hbt : evalPreCsGauss (d := d) orb5 invOrbFast blk preCs = resBT)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    0 ≤ (resBT.dotC ZGauss.toC (orbSum6 O A)).re := by
  subst hbt; subst hpre
  unfold evalPreCsGauss
  have hbd : ∀ p ∈ mkPreCs blk piIdx cs, ∀ q ∈ mkPreCs blk piIdx cs,
      wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1 < 2 ^ d ∧
      invOrbFast (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1) < 2 ^ d ∧
      wbOrbFast orb5 blk q.1 q.2.1 p.1 p.2.1 = invOrbFast (wbOrbFast orb5 blk p.1 p.2.1 q.1 q.2.1) := by
    intro p hp q hq
    rcases List.mem_map.mp hp with ⟨⟨a, ca⟩, _, rfl⟩
    rcases List.mem_map.mp hq with ⟨⟨b, cb⟩, _, rfl⟩
    dsimp only
    rw [wbOrbFast_eq O orb5 horb5 blk piIdx a b, wbOrbFast_eq O orb5 horb5 blk piIdx b a]
    let k_ab := finOfPerm6 (perm6OfFin piIdx * blk.tbl a b * (perm6OfFin piIdx)⁻¹)
    have hlt : O.orb k_ab.1 < norb := O.orb_lt k_ab
    have hif : invOrbFast (O.orb k_ab.1) = O.invOrb (O.orb k_ab.1) := hinvFast ⟨O.orb k_ab.1, hlt⟩
    rw [hif]
    have hlt' : O.invOrb (O.orb k_ab.1) < norb := O.invOrb_lt ⟨O.orb k_ab.1, hlt⟩
    refine ⟨lt_of_lt_of_le hlt O.hnorb, lt_of_lt_of_le hlt' O.hnorb, ?_⟩
    have hinv_ab :
        perm6OfFin piIdx * blk.tbl b a * (perm6OfFin piIdx)⁻¹ = (perm6OfFin k_ab)⁻¹ := by
      dsimp only [k_ab]; rw [perm6OfFin_finOfPerm6, ← blk.tbl_inv a b]; group
    rw [hinv_ab, O.invOrb_spec k_ab]
  rw [foldUpperGauss_dotC orb5 invOrbFast blk (orbSum6 O A) _ hbd,
    BT.dotC_zero ZGauss.zero ZGauss.toC ZGauss.toC_zero, zero_add]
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
    rw [wbOrbFast_eq O orb5 horb5 blk piIdx p.1 q.1, ← orbSum6_eq O A]
    congr 1; refine Finset.sum_congr rfl fun g _ => ?_
    rw [perm6OfFin_finOfPerm6]; apply congrArg (permProd A); group
  rw [hmap, sparse_double_sum_eq_fast (cs.map fun p => (p.1, p.2.toC)) fPair]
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

/-! ### Section 7: Composable Weighted-BT Sum & Dual Orbit-Sum Bridge -/

/-- Sum weighted `BT` trees (`∑ (w_i, bt_i) ↦ ∑ scale w_i bt_i`). -/
def sumWeightedBT {W R_in R_out : Type} {d : ℕ}
    (z_out : R_out) (add_out : R_out → R_out → R_out) (scale : W → R_in → R_out) :
    List (W × BT R_in d) → BT R_out d
  | [] => BT.zero z_out d
  | (w, bt) :: rest => BT.zipWith add_out (bt.map (scale w)) (sumWeightedBT z_out add_out scale rest)

open scoped Classical in
/-- Any nonnegative linear combination of nonnegative-dotC `BT`s has nonnegative dotC! -/
theorem sumWeightedBT_dotC_nonneg {W R_in R_out : Type} {d : ℕ}
    (toC_in : R_in → ℂ) (z_out : R_out) (add_out : R_out → R_out → R_out) (toC_out : R_out → ℂ)
    (hz : toC_out z_out = 0) (hadd : ∀ x y, toC_out (add_out x y) = toC_out x + toC_out y)
    (wToR : W → ℝ) (scale : W → R_in → R_out)
    (hscale : ∀ w x, toC_out (scale w x) = (wToR w : ℂ) * toC_in x)
    (val : Nat → ℂ) (items : List (W × BT R_in d))
    (hw : ∀ p ∈ items, 0 ≤ wToR p.1)
    (hbt : ∀ p ∈ items, 0 ≤ (p.2.dotC toC_in val).re) :
    0 ≤ ((sumWeightedBT z_out add_out scale items).dotC toC_out val).re := by
  induction items with
  | nil =>
    simp [sumWeightedBT, BT.dotC_zero z_out toC_out hz]
  | cons p ps ih =>
    dsimp only [sumWeightedBT]
    rw [BT.dotC_zipWith_add add_out toC_out hadd, Complex.add_re,
      BT.dotC_map_scale (scale p.1) toC_in toC_out (wToR p.1 : ℂ) (hscale p.1),
      Complex.re_ofReal_mul]
    exact add_nonneg
      (mul_nonneg (hw p (by simp)) (hbt p (by simp)))
      (ih (fun q hq => hw q (by simp [hq])) (fun q hq => hbt q (by simp [hq])))

open scoped Classical in
/-- **Universal Dual Orbit-Sum Bridge from ANY nonnegative `BT`!** -/
theorem cert6_of_bt_nonneg {H : Subgroup (Equiv.Perm (Fin 6))} {norb d : ℕ}
    {R_out : Type} (O : OrbitData6 H norb d)
    (toC_out : R_out → ℂ) (certBT : BT R_out d)
    (targetScaled : Fin norb → R_out) (targetOrb : Fin norb → ℂ)
    (htarg : ∀ c : Fin norb, toC_out (targetScaled c) = (O.orbSize c : ℂ) * targetOrb c)
    (hcheck : ∀ c : Fin norb, certBT.get c.1 = targetScaled c)
    {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hbt_nonneg : 0 ≤ (certBT.dotC toC_out (orbSum6 O A)).re) :
    0 ≤ (∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k)).re := by
  have hlhs_eq :
      (Fintype.card H : ℂ) *
        ∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k) =
      certBT.dotC toC_out (orbSum6 O A) := by
    have h1 :
        (Fintype.card H : ℂ) *
          ∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k) =
        ∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * orbSum6 O A (O.orb k.1) := by
      calc
        (Fintype.card H : ℂ) *
            ∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k)
            = ∑ _g : H, ∑ k : Fin 720,
                targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ g : H, ∑ k : Fin 720,
              targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (g.1 * perm6OfFin k * g.1⁻¹) := by
              refine Finset.sum_congr rfl fun g _ => ?_
              calc
                ∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k)
                    = ∑ k : Fin 720,
                        targetOrb ⟨O.orb (finOfPerm6 (perm6OfFin k)).1, O.orb_lt _⟩ *
                          permProd A (perm6OfFin k) :=
                      Finset.sum_congr rfl fun k _ => by simp only [finOfPerm6_perm6OfFin]
                _ = ∑ k : Fin 720,
                        targetOrb ⟨O.orb (finOfPerm6 (g.1 * perm6OfFin k * g.1⁻¹)).1, O.orb_lt _⟩ *
                          permProd A (g.1 * perm6OfFin k * g.1⁻¹) :=
                      (perm6_conj_sum_equiv g.1 (fun σ =>
                        targetOrb ⟨O.orb (finOfPerm6 σ).1, O.orb_lt _⟩ * permProd A σ)).symm
                _ = ∑ k : Fin 720,
                        targetOrb ⟨O.orb k.1, O.orb_lt k⟩ *
                          permProd A (g.1 * perm6OfFin k * g.1⁻¹) := by
                      refine Finset.sum_congr rfl fun k _ => ?_
                      have hfin : (⟨O.orb (finOfPerm6 (g.1 * perm6OfFin k * g.1⁻¹)).1,
                          O.orb_lt _⟩ : Fin norb) = ⟨O.orb k.1, O.orb_lt k⟩ := Fin.ext (O.orb_conj_inv g k)
                      rw [hfin]
        _ = ∑ k : Fin 720, ∑ g : H,
              targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (g.1 * perm6OfFin k * g.1⁻¹) :=
              Finset.sum_comm
        _ = ∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * orbSum6 O A (O.orb k.1) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.mul_sum, orbSum6_eq O A k]
    rw [h1]
    have h2 :
        ∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * orbSum6 O A (O.orb k.1) =
        ∑ c : Fin norb, toC_out (targetScaled c) * orbSum6 O A c.1 := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun k : Fin 720 => (⟨O.orb k.1, O.orb_lt k⟩ : Fin norb))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hfilt :
          Finset.univ.filter (fun k : Fin 720 => (⟨O.orb k.1, O.orb_lt k⟩ : Fin norb) = c) =
          Finset.univ.filter (fun k : Fin 720 => O.orb k.1 = c.1) := by
        ext k; simp [Fin.ext_iff]
      rw [hfilt]
      have hconst :
          ∑ k ∈ Finset.univ.filter (fun k : Fin 720 => O.orb k.1 = c.1),
            targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * orbSum6 O A (O.orb k.1) =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin 720 => O.orb k.1 = c.1),
            (targetOrb c * orbSum6 O A c.1) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkc : O.orb k.1 = c.1 := (Finset.mem_filter.mp hk).2
        have hkf : (⟨O.orb k.1, O.orb_lt k⟩ : Fin norb) = c := Fin.ext hkc
        rw [hkf, hkc]
      rw [hconst, Finset.sum_const, O.orbSize_spec c, nsmul_eq_mul, htarg c]
      ring
    rw [h2]
    unfold BT.dotC
    have hsplit :
        ∑ i : Fin (2 ^ d), toC_out (certBT.get i.1) * orbSum6 O A i.1 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ d) => i.1 < norb),
          toC_out (certBT.get i.1) * orbSum6 O A i.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 < norb
      · simp [hi]
      · simp [hi, orbSum6]
    rw [hsplit]
    refine Finset.sum_bij (fun c _ => ⟨c.1, lt_of_lt_of_le c.2 O.hnorb⟩) ?_ ?_ ?_ ?_
    · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩
    · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
    · intro i hi
      have hilt : i.1 < norb := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.1, hilt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro c _; rw [hcheck c]
  rw [← hlhs_eq] at hbt_nonneg
  have hre : ((Fintype.card H : ℂ) *
      ∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k)).re =
      (Fintype.card H : ℝ) *
      (∑ k : Fin 720, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm6OfFin k)).re := by
    simp
  rw [hre] at hbt_nonneg
  have hcard_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by positivity
  exact nonneg_of_mul_nonneg_right hbt_nonneg hcard_pos

/-- Fast `ℤ`-weighted chunk/master accumulator (`sumWeightedBT` specialized to `ℕ × BT ℤ d`). -/
def sumWeightedInt {d : ℕ} (items : List (ℕ × BT ℤ d)) : BT ℤ d :=
  sumWeightedBT (0 : ℤ) (· + ·) (fun (w : ℕ) (x : ℤ) => (w : ℤ) * x) items

/-- Fast `ZSqrt5`-weighted accumulator (`sumWeightedBT` specialized to `ZSqrt5 × BT ℤ d`). -/
def sumWeightedSqrt5 {d : ℕ} (items : List (ZSqrt5 × BT ℤ d)) : BT ZSqrt5 d :=
  sumWeightedBT ZSqrt5.zero ZSqrt5.add (fun (w : ZSqrt5) (x : ℤ) => ZSqrt5.smulInt x w) items

/-- Fast `ZGauss`-weighted accumulator (`sumWeightedBT` specialized to `ℕ × BT ZGauss d`). -/
def sumWeightedGauss {d : ℕ} (items : List (ℕ × BT ZGauss d)) : BT ZGauss d :=
  sumWeightedBT ZGauss.zero ZGauss.add (fun (w : ℕ) (x : ZGauss) => ZGauss.smulInt (w : ℤ) x) items

open scoped Classical in
theorem sumWeightedInt_dotC_nonneg {H : Subgroup (Equiv.Perm (Fin 6))} {norb d : ℕ}
    (O : OrbitData6 H norb d) {A : Matrix (Fin 6) (Fin 6) ℂ}
    (items : List (ℕ × BT ℤ d))
    (hbt : ∀ p ∈ items, 0 ≤ (p.2.dotC (fun x : ℤ => (x : ℂ)) (orbSum6 O A)).re) :
    0 ≤ ((sumWeightedInt items).dotC (fun x : ℤ => (x : ℂ)) (orbSum6 O A)).re :=
  sumWeightedBT_dotC_nonneg (fun x : ℤ => (x : ℂ)) (0 : ℤ) (· + ·) (fun x : ℤ => (x : ℂ))
    (by simp) (fun x y => by simp) (fun w : ℕ => (w : ℝ)) (fun (w : ℕ) (x : ℤ) => (w : ℤ) * x)
    (fun w x => by simp) (orbSum6 O A) items (fun p _ => Nat.cast_nonneg p.1) hbt

open scoped Classical in
theorem sumWeightedSqrt5_dotC_nonneg {H : Subgroup (Equiv.Perm (Fin 6))} {norb d : ℕ}
    (O : OrbitData6 H norb d) {A : Matrix (Fin 6) (Fin 6) ℂ}
    (items : List (ZSqrt5 × BT ℤ d))
    (hwpos : (items.all fun p => p.1.isPos) = true)
    (hbt : ∀ p ∈ items, 0 ≤ (p.2.dotC (fun x : ℤ => (x : ℂ)) (orbSum6 O A)).re) :
    0 ≤ ((sumWeightedSqrt5 items).dotC ZSqrt5.toC (orbSum6 O A)).re :=
  sumWeightedBT_dotC_nonneg (fun x : ℤ => (x : ℂ)) ZSqrt5.zero ZSqrt5.add ZSqrt5.toC
    ZSqrt5.toC_zero ZSqrt5.toC_add ZSqrt5.toR (fun w x => ZSqrt5.smulInt x w)
    (fun w x => by rw [ZSqrt5.toC_smulInt, mul_comm]; rfl) (orbSum6 O A) items
    (fun p hp => ZSqrt5.toR_nonneg_of_isPos (List.all_eq_true.mp hwpos p hp)) hbt

open scoped Classical in
theorem sumWeightedGauss_dotC_nonneg {H : Subgroup (Equiv.Perm (Fin 6))} {norb d : ℕ}
    (O : OrbitData6 H norb d) {A : Matrix (Fin 6) (Fin 6) ℂ}
    (items : List (ℕ × BT ZGauss d))
    (hbt : ∀ p ∈ items, 0 ≤ (p.2.dotC ZGauss.toC (orbSum6 O A)).re) :
    0 ≤ ((sumWeightedGauss items).dotC ZGauss.toC (orbSum6 O A)).re :=
  sumWeightedBT_dotC_nonneg ZGauss.toC ZGauss.zero ZGauss.add ZGauss.toC
    ZGauss.toC_zero ZGauss.toC_add (fun w : ℕ => (w : ℝ))
    (fun (w : ℕ) (x : ZGauss) => ZGauss.smulInt (w : ℤ) x)
    (fun w x => by rw [ZGauss.toC_smulInt]; simp) (orbSum6 O A) items
    (fun p _ => Nat.cast_nonneg p.1) hbt

end LiebOrder6
