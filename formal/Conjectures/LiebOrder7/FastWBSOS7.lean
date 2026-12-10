import Conjectures.LiebOrder7.Defs7

/-!
# Fast Pure-Kernel Degree-7 Walled-Brauer SOS Engine (`Conjectures.LiebOrder7.FastWBSOS7`)

Call-by-value strict kernel evaluator for degree-7 WB-SOS certificates over `ℤ`, `ZOmega`, and `ZBeta7`:
1. `mkPreCs7 blk piIdx cs` pre-materializes `(pa, pa.inv, c)` once per term (`O(L)`).
2. Zero-arithmetic, zero-`ite`, zero-`Decidable` `wbStepFast7` + direct 6-digit `orb6` dispatch.
3. Strictly forced upper-triangular evaluators (`evalPreCsIntSym7`, `evalPreCsIntGen7`,
   `evalPreCsOmegaFast7`, `evalPreCsBeta7Fast7`) using 1 `addAtFast` per off-diagonal pair
   plus an O(norb) post-symmetrizer over `BT`.
4. Weighted-BT combinators (`sumWeightedInt7`, `sumWeightedOmega7`, `sumWeightedBeta7`) and
   `cert7_of_bt_nonneg` connecting directly into `Defs7.OrbitData7` and `Defs7.WB7Canon.sos_nonneg`.

100% pure Lean 4 kernel proofs — ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5 LiebOrder6

namespace LiebOrder7

/-! ### Section 1: Strict Ring Combinators (`ZOmega` & `ZBeta7`) and `BT` Accumulators -/

/-- Force a `ZOmega` to literal integer components before passing to `f`. -/
def strictZOmega {α : Type} (z : ZOmega) (f : ZOmega → α) : α :=
  match z with
  | ⟨a, b⟩ => strictInt a fun a' => strictInt b fun b' => f ⟨a', b'⟩

lemma strictZOmega_eq {α : Type} (z : ZOmega) (f : ZOmega → α) : strictZOmega z f = f z := by
  rcases z with ⟨a, b⟩
  dsimp only [strictZOmega]
  rw [strictInt_eq, strictInt_eq]

def zoAddFast (x y : ZOmega) : ZOmega := ⟨Int.add x.a y.a, Int.add x.b y.b⟩
def zoMulFast (x y : ZOmega) : ZOmega :=
  ⟨Int.sub (Int.mul x.a y.a) (Int.mul x.b y.b),
   Int.sub (Int.add (Int.mul x.a y.b) (Int.mul x.b y.a)) (Int.mul x.b y.b)⟩
def zoConjFast (x : ZOmega) : ZOmega := ⟨Int.sub x.a x.b, Int.neg x.b⟩

lemma zoAddFast_eq (x y : ZOmega) : zoAddFast x y = ZOmega.add x y := rfl
lemma zoMulFast_eq (x y : ZOmega) : zoMulFast x y = ZOmega.mul x y := rfl
lemma zoConjFast_eq (x : ZOmega) : zoConjFast x = ZOmega.conj x := rfl

/-- Strict O(d) `ZOmega`-valued `BT` point update. -/
def addAtFastOmega : {d : ℕ} → BT ZOmega d → Nat → ZOmega → BT ZOmega d
  | 0, .leaf cur, _, v => strictZOmega (zoAddFast cur v) BT.leaf
  | _ + 1, .node l r, i, v =>
    match Nat.mod i 2 with
    | 0 => strictNat (Nat.div i 2) fun i2 => strictBT (addAtFastOmega l i2 v) fun l' => .node l' r
    | _ => strictNat (Nat.div i 2) fun i2 => strictBT (addAtFastOmega r i2 v) fun r' => .node l r'

lemma addAtFastOmega_eq : ∀ {d : ℕ} (t : BT ZOmega d) (i : Nat) (v : ZOmega),
    addAtFastOmega t i v = t.addAt ZOmega.add i v
  | 0, .leaf cur, _, v => by
    dsimp only [addAtFastOmega, BT.addAt]
    rw [strictZOmega_eq, zoAddFast_eq]
  | _ + 1, .node l r, i, v => by
    have hmod : Nat.mod i 2 = i % 2 := rfl
    have hdiv : Nat.div i 2 = i / 2 := rfl
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · simp only [addAtFastOmega, BT.addAt, hmod, h0, beq_self_eq_true, ↓reduceIte, strictNat_eq,
        strictBT_eq, hdiv]
      rw [addAtFastOmega_eq l (i / 2) v]
    · simp only [addAtFastOmega, BT.addAt, hmod, h1, show ((1 : Nat) == 0) = false by decide,
        Bool.false_eq_true, ↓reduceIte, strictNat_eq, strictBT_eq, hdiv]
      rw [addAtFastOmega_eq r (i / 2) v]

/-- Force a `ZBeta7` to literal integer components before passing to `f`. -/
def strictZBeta7 {α : Type} (z : ZBeta7) (f : ZBeta7 → α) : α :=
  match z with
  | ⟨a, b⟩ => strictInt a fun a' => strictInt b fun b' => f ⟨a', b'⟩

lemma strictZBeta7_eq {α : Type} (z : ZBeta7) (f : ZBeta7 → α) : strictZBeta7 z f = f z := by
  rcases z with ⟨a, b⟩
  dsimp only [strictZBeta7]
  rw [strictInt_eq, strictInt_eq]

def zb7AddFast (x y : ZBeta7) : ZBeta7 := ⟨Int.add x.a y.a, Int.add x.b y.b⟩
def zb7MulFast (x y : ZBeta7) : ZBeta7 :=
  ⟨Int.sub (Int.mul x.a y.a) (Int.mul 2 (Int.mul x.b y.b)),
   Int.sub (Int.add (Int.mul x.a y.b) (Int.mul x.b y.a)) (Int.mul x.b y.b)⟩
def zb7ConjFast (x : ZBeta7) : ZBeta7 := ⟨Int.sub x.a x.b, Int.neg x.b⟩

lemma zb7AddFast_eq (x y : ZBeta7) : zb7AddFast x y = ZBeta7.add x y := rfl
lemma zb7MulFast_eq (x y : ZBeta7) : zb7MulFast x y = ZBeta7.mul x y := by
  dsimp [zb7MulFast, ZBeta7.mul]
  congr 1
  change x.a * y.a - 2 * (x.b * y.b) = x.a * y.a - 2 * x.b * y.b
  ring
lemma zb7ConjFast_eq (x : ZBeta7) : zb7ConjFast x = ZBeta7.conj x := rfl

/-- Strict O(d) `ZBeta7`-valued `BT` point update. -/
def addAtFastBeta7 : {d : ℕ} → BT ZBeta7 d → Nat → ZBeta7 → BT ZBeta7 d
  | 0, .leaf cur, _, v => strictZBeta7 (zb7AddFast cur v) BT.leaf
  | _ + 1, .node l r, i, v =>
    match Nat.mod i 2 with
    | 0 => strictNat (Nat.div i 2) fun i2 => strictBT (addAtFastBeta7 l i2 v) fun l' => .node l' r
    | _ => strictNat (Nat.div i 2) fun i2 => strictBT (addAtFastBeta7 r i2 v) fun r' => .node l r'

lemma addAtFastBeta7_eq : ∀ {d : ℕ} (t : BT ZBeta7 d) (i : Nat) (v : ZBeta7),
    addAtFastBeta7 t i v = t.addAt ZBeta7.add i v
  | 0, .leaf cur, _, v => by
    dsimp only [addAtFastBeta7, BT.addAt]
    rw [strictZBeta7_eq, zb7AddFast_eq]
  | _ + 1, .node l r, i, v => by
    have hmod : Nat.mod i 2 = i % 2 := rfl
    have hdiv : Nat.div i 2 = i / 2 := rfl
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · simp only [addAtFastBeta7, BT.addAt, hmod, h0, beq_self_eq_true, ↓reduceIte, strictNat_eq,
        strictBT_eq, hdiv]
      rw [addAtFastBeta7_eq l (i / 2) v]
    · simp only [addAtFastBeta7, BT.addAt, hmod, h1, show ((1 : Nat) == 0) = false by decide,
        Bool.false_eq_true, ↓reduceIte, strictNat_eq, strictBT_eq, hdiv]
      rw [addAtFastBeta7_eq r (i / 2) v]

/-! ### Section 2: Zero-Arithmetic `wbStepFast7` & Direct 6-Digit Orbit Dispatch -/

/-- Pre-materialize `(pa, pa.inv, c)` for one degree-7 WB-SOS term (`O(L)`). -/
def mkPreCs7 {R : Type} (blk : WB7Canon) (piIdx : Fin 5040) (cs : List (Fin blk.rd × R)) :
    List (P7 × P7 × R) :=
  let piP7 := p7OfNat piIdx.1
  cs.map fun p =>
    let pa := piP7.comp (p7OfNat (blk.tauIdx p.1).1)
    (pa, pa.inv, p.2)

/-- Zero-arithmetic coordinate evaluator for all 5 canonical degree-7 Walled-Brauer blocks. -/
def wbStepFast7 : WB7Canon → P7 → P7 → Nat → Nat → Nat
  | .B52_1, pa, pb, ia, ib =>
    match ia with
    | 0 | 1 => match ib with | 0 => pb.p2 | _ => pa.p1
    | 2 => pa.p0 | 3 => pb.p3 | 4 => pb.p4 | 5 => pb.p5 | _ => pb.p6
  | .B52_2, pa, pb, ia, ib =>
    match ia with
    | 0 | 1 => match ib with | 0 => pb.p2 | _ => pb.p3
    | 2 => pa.p0 | 3 => pa.p1 | 4 => pb.p4 | 5 => pb.p5 | _ => pb.p6
  | .B43_1, pa, pb, ia, ib =>
    match ia with
    | 0 | 1 | 2 => match ib with | 0 => pb.p3 | 1 => pa.p1 | _ => pa.p2
    | 3 => pa.p0 | 4 => pb.p4 | 5 => pb.p5 | _ => pb.p6
  | .B43_2, pa, pb, ia, ib =>
    match ia with
    | 0 | 1 | 2 => match ib with | 0 => pb.p3 | 1 => pb.p4 | _ => pa.p2
    | 3 => pa.p0 | 4 => pa.p1 | 5 => pb.p5 | _ => pb.p6
  | .B43_3, pa, pb, ia, ib =>
    match ia with
    | 0 | 1 | 2 => match ib with | 0 => pb.p3 | 1 => pb.p4 | _ => pb.p5
    | 3 => pa.p0 | 4 => pa.p1 | 5 => pa.p2 | _ => pb.p6

/-- Direct 6-digit orbit dispatch on `S_7`: skips `P7.lehmer` completely! -/
def wbOrbFast7 (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon)
    (pa ipa pb ipb : P7) : Nat :=
  orb6
    (wbStepFast7 blk pa pb ipa.p0 ipb.p0)
    (wbStepFast7 blk pa pb ipa.p1 ipb.p1)
    (wbStepFast7 blk pa pb ipa.p2 ipb.p2)
    (wbStepFast7 blk pa pb ipa.p3 ipb.p3)
    (wbStepFast7 blk pa pb ipa.p4 ipb.p4)
    (wbStepFast7 blk pa pb ipa.p5 ipb.p5)

private lemma wbStepFast7_eq (blk : WB7Canon) (pa pb : P7) (ia ib : Nat)
    (hia : ia < 7) (hib : ib < 7) (hiff : ia < blk.k ↔ ib < blk.k) :
    wbStepFast7 blk pa pb ia ib =
      let r := if ia < blk.k then ib else ia
      let r' := if r < blk.t then r + blk.k else if blk.k ≤ r && r < blk.k + blk.t then r - blk.k else r
      if r' < blk.k then pa.get r' else pb.get r' := by
  cases blk <;> interval_cases ia <;> interval_cases ib <;>
    simp_all [wbStepFast7, WB7Canon.k, WB7Canon.t, P7.get]

private lemma perm_inv_lt_iff_fast7 {k : ℕ} (σ : Equiv.Perm (Fin 7))
    (hσ : ∀ i : Fin 7, i.1 < k → (σ i).1 < k) (i : Fin 7) :
    (σ⁻¹ i).1 < k ↔ i.1 < k := by
  let S : Finset (Fin 7) := Finset.univ.filter fun j : Fin 7 => j.1 < k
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

lemma wbOrbFast7_eq {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d) (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (horb6 : ∀ k : Fin 5040,
      orb6 (p7OfNat k.1).p0 (p7OfNat k.1).p1 (p7OfNat k.1).p2 (p7OfNat k.1).p3
        (p7OfNat k.1).p4 (p7OfNat k.1).p5 = O.orb k.1)
    (blk : WB7Canon) (piIdx : Fin 5040) (a b : Fin blk.rd) :
    let piP7 := p7OfNat piIdx.1
    let pa := piP7.comp (p7OfNat (blk.tauIdx a).1)
    let pb := piP7.comp (p7OfNat (blk.tauIdx b).1)
    wbOrbFast7 orb6 blk pa pa.inv pb pb.inv =
      O.orb (finOfPerm7 (perm7OfFin piIdx * blk.tbl a b * (perm7OfFin piIdx)⁻¹)).1 := by
  dsimp only
  set π := perm7OfFin piIdx
  have hpa : (p7OfNat piIdx.1).comp (p7OfNat (blk.tauIdx a).1) = P7.ofPerm (π * blk.tau a) := by
    rw [P7.ofPerm_mul, p7_ofPerm_perm7OfFin, WB7Canon.tau, p7_ofPerm_perm7OfFin]
  have hpb : (p7OfNat piIdx.1).comp (p7OfNat (blk.tauIdx b).1) = P7.ofPerm (π * blk.tau b) := by
    rw [P7.ofPerm_mul, p7_ofPerm_perm7OfFin, WB7Canon.tau, p7_ofPerm_perm7OfFin]
  rw [hpa, hpb]
  set pa := P7.ofPerm (π * blk.tau a)
  set pb := P7.ofPerm (π * blk.tau b)
  have hinv_a : pa.inv = P7.ofPerm (π * blk.tau a)⁻¹ := (p7_ofPerm_inv _).symm
  have hinv_b : pb.inv = P7.ofPerm (π * blk.tau b)⁻¹ := (p7_ofPerm_inv _).symm
  have hcoord : ∀ x : Fin 7,
      wbStepFast7 blk pa pb (pa.inv.get x.1) (pb.inv.get x.1) =
        (wbPairP7 blk.k blk.t pa pa.inv pb pb.inv).get x.1 := by
    intro x
    have hia : pa.inv.get x.1 < 7 := by rw [hinv_a, P7.get_ofPerm]; exact ((π * blk.tau a)⁻¹ x).2
    have hib : pb.inv.get x.1 < 7 := by rw [hinv_b, P7.get_ofPerm]; exact ((π * blk.tau b)⁻¹ x).2
    have hiff : pa.inv.get x.1 < blk.k ↔ pb.inv.get x.1 < blk.k := by
      rw [hinv_a, hinv_b, P7.get_ofPerm, P7.get_ofPerm, _root_.mul_inv_rev, _root_.mul_inv_rev,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        perm_inv_lt_iff_fast7 (blk.tau a) (blk.tau_pres a),
        perm_inv_lt_iff_fast7 (blk.tau b) (blk.tau_pres b)]
    rw [wbStepFast7_eq blk pa pb (pa.inv.get x.1) (pb.inv.get x.1) hia hib hiff]
    fin_cases x <;> rfl
  have hpair : wbPairP7 blk.k blk.t pa pa.inv pb pb.inv =
      p7OfNat (finOfPerm7 (π * blk.tbl a b * π⁻¹)).1 := by
    rw [wbPairP7_eq blk.k blk.t blk.hk blk.ht blk.tau blk.tau_pres π a b,
      ← p7_ofPerm_perm7OfFin, perm7OfFin_finOfPerm7]
    rfl
  have h0 : wbStepFast7 blk pa pb pa.inv.p0 pb.inv.p0 =
      (p7OfNat (finOfPerm7 (π * blk.tbl a b * π⁻¹)).1).p0 := by
    simpa [P7.get, hpair] using hcoord 0
  have h1 : wbStepFast7 blk pa pb pa.inv.p1 pb.inv.p1 =
      (p7OfNat (finOfPerm7 (π * blk.tbl a b * π⁻¹)).1).p1 := by
    simpa [P7.get, hpair] using hcoord 1
  have h2 : wbStepFast7 blk pa pb pa.inv.p2 pb.inv.p2 =
      (p7OfNat (finOfPerm7 (π * blk.tbl a b * π⁻¹)).1).p2 := by
    simpa [P7.get, hpair] using hcoord 2
  have h3 : wbStepFast7 blk pa pb pa.inv.p3 pb.inv.p3 =
      (p7OfNat (finOfPerm7 (π * blk.tbl a b * π⁻¹)).1).p3 := by
    simpa [P7.get, hpair] using hcoord 3
  have h4 : wbStepFast7 blk pa pb pa.inv.p4 pb.inv.p4 =
      (p7OfNat (finOfPerm7 (π * blk.tbl a b * π⁻¹)).1).p4 := by
    simpa [P7.get, hpair] using hcoord 4
  have h5 : wbStepFast7 blk pa pb pa.inv.p5 pb.inv.p5 =
      (p7OfNat (finOfPerm7 (π * blk.tbl a b * π⁻¹)).1).p5 := by
    simpa [P7.get, hpair] using hcoord 5
  unfold wbOrbFast7
  rw [h0, h1, h2, h3, h4, h5]
  exact horb6 (finOfPerm7 (π * blk.tbl a b * π⁻¹))

/-! ### Section 3: Orbit Sum Evaluator on `S_7` -/

open scoped Classical in
/-- Complex orbit-sum `orbSum7 O A c := ∑ g : H, permProd A (g * rep_c * g⁻¹)`. -/
noncomputable def orbSum7 {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d) (A : Matrix (Fin 7) (Fin 7) ℂ) (c : Nat) : ℂ :=
  if h : c < norb then ∑ g : H, permProd A (g.1 * perm7OfFin (O.rep ⟨c, h⟩) * g.1⁻¹) else 0

open scoped Classical in
lemma orbSum7_eq {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d) (A : Matrix (Fin 7) (Fin 7) ℂ) (k : Fin 5040) :
    ∑ g : H, permProd A (g.1 * perm7OfFin k * g.1⁻¹) = orbSum7 O A (O.orb k.1) := by
  dsimp only [orbSum7]
  rw [dif_pos (O.orb_lt k)]
  let h : H := ⟨perm7OfFin (O.toRep k), O.toRep_mem k⟩
  refine (Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ fun g => ?_).symm
  change permProd A (g.1 * perm7OfFin (O.rep ⟨O.orb k.1, O.orb_lt k⟩) * g.1⁻¹) =
    permProd A ((g * h⁻¹).1 * perm7OfFin k * (g * h⁻¹).1⁻¹)
  rw [← O.toRep_conj k]
  apply congrArg (permProd A)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, h]
  group

/-! ### Section 4: Fast Strict Evaluators (`ℤ` Self-Inverse, `ℤ` General, `ZOmega`, `ZBeta7`) -/

def foldRowIntSym7 {d : ℕ} (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon)
    (pa ipa : P7) (ca2 : ℤ) : List (P7 × P7 × ℤ) → BT ℤ d → BT ℤ d
  | [], acc => acc
  | (pb, ipb, cb) :: rest, acc =>
    strictNat (wbOrbFast7 orb6 blk pa ipa pb ipb) fun o =>
      strictInt (Int.mul ca2 cb) fun v =>
        strictBT (addAtFastInt acc o v) fun acc' =>
          foldRowIntSym7 orb6 blk pa ipa ca2 rest acc'

def foldUpperIntSym7 {d : ℕ} (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) :
    List (P7 × P7 × ℤ) → BT ℤ d → BT ℤ d
  | [], acc => acc
  | (pa, ipa, ca) :: rest, acc =>
    strictNat (wbOrbFast7 orb6 blk pa ipa pa ipa) fun o0 =>
      strictInt (Int.mul ca ca) fun v0 =>
        strictBT (addAtFastInt acc o0 v0) fun acc1 =>
          strictInt (Int.mul 2 ca) fun ca2 =>
            strictBT (foldRowIntSym7 orb6 blk pa ipa ca2 rest acc1) fun acc2 =>
              foldUpperIntSym7 orb6 blk rest acc2

def evalPreCsIntSym7 {d : ℕ} (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon)
    (preCs : List (P7 × P7 × ℤ)) : BT ℤ d :=
  foldUpperIntSym7 orb6 blk preCs (BT.zero 0 d)

def foldRowUpperInt7 {d : ℕ} (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon)
    (pa ipa : P7) (ca : ℤ) : List (P7 × P7 × ℤ) → BT ℤ d → BT ℤ d
  | [], acc => acc
  | (pb, ipb, cb) :: rest, acc =>
    strictNat (wbOrbFast7 orb6 blk pa ipa pb ipb) fun o =>
      strictInt (Int.mul ca cb) fun v =>
        strictBT (addAtFastInt acc o v) fun acc' =>
          foldRowUpperInt7 orb6 blk pa ipa ca rest acc'

def foldUpperOnlyInt7 {d : ℕ} (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) :
    List (P7 × P7 × ℤ) → BT ℤ d → BT ℤ d
  | [], acc => acc
  | (pa, ipa, ca) :: rest, acc =>
    strictBT (foldRowUpperInt7 orb6 blk pa ipa ca rest acc) fun acc1 =>
      foldUpperOnlyInt7 orb6 blk rest acc1

def foldDiagInt7 {d : ℕ} (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) :
    List (P7 × P7 × ℤ) → BT ℤ d → BT ℤ d
  | [], acc => acc
  | (pa, ipa, ca) :: rest, acc =>
    strictNat (wbOrbFast7 orb6 blk pa ipa pa ipa) fun o0 =>
      strictInt (Int.mul ca ca) fun v0 =>
        strictBT (addAtFastInt acc o0 v0) fun acc1 =>
          foldDiagInt7 orb6 blk rest acc1

def symmetrizeInt7 {d : ℕ} (invOrb : Nat → Nat) (upperBT : BT ℤ d) : Nat → BT ℤ d → BT ℤ d
  | 0, acc => acc
  | k + 1, acc =>
    strictInt (upperBT.get k) fun v =>
      match v with
      | Int.ofNat 0 => symmetrizeInt7 invOrb upperBT k acc
      | _ =>
        strictNat (invOrb k) fun k' =>
          strictBT (addAtFastInt acc k v) fun acc1 =>
            strictBT (addAtFastInt acc1 k' v) fun acc2 =>
              symmetrizeInt7 invOrb upperBT k acc2

def evalPreCsIntGen7 {d : ℕ} (norb : ℕ) (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (invOrb : Nat → Nat) (blk : WB7Canon) (preCs : List (P7 × P7 × ℤ)) : BT ℤ d :=
  strictBT (foldDiagInt7 orb6 blk preCs (BT.zero 0 d)) fun diagBT =>
    strictBT (foldUpperOnlyInt7 orb6 blk preCs (BT.zero 0 d)) fun upperBT =>
      symmetrizeInt7 invOrb upperBT norb diagBT

def foldRowUpperOmega7 {d : ℕ} (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon)
    (pa ipa : P7) (conjCa : ZOmega) : List (P7 × P7 × ZOmega) → BT ZOmega d → BT ZOmega d
  | [], acc => acc
  | (pb, ipb, cb) :: rest, acc =>
    strictNat (wbOrbFast7 orb6 blk pa ipa pb ipb) fun o =>
      strictZOmega (zoMulFast conjCa cb) fun v =>
        strictBT (addAtFastOmega acc o v) fun acc' =>
          foldRowUpperOmega7 orb6 blk pa ipa conjCa rest acc'

def foldUpperOnlyOmega7 {d : ℕ} (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) :
    List (P7 × P7 × ZOmega) → BT ZOmega d → BT ZOmega d
  | [], acc => acc
  | (pa, ipa, ca) :: rest, acc =>
    strictZOmega (zoConjFast ca) fun conjCa =>
      strictBT (foldRowUpperOmega7 orb6 blk pa ipa conjCa rest acc) fun acc1 =>
        foldUpperOnlyOmega7 orb6 blk rest acc1

def foldDiagOmega7 {d : ℕ} (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) :
    List (P7 × P7 × ZOmega) → BT ZOmega d → BT ZOmega d
  | [], acc => acc
  | (pa, ipa, ca) :: rest, acc =>
    strictNat (wbOrbFast7 orb6 blk pa ipa pa ipa) fun o0 =>
      strictZOmega (zoConjFast ca) fun conjCa =>
        strictZOmega (zoMulFast conjCa ca) fun v0 =>
          strictBT (addAtFastOmega acc o0 v0) fun acc1 =>
            foldDiagOmega7 orb6 blk rest acc1

def symmetrizeOmega7 {d : ℕ} (invOrb : Nat → Nat) (upperBT : BT ZOmega d) :
    Nat → BT ZOmega d → BT ZOmega d
  | 0, acc => acc
  | k + 1, acc =>
    strictZOmega (upperBT.get k) fun v =>
      match v.a, v.b with
      | Int.ofNat 0, Int.ofNat 0 => symmetrizeOmega7 invOrb upperBT k acc
      | _, _ =>
        strictNat (invOrb k) fun k' =>
          strictBT (addAtFastOmega acc k v) fun acc1 =>
            strictZOmega (zoConjFast v) fun cv =>
              strictBT (addAtFastOmega acc1 k' cv) fun acc2 =>
                symmetrizeOmega7 invOrb upperBT k acc2

def evalPreCsOmegaFast7 {d : ℕ} (norb : ℕ) (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (invOrb : Nat → Nat) (blk : WB7Canon) (preCs : List (P7 × P7 × ZOmega)) : BT ZOmega d :=
  strictBT (foldDiagOmega7 orb6 blk preCs (BT.zero ZOmega.zero d)) fun diagBT =>
    strictBT (foldUpperOnlyOmega7 orb6 blk preCs (BT.zero ZOmega.zero d)) fun upperBT =>
      symmetrizeOmega7 invOrb upperBT norb diagBT

def foldRowUpperBeta7 {d : ℕ} (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon)
    (pa ipa : P7) (conjCa : ZBeta7) : List (P7 × P7 × ZBeta7) → BT ZBeta7 d → BT ZBeta7 d
  | [], acc => acc
  | (pb, ipb, cb) :: rest, acc =>
    strictNat (wbOrbFast7 orb6 blk pa ipa pb ipb) fun o =>
      strictZBeta7 (zb7MulFast conjCa cb) fun v =>
        strictBT (addAtFastBeta7 acc o v) fun acc' =>
          foldRowUpperBeta7 orb6 blk pa ipa conjCa rest acc'

def foldUpperOnlyBeta7 {d : ℕ} (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) :
    List (P7 × P7 × ZBeta7) → BT ZBeta7 d → BT ZBeta7 d
  | [], acc => acc
  | (pa, ipa, ca) :: rest, acc =>
    strictZBeta7 (zb7ConjFast ca) fun conjCa =>
      strictBT (foldRowUpperBeta7 orb6 blk pa ipa conjCa rest acc) fun acc1 =>
        foldUpperOnlyBeta7 orb6 blk rest acc1

def foldDiagBeta7 {d : ℕ} (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) :
    List (P7 × P7 × ZBeta7) → BT ZBeta7 d → BT ZBeta7 d
  | [], acc => acc
  | (pa, ipa, ca) :: rest, acc =>
    strictNat (wbOrbFast7 orb6 blk pa ipa pa ipa) fun o0 =>
      strictZBeta7 (zb7ConjFast ca) fun conjCa =>
        strictZBeta7 (zb7MulFast conjCa ca) fun v0 =>
          strictBT (addAtFastBeta7 acc o0 v0) fun acc1 =>
            foldDiagBeta7 orb6 blk rest acc1

def symmetrizeBeta7 {d : ℕ} (invOrb : Nat → Nat) (upperBT : BT ZBeta7 d) :
    Nat → BT ZBeta7 d → BT ZBeta7 d
  | 0, acc => acc
  | k + 1, acc =>
    strictZBeta7 (upperBT.get k) fun v =>
      match v.a, v.b with
      | Int.ofNat 0, Int.ofNat 0 => symmetrizeBeta7 invOrb upperBT k acc
      | _, _ =>
        strictNat (invOrb k) fun k' =>
          strictBT (addAtFastBeta7 acc k v) fun acc1 =>
            strictZBeta7 (zb7ConjFast v) fun cv =>
              strictBT (addAtFastBeta7 acc1 k' cv) fun acc2 =>
                symmetrizeBeta7 invOrb upperBT k acc2

def evalPreCsBeta7Fast7 {d : ℕ} (norb : ℕ) (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (invOrb : Nat → Nat) (blk : WB7Canon) (preCs : List (P7 × P7 × ZBeta7)) : BT ZBeta7 d :=
  strictBT (foldDiagBeta7 orb6 blk preCs (BT.zero ZBeta7.zero d)) fun diagBT =>
    strictBT (foldUpperOnlyBeta7 orb6 blk preCs (BT.zero ZBeta7.zero d)) fun upperBT =>
      symmetrizeBeta7 invOrb upperBT norb diagBT

/-! ### Section 5: Dot-Product Invariants & Soundness Theorems -/

private lemma list_map_add_sum7 {α : Type} (f g : α → ℂ) :
    ∀ l : List α, (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | x :: xs => by simp only [List.map_cons, List.sum_cons, list_map_add_sum7 f g xs]; ring

private lemma list_map_star_sum7 {α : Type} (f : α → ℂ) :
    ∀ l : List α, star (l.map f).sum = (l.map fun x => star (f x)).sum
  | [] => by simp
  | x :: xs => by simp only [List.map_cons, List.sum_cons, star_add, list_map_star_sum7 f xs]

private lemma sparse_double_sum_eq7 {rd : ℕ} (cs : List (Fin rd × ℂ))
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

private def upperPairsSum7 {α : Type} (f : α → α → ℂ) : List α → ℂ
  | [] => 0
  | p :: rest => (rest.map fun q => f p q).sum + upperPairsSum7 f rest

private lemma upperPairsSum7_congr {α : Type} {f g : α → α → ℂ} :
    ∀ l : List α, (∀ p ∈ l, ∀ q ∈ l, f p q = g p q) → upperPairsSum7 f l = upperPairsSum7 g l
  | [], _ => rfl
  | p :: rest, h => by
    simp only [upperPairsSum7]
    have h1 : rest.map (fun q => f p q) = rest.map (fun q => g p q) :=
      List.map_congr_left fun q hq => h p (by simp) q (by simp [hq])
    have h2 := upperPairsSum7_congr rest (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))
    rw [h1, h2]

private lemma upperPairsSum7_add {α : Type} (f g : α → α → ℂ) :
    ∀ l : List α, upperPairsSum7 (fun p q => f p q + g p q) l = upperPairsSum7 f l + upperPairsSum7 g l
  | [] => by simp [upperPairsSum7]
  | p :: rest => by
    simp only [upperPairsSum7, list_map_add_sum7, upperPairsSum7_add f g rest]
    ring

private lemma upperPairsSum7_star {α : Type} (f : α → α → ℂ) :
    ∀ l : List α, star (upperPairsSum7 f l) = upperPairsSum7 (fun p q => star (f p q)) l
  | [] => by simp [upperPairsSum7]
  | p :: rest => by
    simp only [upperPairsSum7, star_add, list_map_star_sum7, upperPairsSum7_star f rest]

private lemma diag_add_upper_eq_double_sum7 {α : Type} (c : α → ℂ) (g : α → α → ℂ) :
    ∀ l : List α,
      (l.map fun p => star (c p) * c p * g p p).sum +
        upperPairsSum7 (fun p q => star (c p) * c q * g p q + star (c q) * c p * g q p) l =
      (l.map fun p => (l.map fun q => star (c p) * c q * g p q).sum).sum
  | [] => by simp [upperPairsSum7]
  | p :: rest => by
    simp only [List.map_cons, List.sum_cons, upperPairsSum7]
    have ih := diag_add_upper_eq_double_sum7 c g rest
    rw [list_map_add_sum7 (fun q => star (c p) * c q * g p q) (fun q => star (c q) * c p * g q p) rest]
    rw [list_map_add_sum7 (fun x => star (c x) * c p * g x p)
      (fun x => (rest.map fun y => star (c x) * c y * g x y).sum) rest]
    rw [← ih]; ring

/-! #### 5A. `ℤ` Self-Inverse Soundness -/

private lemma foldRowIntSym7_dotC {d : ℕ}
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) (val : Nat → ℂ)
    (pa ipa : P7) (ca : ℤ) (rest : List (P7 × P7 × ℤ))
    (hbound : ∀ q ∈ rest,
      wbOrbFast7 orb6 blk pa ipa q.1 q.2.1 < 2 ^ d ∧
      wbOrbFast7 orb6 blk q.1 q.2.1 pa ipa = wbOrbFast7 orb6 blk pa ipa q.1 q.2.1)
    (acc : BT ℤ d) :
    (foldRowIntSym7 orb6 blk pa ipa (Int.mul 2 ca) rest acc).dotC (fun x : ℤ => (x : ℂ)) val =
      acc.dotC (fun x : ℤ => (x : ℂ)) val +
        (rest.map fun q =>
          star (ca : ℂ) * (q.2.2 : ℂ) * val (wbOrbFast7 orb6 blk pa ipa q.1 q.2.1) +
          star (q.2.2 : ℂ) * (ca : ℂ) * val (wbOrbFast7 orb6 blk q.1 q.2.1 pa ipa)).sum := by
  induction rest generalizing acc with
  | nil => simp [foldRowIntSym7]
  | cons q qs ih =>
    rcases q with ⟨pb, ipb, cb⟩
    have hq := hbound (pb, ipb, cb) (by simp)
    have hqs : ∀ x ∈ qs,
        wbOrbFast7 orb6 blk pa ipa x.1 x.2.1 < 2 ^ d ∧
        wbOrbFast7 orb6 blk x.1 x.2.1 pa ipa = wbOrbFast7 orb6 blk pa ipa x.1 x.2.1 :=
      fun x hx => hbound x (by simp [hx])
    dsimp only [foldRowIntSym7]
    rw [strictNat_eq, strictInt_eq, strictBT_eq, addAtFastInt_eq,
      ih hqs, BT.dotC_addAt (· + ·) (fun x : ℤ => (x : ℂ)) (fun x y => by simp) acc _ hq.1]
    simp only [List.map_cons, List.sum_cons, hq.2, Complex.star_def, map_intCast]
    have hmul2 : ((Int.mul (Int.mul 2 ca) cb : ℤ) : ℂ) = 2 * (ca : ℂ) * (cb : ℂ) := by
      change (((2 * ca) * cb : ℤ) : ℂ) = _; push_cast; ring
    rw [hmul2]; ring

private lemma foldUpperIntSym7_dotC {d : ℕ}
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) (val : Nat → ℂ)
    (l : List (P7 × P7 × ℤ))
    (hbound : ∀ p ∈ l, ∀ q ∈ l,
      wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1 < 2 ^ d ∧
      wbOrbFast7 orb6 blk q.1 q.2.1 p.1 p.2.1 = wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1)
    (acc : BT ℤ d) :
    (foldUpperIntSym7 orb6 blk l acc).dotC (fun x : ℤ => (x : ℂ)) val =
      acc.dotC (fun x : ℤ => (x : ℂ)) val +
        (l.map fun p => (l.map fun q =>
          star (p.2.2 : ℂ) * (q.2.2 : ℂ) * val (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1)).sum).sum := by
  induction l generalizing acc with
  | nil => simp [foldUpperIntSym7]
  | cons p rest ih =>
    rcases p with ⟨pa, ipa, ca⟩
    have hpp := hbound (pa, ipa, ca) (by simp) (pa, ipa, ca) (by simp)
    have hrest : ∀ x ∈ rest, ∀ y ∈ rest,
        wbOrbFast7 orb6 blk x.1 x.2.1 y.1 y.2.1 < 2 ^ d ∧
        wbOrbFast7 orb6 blk y.1 y.2.1 x.1 x.2.1 = wbOrbFast7 orb6 blk x.1 x.2.1 y.1 y.2.1 :=
      fun x hx y hy => hbound x (by simp [hx]) y (by simp [hy])
    have hrow : ∀ q ∈ rest,
        wbOrbFast7 orb6 blk pa ipa q.1 q.2.1 < 2 ^ d ∧
        wbOrbFast7 orb6 blk q.1 q.2.1 pa ipa = wbOrbFast7 orb6 blk pa ipa q.1 q.2.1 :=
      fun q hq => hbound (pa, ipa, ca) (by simp) q (by simp [hq])
    dsimp only [foldUpperIntSym7]
    rw [strictNat_eq, strictInt_eq, strictBT_eq, strictInt_eq, strictBT_eq, addAtFastInt_eq,
      ih hrest, foldRowIntSym7_dotC orb6 blk val pa ipa ca rest hrow,
      BT.dotC_addAt (· + ·) (fun x : ℤ => (x : ℂ)) (fun x y => by simp) acc _ hpp.1]
    simp only [List.map_cons, List.sum_cons, Complex.star_def, map_intCast]
    have hsq : ((Int.mul ca ca : ℤ) : ℂ) = (ca : ℂ) * (ca : ℂ) := by
      change ((ca * ca : ℤ) : ℂ) = _; push_cast; rfl
    rw [hsq, list_map_add_sum7
      (fun q : P7 × P7 × ℤ => (ca : ℂ) * (q.2.2 : ℂ) * val (wbOrbFast7 orb6 blk pa ipa q.1 q.2.1))
      (fun q : P7 × P7 × ℤ => (q.2.2 : ℂ) * (ca : ℂ) * val (wbOrbFast7 orb6 blk q.1 q.2.1 pa ipa)) rest,
      list_map_add_sum7
      (fun x : P7 × P7 × ℤ => (x.2.2 : ℂ) * (ca : ℂ) * val (wbOrbFast7 orb6 blk x.1 x.2.1 pa ipa))
      (fun x : P7 × P7 × ℤ => (rest.map fun y => (x.2.2 : ℂ) * (y.2.2 : ℂ) *
        val (wbOrbFast7 orb6 blk x.1 x.2.1 y.1 y.2.1)).sum) rest]
    ring

open scoped Classical in
theorem termIntSym_dotC_nonneg7 {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d) (hinvId : ∀ c : Fin norb, O.invOrb c.1 = c.1)
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (horb6 : ∀ k : Fin 5040,
      orb6 (p7OfNat k.1).p0 (p7OfNat k.1).p1 (p7OfNat k.1).p2 (p7OfNat k.1).p3
        (p7OfNat k.1).p4 (p7OfNat k.1).p5 = O.orb k.1)
    (blk : WB7Canon) (piIdx : Fin 5040) (cs : List (Fin blk.rd × ℤ))
    (preCs : List (P7 × P7 × ℤ)) (hpre : mkPreCs7 blk piIdx cs = preCs)
    (resBT : BT ℤ d) (hbt : evalPreCsIntSym7 (d := d) orb6 blk preCs = resBT)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (resBT.dotC (fun x : ℤ => (x : ℂ)) (orbSum7 O A)).re := by
  subst hbt; subst hpre
  unfold evalPreCsIntSym7
  have hbd : ∀ p ∈ mkPreCs7 blk piIdx cs, ∀ q ∈ mkPreCs7 blk piIdx cs,
      wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1 < 2 ^ d ∧
      wbOrbFast7 orb6 blk q.1 q.2.1 p.1 p.2.1 = wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1 := by
    intro p hp q hq
    rcases List.mem_map.mp hp with ⟨⟨a, ca⟩, _, rfl⟩
    rcases List.mem_map.mp hq with ⟨⟨b, cb⟩, _, rfl⟩
    dsimp only
    rw [wbOrbFast7_eq O orb6 horb6 blk piIdx a b, wbOrbFast7_eq O orb6 horb6 blk piIdx b a]
    let k_ab := finOfPerm7 (perm7OfFin piIdx * blk.tbl a b * (perm7OfFin piIdx)⁻¹)
    have hlt : O.orb k_ab.1 < norb := O.orb_lt k_ab
    refine ⟨lt_of_lt_of_le hlt O.hnorb, ?_⟩
    have hinv_ab :
        perm7OfFin piIdx * blk.tbl b a * (perm7OfFin piIdx)⁻¹ = (perm7OfFin k_ab)⁻¹ := by
      dsimp only [k_ab]; rw [perm7OfFin_finOfPerm7, ← blk.tbl_inv a b]; group
    rw [hinv_ab, O.invOrb_spec k_ab, hinvId ⟨O.orb k_ab.1, hlt⟩]
  rw [foldUpperIntSym7_dotC orb6 blk (orbSum7 O A) _ hbd,
    BT.dotC_zero (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp), zero_add]
  let fPair : Fin blk.rd → Fin blk.rd → ℂ := fun a b =>
    ∑ g : H, permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹)
  have hmap :
      ((mkPreCs7 blk piIdx cs).map fun p => ((mkPreCs7 blk piIdx cs).map fun q =>
        star (p.2.2 : ℂ) * (q.2.2 : ℂ) * orbSum7 O A (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1)).sum).sum =
      ((cs.map fun p => (p.1, (p.2 : ℂ))).map fun p =>
        ((cs.map fun q => (q.1, (q.2 : ℂ))).map fun q =>
          star p.2 * q.2 * fPair p.1 q.1).sum).sum := by
    simp only [mkPreCs7, List.map_map, Function.comp_def]
    congr 1; refine List.map_congr_left fun p _ => ?_
    congr 1; refine List.map_congr_left fun q _ => ?_
    rw [wbOrbFast7_eq O orb6 horb6 blk piIdx p.1 q.1, ← orbSum7_eq O A]
    congr 1; refine Finset.sum_congr rfl fun g _ => ?_
    rw [perm7OfFin_finOfPerm7]; apply congrArg (permProd A); group
  rw [hmap, sparse_double_sum_eq7 (cs.map fun p => (p.1, (p.2 : ℂ))) fPair]
  let cVec : Fin blk.rd → ℂ := fun a =>
    (((cs.map fun p => (p.1, (p.2 : ℂ))).filter fun p => p.1 == a).map fun p => p.2).sum
  have hswap :
      ∑ a : Fin blk.rd, ∑ b : Fin blk.rd, star (cVec a) * cVec b * fPair a b =
      ∑ g : H, ∑ a : Fin blk.rd, ∑ b : Fin blk.rd,
        star (cVec a) * cVec b *
          permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹) := by
    dsimp only [fPair]
    calc
      ∑ a, ∑ b, star (cVec a) * cVec b *
            ∑ g : H, permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹)
          = ∑ a, ∑ b, ∑ g : H, star (cVec a) * cVec b *
              permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
      _ = ∑ a, ∑ g : H, ∑ b, star (cVec a) * cVec b *
            permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap, Complex.re_sum]
  exact Finset.sum_nonneg fun g _ =>
    gram_sos_conj_nonneg blk.tbl (fun hB => blk.sos_nonneg hB) hA (g.1 * perm7OfFin piIdx) cVec

/-! #### 5B. `ℤ` Arbitrary-`invOrb` Soundness -/

private lemma foldRowUpperInt7_dotC {d : ℕ}
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) (val : Nat → ℂ)
    (pa ipa : P7) (ca : ℤ) (rest : List (P7 × P7 × ℤ))
    (hbound : ∀ q ∈ rest, wbOrbFast7 orb6 blk pa ipa q.1 q.2.1 < 2 ^ d)
    (acc : BT ℤ d) :
    (foldRowUpperInt7 orb6 blk pa ipa ca rest acc).dotC (fun x : ℤ => (x : ℂ)) val =
      acc.dotC (fun x : ℤ => (x : ℂ)) val +
        (rest.map fun q => (ca : ℂ) * (q.2.2 : ℂ) * val (wbOrbFast7 orb6 blk pa ipa q.1 q.2.1)).sum := by
  induction rest generalizing acc with
  | nil => simp [foldRowUpperInt7]
  | cons q qs ih =>
    rcases q with ⟨pb, ipb, cb⟩
    have hq := hbound (pb, ipb, cb) (by simp)
    have hqs : ∀ x ∈ qs, wbOrbFast7 orb6 blk pa ipa x.1 x.2.1 < 2 ^ d :=
      fun x hx => hbound x (by simp [hx])
    dsimp only [foldRowUpperInt7]
    rw [strictNat_eq, strictInt_eq, strictBT_eq, addAtFastInt_eq, ih hqs,
      BT.dotC_addAt (· + ·) (fun x : ℤ => (x : ℂ)) (fun x y => by simp) acc _ hq]
    simp only [List.map_cons, List.sum_cons]
    have hmul : ((Int.mul ca cb : ℤ) : ℂ) = (ca : ℂ) * (cb : ℂ) := by
      change ((ca * cb : ℤ) : ℂ) = _; push_cast; rfl
    rw [hmul]; ring

private lemma foldUpperOnlyInt7_dotC {d : ℕ}
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) (val : Nat → ℂ)
    (l : List (P7 × P7 × ℤ))
    (hbound : ∀ p ∈ l, ∀ q ∈ l, wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1 < 2 ^ d)
    (acc : BT ℤ d) :
    (foldUpperOnlyInt7 orb6 blk l acc).dotC (fun x : ℤ => (x : ℂ)) val =
      acc.dotC (fun x : ℤ => (x : ℂ)) val +
        upperPairsSum7 (fun p q => (p.2.2 : ℂ) * (q.2.2 : ℂ) * val (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1)) l := by
  induction l generalizing acc with
  | nil => simp [foldUpperOnlyInt7, upperPairsSum7]
  | cons p rest ih =>
    rcases p with ⟨pa, ipa, ca⟩
    have hrest : ∀ x ∈ rest, ∀ y ∈ rest, wbOrbFast7 orb6 blk x.1 x.2.1 y.1 y.2.1 < 2 ^ d :=
      fun x hx y hy => hbound x (by simp [hx]) y (by simp [hy])
    have hrow : ∀ q ∈ rest, wbOrbFast7 orb6 blk pa ipa q.1 q.2.1 < 2 ^ d :=
      fun q hq => hbound (pa, ipa, ca) (by simp) q (by simp [hq])
    dsimp only [foldUpperOnlyInt7]
    rw [strictBT_eq, ih hrest, foldRowUpperInt7_dotC orb6 blk val pa ipa ca rest hrow]
    simp only [upperPairsSum7]; ring

private lemma foldDiagInt7_dotC {d : ℕ}
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) (val : Nat → ℂ)
    (l : List (P7 × P7 × ℤ))
    (hbound : ∀ p ∈ l, wbOrbFast7 orb6 blk p.1 p.2.1 p.1 p.2.1 < 2 ^ d)
    (acc : BT ℤ d) :
    (foldDiagInt7 orb6 blk l acc).dotC (fun x : ℤ => (x : ℂ)) val =
      acc.dotC (fun x : ℤ => (x : ℂ)) val +
        (l.map fun p => (p.2.2 : ℂ) * (p.2.2 : ℂ) * val (wbOrbFast7 orb6 blk p.1 p.2.1 p.1 p.2.1)).sum := by
  induction l generalizing acc with
  | nil => simp [foldDiagInt7]
  | cons p rest ih =>
    rcases p with ⟨pa, ipa, ca⟩
    have hp := hbound (pa, ipa, ca) (by simp)
    have hrest : ∀ x ∈ rest, wbOrbFast7 orb6 blk x.1 x.2.1 x.1 x.2.1 < 2 ^ d :=
      fun x hx => hbound x (by simp [hx])
    dsimp only [foldDiagInt7]
    rw [strictNat_eq, strictInt_eq, strictBT_eq, addAtFastInt_eq, ih hrest,
      BT.dotC_addAt (· + ·) (fun x : ℤ => (x : ℂ)) (fun x y => by simp) acc _ hp]
    simp only [List.map_cons, List.sum_cons]
    have hsq : ((Int.mul ca ca : ℤ) : ℂ) = (ca : ℂ) * (ca : ℂ) := by
      change ((ca * ca : ℤ) : ℂ) = _; push_cast; rfl
    rw [hsq]; ring

private lemma symmetrizeInt7_dotC {d : ℕ} (invOrb : Nat → Nat) (upperBT : BT ℤ d) (val : Nat → ℂ) :
    ∀ (n : ℕ) (acc : BT ℤ d),
      (∀ k < n, k < 2 ^ d ∧ invOrb k < 2 ^ d) →
      (symmetrizeInt7 invOrb upperBT n acc).dotC (fun x : ℤ => (x : ℂ)) val =
        acc.dotC (fun x : ℤ => (x : ℂ)) val +
          ∑ i : Fin n, (upperBT.get i.1 : ℂ) * (val i.1 + val (invOrb i.1))
  | 0, acc, _ => by simp [symmetrizeInt7]
  | n + 1, acc, hbd => by
    have hn : n < 2 ^ d ∧ invOrb n < 2 ^ d := hbd n (Nat.lt_succ_self n)
    have hprev : ∀ k < n, k < 2 ^ d ∧ invOrb k < 2 ^ d :=
      fun k hk => hbd k (Nat.lt_trans hk (Nat.lt_succ_self n))
    rw [Fin.sum_univ_castSucc]
    dsimp only [symmetrizeInt7]
    rw [strictInt_eq]
    cases hv : upperBT.get n with
    | ofNat m =>
      cases m with
      | zero =>
        change (symmetrizeInt7 invOrb upperBT n acc).dotC (fun x : ℤ => (x : ℂ)) val = _
        rw [symmetrizeInt7_dotC invOrb upperBT val n acc hprev]
        simp only [Fin.val_castSucc, Fin.val_last, hv]
        change _ = _ + (_ + ((0 : ℤ) : ℂ) * _)
        simp
      | succ m' =>
        change (strictNat (invOrb n) fun k' =>
          strictBT (addAtFastInt acc n (Int.ofNat (m' + 1))) fun acc1 =>
            strictBT (addAtFastInt acc1 k' (Int.ofNat (m' + 1))) fun acc2 =>
              symmetrizeInt7 invOrb upperBT n acc2).dotC (fun x : ℤ => (x : ℂ)) val = _
        rw [strictNat_eq, strictBT_eq, strictBT_eq, addAtFastInt_eq, addAtFastInt_eq,
          symmetrizeInt7_dotC invOrb upperBT val n _ hprev,
          BT.dotC_addAt (· + ·) (fun x : ℤ => (x : ℂ)) (fun x y => by simp) _ _ hn.2,
          BT.dotC_addAt (· + ·) (fun x : ℤ => (x : ℂ)) (fun x y => by simp) acc _ hn.1]
        simp only [Fin.val_castSucc, Fin.val_last, hv]; ring
    | negSucc m =>
      dsimp only
      rw [strictNat_eq, strictBT_eq, strictBT_eq, addAtFastInt_eq, addAtFastInt_eq,
        symmetrizeInt7_dotC invOrb upperBT val n _ hprev,
        BT.dotC_addAt (· + ·) (fun x : ℤ => (x : ℂ)) (fun x y => by simp) _ _ hn.2,
        BT.dotC_addAt (· + ·) (fun x : ℤ => (x : ℂ)) (fun x y => by simp) acc _ hn.1]
      simp only [Fin.val_castSucc, Fin.val_last, hv]; ring

open scoped Classical in
theorem termIntGen_dotC_nonneg7 {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d)
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (horb6 : ∀ k : Fin 5040,
      orb6 (p7OfNat k.1).p0 (p7OfNat k.1).p1 (p7OfNat k.1).p2 (p7OfNat k.1).p3
        (p7OfNat k.1).p4 (p7OfNat k.1).p5 = O.orb k.1)
    (invOrbFast : Nat → Nat)
    (hinvFast : ∀ c : Fin norb, invOrbFast c.1 = O.invOrb c.1)
    (blk : WB7Canon) (piIdx : Fin 5040) (cs : List (Fin blk.rd × ℤ))
    (preCs : List (P7 × P7 × ℤ)) (hpre : mkPreCs7 blk piIdx cs = preCs)
    (resBT : BT ℤ d) (hbt : evalPreCsIntGen7 (d := d) norb orb6 invOrbFast blk preCs = resBT)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (resBT.dotC (fun x : ℤ => (x : ℂ)) (orbSum7 O A)).re := by
  subst hbt; subst hpre
  unfold evalPreCsIntGen7
  rw [strictBT_eq, strictBT_eq]
  have hpair_lt : ∀ p ∈ mkPreCs7 blk piIdx cs, ∀ q ∈ mkPreCs7 blk piIdx cs,
      wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1 < norb ∧
      wbOrbFast7 orb6 blk q.1 q.2.1 p.1 p.2.1 =
        invOrbFast (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1) := by
    intro p hp q hq
    rcases List.mem_map.mp hp with ⟨⟨a, ca⟩, _, rfl⟩
    rcases List.mem_map.mp hq with ⟨⟨b, cb⟩, _, rfl⟩
    dsimp only
    rw [wbOrbFast7_eq O orb6 horb6 blk piIdx a b, wbOrbFast7_eq O orb6 horb6 blk piIdx b a]
    let k_ab := finOfPerm7 (perm7OfFin piIdx * blk.tbl a b * (perm7OfFin piIdx)⁻¹)
    have hlt : O.orb k_ab.1 < norb := O.orb_lt k_ab
    refine ⟨hlt, ?_⟩
    rw [hinvFast ⟨O.orb k_ab.1, hlt⟩]
    have hinv_ab :
        perm7OfFin piIdx * blk.tbl b a * (perm7OfFin piIdx)⁻¹ = (perm7OfFin k_ab)⁻¹ := by
      dsimp only [k_ab]; rw [perm7OfFin_finOfPerm7, ← blk.tbl_inv a b]; group
    rw [hinv_ab, O.invOrb_spec k_ab]
  have hsym_bd : ∀ k < norb, k < 2 ^ d ∧ invOrbFast k < 2 ^ d := fun k hk => by
    rw [hinvFast ⟨k, hk⟩]
    exact ⟨lt_of_lt_of_le hk O.hnorb, lt_of_lt_of_le (O.invOrb_lt ⟨k, hk⟩) O.hnorb⟩
  set upperBT := foldUpperOnlyInt7 (d := d) orb6 blk (mkPreCs7 blk piIdx cs) (BT.zero 0 d)
  set diagBT := foldDiagInt7 (d := d) orb6 blk (mkPreCs7 blk piIdx cs) (BT.zero 0 d)
  rw [symmetrizeInt7_dotC invOrbFast upperBT (orbSum7 O A) norb diagBT hsym_bd]
  let val2 : Nat → ℂ := fun o => if o < norb then orbSum7 O A o + orbSum7 O A (invOrbFast o) else 0
  have hsum_eq_dotC :
      ∑ i : Fin norb, (upperBT.get i.1 : ℂ) * (orbSum7 O A i.1 + orbSum7 O A (invOrbFast i.1)) =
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
      diagBT.dotC (fun x : ℤ => (x : ℂ)) (orbSum7 O A) =
        ((mkPreCs7 blk piIdx cs).map fun p =>
          star (p.2.2 : ℂ) * (p.2.2 : ℂ) * orbSum7 O A (wbOrbFast7 orb6 blk p.1 p.2.1 p.1 p.2.1)).sum := by
    dsimp only [diagBT]
    rw [foldDiagInt7_dotC orb6 blk (orbSum7 O A) _
      (fun p hp => lt_of_lt_of_le (hpair_lt p hp p hp).1 O.hnorb),
      BT.dotC_zero (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp), zero_add]
    congr 1; refine List.map_congr_left fun p _ => ?_
    simp only [Complex.star_def, map_intCast]
  have hupper_eq :
      upperBT.dotC (fun x : ℤ => (x : ℂ)) val2 =
        upperPairsSum7 (fun p q =>
          star (p.2.2 : ℂ) * (q.2.2 : ℂ) * orbSum7 O A (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1) +
          star (q.2.2 : ℂ) * (p.2.2 : ℂ) * orbSum7 O A (wbOrbFast7 orb6 blk q.1 q.2.1 p.1 p.2.1))
          (mkPreCs7 blk piIdx cs) := by
    dsimp only [upperBT]
    rw [foldUpperOnlyInt7_dotC orb6 blk val2 _
      (fun p hp q hq => lt_of_lt_of_le (hpair_lt p hp q hq).1 O.hnorb),
      BT.dotC_zero (0 : ℤ) (fun x : ℤ => (x : ℂ)) (by simp), zero_add]
    refine upperPairsSum7_congr _ fun p hp q hq => ?_
    have hlt := hpair_lt p hp q hq
    simp only [val2, if_pos hlt.1, ← hlt.2, Complex.star_def, map_intCast]
    ring
  rw [hdiag_eq, hupper_eq,
    diag_add_upper_eq_double_sum7 (fun p : P7 × P7 × ℤ => (p.2.2 : ℂ))
      (fun p q => orbSum7 O A (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1)) (mkPreCs7 blk piIdx cs)]
  let fPair : Fin blk.rd → Fin blk.rd → ℂ := fun a b =>
    ∑ g : H, permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹)
  have hmap :
      ((mkPreCs7 blk piIdx cs).map fun p => ((mkPreCs7 blk piIdx cs).map fun q =>
        star (p.2.2 : ℂ) * (q.2.2 : ℂ) * orbSum7 O A (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1)).sum).sum =
      ((cs.map fun p => (p.1, (p.2 : ℂ))).map fun p =>
        ((cs.map fun q => (q.1, (q.2 : ℂ))).map fun q =>
          star p.2 * q.2 * fPair p.1 q.1).sum).sum := by
    simp only [mkPreCs7, List.map_map, Function.comp_def]
    congr 1; refine List.map_congr_left fun p _ => ?_
    congr 1; refine List.map_congr_left fun q _ => ?_
    rw [wbOrbFast7_eq O orb6 horb6 blk piIdx p.1 q.1, ← orbSum7_eq O A]
    congr 1; refine Finset.sum_congr rfl fun g _ => ?_
    rw [perm7OfFin_finOfPerm7]; apply congrArg (permProd A); group
  rw [hmap, sparse_double_sum_eq7 (cs.map fun p => (p.1, (p.2 : ℂ))) fPair]
  let cVec : Fin blk.rd → ℂ := fun a =>
    (((cs.map fun p => (p.1, (p.2 : ℂ))).filter fun p => p.1 == a).map fun p => p.2).sum
  have hswap :
      ∑ a : Fin blk.rd, ∑ b : Fin blk.rd, star (cVec a) * cVec b * fPair a b =
      ∑ g : H, ∑ a : Fin blk.rd, ∑ b : Fin blk.rd,
        star (cVec a) * cVec b *
          permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹) := by
    dsimp only [fPair]
    calc
      ∑ a, ∑ b, star (cVec a) * cVec b *
            ∑ g : H, permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹)
          = ∑ a, ∑ b, ∑ g : H, star (cVec a) * cVec b *
              permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
      _ = ∑ a, ∑ g : H, ∑ b, star (cVec a) * cVec b *
            permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap, Complex.re_sum]
  exact Finset.sum_nonneg fun g _ =>
    gram_sos_conj_nonneg blk.tbl (fun hB => blk.sos_nonneg hB) hA (g.1 * perm7OfFin piIdx) cVec

/-! #### 5C. `ZOmega` Fast Soundness -/

private lemma foldRowUpperOmega7_dotC {d : ℕ}
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) (val : Nat → ℂ)
    (pa ipa : P7) (ca : ZOmega) (rest : List (P7 × P7 × ZOmega))
    (hbound : ∀ q ∈ rest, wbOrbFast7 orb6 blk pa ipa q.1 q.2.1 < 2 ^ d)
    (acc : BT ZOmega d) :
    (foldRowUpperOmega7 orb6 blk pa ipa (zoConjFast ca) rest acc).dotC ZOmega.toC val =
      acc.dotC ZOmega.toC val +
        (rest.map fun q => star ca.toC * q.2.2.toC * val (wbOrbFast7 orb6 blk pa ipa q.1 q.2.1)).sum := by
  induction rest generalizing acc with
  | nil => simp [foldRowUpperOmega7]
  | cons q qs ih =>
    rcases q with ⟨pb, ipb, cb⟩
    have hq := hbound (pb, ipb, cb) (by simp)
    have hqs : ∀ x ∈ qs, wbOrbFast7 orb6 blk pa ipa x.1 x.2.1 < 2 ^ d :=
      fun x hx => hbound x (by simp [hx])
    dsimp only [foldRowUpperOmega7]
    rw [strictNat_eq, strictZOmega_eq, strictBT_eq, addAtFastOmega_eq, ih hqs,
      BT.dotC_addAt ZOmega.add ZOmega.toC ZOmega.toC_add acc _ hq,
      zoMulFast_eq, zoConjFast_eq, ZOmega.toC_mul, ZOmega.toC_conj]
    simp only [List.map_cons, List.sum_cons]; ring

private lemma foldUpperOnlyOmega7_dotC {d : ℕ}
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) (val : Nat → ℂ)
    (l : List (P7 × P7 × ZOmega))
    (hbound : ∀ p ∈ l, ∀ q ∈ l, wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1 < 2 ^ d)
    (acc : BT ZOmega d) :
    (foldUpperOnlyOmega7 orb6 blk l acc).dotC ZOmega.toC val =
      acc.dotC ZOmega.toC val +
        upperPairsSum7 (fun p q => star p.2.2.toC * q.2.2.toC * val (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1)) l := by
  induction l generalizing acc with
  | nil => simp [foldUpperOnlyOmega7, upperPairsSum7]
  | cons p rest ih =>
    rcases p with ⟨pa, ipa, ca⟩
    have hrest : ∀ x ∈ rest, ∀ y ∈ rest, wbOrbFast7 orb6 blk x.1 x.2.1 y.1 y.2.1 < 2 ^ d :=
      fun x hx y hy => hbound x (by simp [hx]) y (by simp [hy])
    have hrow : ∀ q ∈ rest, wbOrbFast7 orb6 blk pa ipa q.1 q.2.1 < 2 ^ d :=
      fun q hq => hbound (pa, ipa, ca) (by simp) q (by simp [hq])
    dsimp only [foldUpperOnlyOmega7]
    rw [strictZOmega_eq, strictBT_eq, ih hrest, foldRowUpperOmega7_dotC orb6 blk val pa ipa ca rest hrow]
    simp only [upperPairsSum7]; ring

private lemma foldDiagOmega7_dotC {d : ℕ}
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) (val : Nat → ℂ)
    (l : List (P7 × P7 × ZOmega))
    (hbound : ∀ p ∈ l, wbOrbFast7 orb6 blk p.1 p.2.1 p.1 p.2.1 < 2 ^ d)
    (acc : BT ZOmega d) :
    (foldDiagOmega7 orb6 blk l acc).dotC ZOmega.toC val =
      acc.dotC ZOmega.toC val +
        (l.map fun p => star p.2.2.toC * p.2.2.toC * val (wbOrbFast7 orb6 blk p.1 p.2.1 p.1 p.2.1)).sum := by
  induction l generalizing acc with
  | nil => simp [foldDiagOmega7]
  | cons p rest ih =>
    rcases p with ⟨pa, ipa, ca⟩
    have hp := hbound (pa, ipa, ca) (by simp)
    have hrest : ∀ x ∈ rest, wbOrbFast7 orb6 blk x.1 x.2.1 x.1 x.2.1 < 2 ^ d :=
      fun x hx => hbound x (by simp [hx])
    dsimp only [foldDiagOmega7]
    rw [strictNat_eq, strictZOmega_eq, strictZOmega_eq, strictBT_eq, addAtFastOmega_eq, ih hrest,
      BT.dotC_addAt ZOmega.add ZOmega.toC ZOmega.toC_add acc _ hp,
      zoMulFast_eq, zoConjFast_eq, ZOmega.toC_mul, ZOmega.toC_conj]
    simp only [List.map_cons, List.sum_cons]; ring

private lemma symmetrizeOmega7_dotC {d : ℕ} (invOrb : Nat → Nat) (upperBT : BT ZOmega d) (val : Nat → ℂ) :
    ∀ (n : ℕ) (acc : BT ZOmega d),
      (∀ k < n, k < 2 ^ d ∧ invOrb k < 2 ^ d) →
      (symmetrizeOmega7 invOrb upperBT n acc).dotC ZOmega.toC val =
        acc.dotC ZOmega.toC val +
          ∑ i : Fin n, ((upperBT.get i.1).toC * val i.1 + star (upperBT.get i.1).toC * val (invOrb i.1))
  | 0, acc, _ => by simp [symmetrizeOmega7]
  | n + 1, acc, hbd => by
    have hn : n < 2 ^ d ∧ invOrb n < 2 ^ d := hbd n (Nat.lt_succ_self n)
    have hprev : ∀ k < n, k < 2 ^ d ∧ invOrb k < 2 ^ d :=
      fun k hk => hbd k (Nat.lt_trans hk (Nat.lt_succ_self n))
    rw [Fin.sum_univ_castSucc]
    dsimp only [symmetrizeOmega7]
    rw [strictZOmega_eq]
    rcases hv : upperBT.get n with ⟨va, vb⟩
    dsimp only
    split
    · change (symmetrizeOmega7 invOrb upperBT n acc).dotC ZOmega.toC val = _
      rw [symmetrizeOmega7_dotC invOrb upperBT val n acc hprev]
      simp_all [Fin.val_castSucc, Fin.val_last, ZOmega.toC]
    · rw [strictNat_eq, strictBT_eq, strictZOmega_eq, strictBT_eq,
        addAtFastOmega_eq, addAtFastOmega_eq,
        symmetrizeOmega7_dotC invOrb upperBT val n _ hprev,
        BT.dotC_addAt ZOmega.add ZOmega.toC ZOmega.toC_add _ _ hn.2,
        BT.dotC_addAt ZOmega.add ZOmega.toC ZOmega.toC_add acc _ hn.1,
        zoConjFast_eq, ZOmega.toC_conj]
      simp only [Fin.val_castSucc, Fin.val_last, hv]; ring

open scoped Classical in
theorem termOmegaGen_dotC_nonneg7 {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d)
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (horb6 : ∀ k : Fin 5040,
      orb6 (p7OfNat k.1).p0 (p7OfNat k.1).p1 (p7OfNat k.1).p2 (p7OfNat k.1).p3
        (p7OfNat k.1).p4 (p7OfNat k.1).p5 = O.orb k.1)
    (invOrbFast : Nat → Nat)
    (hinvFast : ∀ c : Fin norb, invOrbFast c.1 = O.invOrb c.1)
    (blk : WB7Canon) (piIdx : Fin 5040) (cs : List (Fin blk.rd × ZOmega))
    (preCs : List (P7 × P7 × ZOmega)) (hpre : mkPreCs7 blk piIdx cs = preCs)
    (resBT : BT ZOmega d) (hbt : evalPreCsOmegaFast7 (d := d) norb orb6 invOrbFast blk preCs = resBT)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (resBT.dotC ZOmega.toC (orbSum7 O A)).re := by
  subst hbt; subst hpre
  unfold evalPreCsOmegaFast7
  rw [strictBT_eq, strictBT_eq]
  have hpair_lt : ∀ p ∈ mkPreCs7 blk piIdx cs, ∀ q ∈ mkPreCs7 blk piIdx cs,
      wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1 < norb ∧
      wbOrbFast7 orb6 blk q.1 q.2.1 p.1 p.2.1 =
        invOrbFast (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1) := by
    intro p hp q hq
    rcases List.mem_map.mp hp with ⟨⟨a, ca⟩, _, rfl⟩
    rcases List.mem_map.mp hq with ⟨⟨b, cb⟩, _, rfl⟩
    dsimp only
    rw [wbOrbFast7_eq O orb6 horb6 blk piIdx a b, wbOrbFast7_eq O orb6 horb6 blk piIdx b a]
    let k_ab := finOfPerm7 (perm7OfFin piIdx * blk.tbl a b * (perm7OfFin piIdx)⁻¹)
    have hlt : O.orb k_ab.1 < norb := O.orb_lt k_ab
    refine ⟨hlt, ?_⟩
    rw [hinvFast ⟨O.orb k_ab.1, hlt⟩]
    have hinv_ab :
        perm7OfFin piIdx * blk.tbl b a * (perm7OfFin piIdx)⁻¹ = (perm7OfFin k_ab)⁻¹ := by
      dsimp only [k_ab]; rw [perm7OfFin_finOfPerm7, ← blk.tbl_inv a b]; group
    rw [hinv_ab, O.invOrb_spec k_ab]
  have hsym_bd : ∀ k < norb, k < 2 ^ d ∧ invOrbFast k < 2 ^ d := fun k hk => by
    rw [hinvFast ⟨k, hk⟩]
    exact ⟨lt_of_lt_of_le hk O.hnorb, lt_of_lt_of_le (O.invOrb_lt ⟨k, hk⟩) O.hnorb⟩
  set upperBT := foldUpperOnlyOmega7 (d := d) orb6 blk (mkPreCs7 blk piIdx cs) (BT.zero ZOmega.zero d)
  set diagBT := foldDiagOmega7 (d := d) orb6 blk (mkPreCs7 blk piIdx cs) (BT.zero ZOmega.zero d)
  rw [symmetrizeOmega7_dotC invOrbFast upperBT (orbSum7 O A) norb diagBT hsym_bd]
  let valSelf : Nat → ℂ := fun o => if o < norb then orbSum7 O A o else 0
  let valConj : Nat → ℂ := fun o => if o < norb then orbSum7 O A (invOrbFast o) else 0
  have hsum_split :
      ∑ i : Fin norb, ((upperBT.get i.1).toC * orbSum7 O A i.1 +
          star (upperBT.get i.1).toC * orbSum7 O A (invOrbFast i.1)) =
        upperBT.dotC ZOmega.toC valSelf + star (upperBT.dotC ZOmega.toC (fun o => star (valConj o))) := by
    have h1 :
        ∑ i : Fin norb, (upperBT.get i.1).toC * orbSum7 O A i.1 = upperBT.dotC ZOmega.toC valSelf := by
      unfold BT.dotC
      have hf :
          ∑ i : Fin (2 ^ d), (upperBT.get i.1).toC * valSelf i.1 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ d) => i.1 < norb),
            (upperBT.get i.1).toC * valSelf i.1 := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.1 < norb <;> simp [hi, valSelf]
      rw [hf]
      refine Finset.sum_bij (fun (c : Fin norb) _ => (⟨c.1, lt_of_lt_of_le c.2 O.hnorb⟩ : Fin (2 ^ d)))
        ?_ ?_ ?_ ?_
      · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩
      · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
      · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro c _; simp [valSelf, c.2]
    have h2 :
        ∑ i : Fin norb, star (upperBT.get i.1).toC * orbSum7 O A (invOrbFast i.1) =
          star (upperBT.dotC ZOmega.toC (fun o => star (valConj o))) := by
      unfold BT.dotC
      rw [star_sum]
      have hf :
          ∑ i : Fin (2 ^ d), star ((upperBT.get i.1).toC * star (valConj i.1)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ d) => i.1 < norb),
            star (upperBT.get i.1).toC * valConj i.1 := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.1 < norb
        · simp [hi, valConj, star_mul']
        · simp [hi, valConj]
      rw [hf]
      refine Finset.sum_bij (fun (c : Fin norb) _ => (⟨c.1, lt_of_lt_of_le c.2 O.hnorb⟩ : Fin (2 ^ d)))
        ?_ ?_ ?_ ?_
      · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩
      · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
      · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro c _; simp [valConj, c.2]
    rw [Finset.sum_add_distrib, h1, h2]
  rw [hsum_split]
  have hdiag_eq :
      diagBT.dotC ZOmega.toC (orbSum7 O A) =
        ((mkPreCs7 blk piIdx cs).map fun p =>
          star p.2.2.toC * p.2.2.toC * orbSum7 O A (wbOrbFast7 orb6 blk p.1 p.2.1 p.1 p.2.1)).sum := by
    dsimp only [diagBT]
    rw [foldDiagOmega7_dotC orb6 blk (orbSum7 O A) _
      (fun p hp => lt_of_lt_of_le (hpair_lt p hp p hp).1 O.hnorb),
      BT.dotC_zero ZOmega.zero ZOmega.toC ZOmega.toC_zero, zero_add]
  have hu1 :
      upperBT.dotC ZOmega.toC valSelf =
        upperPairsSum7 (fun p q =>
          star p.2.2.toC * q.2.2.toC * orbSum7 O A (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1))
          (mkPreCs7 blk piIdx cs) := by
    dsimp only [upperBT]
    rw [foldUpperOnlyOmega7_dotC orb6 blk valSelf _
      (fun p hp q hq => lt_of_lt_of_le (hpair_lt p hp q hq).1 O.hnorb),
      BT.dotC_zero ZOmega.zero ZOmega.toC ZOmega.toC_zero, zero_add]
    refine upperPairsSum7_congr _ fun p hp q hq => ?_
    simp [valSelf, (hpair_lt p hp q hq).1]
  have hu2 :
      star (upperBT.dotC ZOmega.toC (fun o => star (valConj o))) =
        upperPairsSum7 (fun p q =>
          star q.2.2.toC * p.2.2.toC * orbSum7 O A (wbOrbFast7 orb6 blk q.1 q.2.1 p.1 p.2.1))
          (mkPreCs7 blk piIdx cs) := by
    dsimp only [upperBT]
    rw [foldUpperOnlyOmega7_dotC orb6 blk (fun o => star (valConj o)) _
      (fun p hp q hq => lt_of_lt_of_le (hpair_lt p hp q hq).1 O.hnorb),
      BT.dotC_zero ZOmega.zero ZOmega.toC ZOmega.toC_zero, zero_add, upperPairsSum7_star]
    refine upperPairsSum7_congr _ fun p hp q hq => ?_
    have hlt := hpair_lt p hp q hq
    simp only [valConj, if_pos hlt.1, ← hlt.2, star_mul', star_star]
    ring
  rw [hdiag_eq, hu1, hu2, ← upperPairsSum7_add,
    diag_add_upper_eq_double_sum7 (fun p : P7 × P7 × ZOmega => p.2.2.toC)
      (fun p q => orbSum7 O A (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1)) (mkPreCs7 blk piIdx cs)]
  let fPair : Fin blk.rd → Fin blk.rd → ℂ := fun a b =>
    ∑ g : H, permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹)
  have hmap :
      ((mkPreCs7 blk piIdx cs).map fun p => ((mkPreCs7 blk piIdx cs).map fun q =>
        star p.2.2.toC * q.2.2.toC * orbSum7 O A (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1)).sum).sum =
      ((cs.map fun p => (p.1, p.2.toC)).map fun p =>
        ((cs.map fun q => (q.1, q.2.toC)).map fun q =>
          star p.2 * q.2 * fPair p.1 q.1).sum).sum := by
    simp only [mkPreCs7, List.map_map, Function.comp_def]
    congr 1; refine List.map_congr_left fun p _ => ?_
    congr 1; refine List.map_congr_left fun q _ => ?_
    rw [wbOrbFast7_eq O orb6 horb6 blk piIdx p.1 q.1, ← orbSum7_eq O A]
    congr 1; refine Finset.sum_congr rfl fun g _ => ?_
    rw [perm7OfFin_finOfPerm7]; apply congrArg (permProd A); group
  rw [hmap, sparse_double_sum_eq7 (cs.map fun p => (p.1, p.2.toC)) fPair]
  let cVec : Fin blk.rd → ℂ := fun a =>
    (((cs.map fun p => (p.1, p.2.toC)).filter fun p => p.1 == a).map fun p => p.2).sum
  have hswap :
      ∑ a : Fin blk.rd, ∑ b : Fin blk.rd, star (cVec a) * cVec b * fPair a b =
      ∑ g : H, ∑ a : Fin blk.rd, ∑ b : Fin blk.rd,
        star (cVec a) * cVec b *
          permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹) := by
    dsimp only [fPair]
    calc
      ∑ a, ∑ b, star (cVec a) * cVec b *
            ∑ g : H, permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹)
          = ∑ a, ∑ b, ∑ g : H, star (cVec a) * cVec b *
              permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
      _ = ∑ a, ∑ g : H, ∑ b, star (cVec a) * cVec b *
            permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap, Complex.re_sum]
  exact Finset.sum_nonneg fun g _ =>
    gram_sos_conj_nonneg blk.tbl (fun hB => blk.sos_nonneg hB) hA (g.1 * perm7OfFin piIdx) cVec

/-! #### 5D. `ZBeta7` Fast Soundness -/

private lemma foldRowUpperBeta7_dotC {d : ℕ}
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) (val : Nat → ℂ)
    (pa ipa : P7) (ca : ZBeta7) (rest : List (P7 × P7 × ZBeta7))
    (hbound : ∀ q ∈ rest, wbOrbFast7 orb6 blk pa ipa q.1 q.2.1 < 2 ^ d)
    (acc : BT ZBeta7 d) :
    (foldRowUpperBeta7 orb6 blk pa ipa (zb7ConjFast ca) rest acc).dotC ZBeta7.toC val =
      acc.dotC ZBeta7.toC val +
        (rest.map fun q => star ca.toC * q.2.2.toC * val (wbOrbFast7 orb6 blk pa ipa q.1 q.2.1)).sum := by
  induction rest generalizing acc with
  | nil => simp [foldRowUpperBeta7]
  | cons q qs ih =>
    rcases q with ⟨pb, ipb, cb⟩
    have hq := hbound (pb, ipb, cb) (by simp)
    have hqs : ∀ x ∈ qs, wbOrbFast7 orb6 blk pa ipa x.1 x.2.1 < 2 ^ d :=
      fun x hx => hbound x (by simp [hx])
    dsimp only [foldRowUpperBeta7]
    rw [strictNat_eq, strictZBeta7_eq, strictBT_eq, addAtFastBeta7_eq, ih hqs,
      BT.dotC_addAt ZBeta7.add ZBeta7.toC ZBeta7.toC_add acc _ hq,
      zb7MulFast_eq, zb7ConjFast_eq, ZBeta7.toC_mul, ZBeta7.toC_conj]
    simp only [List.map_cons, List.sum_cons]; ring

private lemma foldUpperOnlyBeta7_dotC {d : ℕ}
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) (val : Nat → ℂ)
    (l : List (P7 × P7 × ZBeta7))
    (hbound : ∀ p ∈ l, ∀ q ∈ l, wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1 < 2 ^ d)
    (acc : BT ZBeta7 d) :
    (foldUpperOnlyBeta7 orb6 blk l acc).dotC ZBeta7.toC val =
      acc.dotC ZBeta7.toC val +
        upperPairsSum7 (fun p q => star p.2.2.toC * q.2.2.toC * val (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1)) l := by
  induction l generalizing acc with
  | nil => simp [foldUpperOnlyBeta7, upperPairsSum7]
  | cons p rest ih =>
    rcases p with ⟨pa, ipa, ca⟩
    have hrest : ∀ x ∈ rest, ∀ y ∈ rest, wbOrbFast7 orb6 blk x.1 x.2.1 y.1 y.2.1 < 2 ^ d :=
      fun x hx y hy => hbound x (by simp [hx]) y (by simp [hy])
    have hrow : ∀ q ∈ rest, wbOrbFast7 orb6 blk pa ipa q.1 q.2.1 < 2 ^ d :=
      fun q hq => hbound (pa, ipa, ca) (by simp) q (by simp [hq])
    dsimp only [foldUpperOnlyBeta7]
    rw [strictZBeta7_eq, strictBT_eq, ih hrest, foldRowUpperBeta7_dotC orb6 blk val pa ipa ca rest hrow]
    simp only [upperPairsSum7]; ring

private lemma foldDiagBeta7_dotC {d : ℕ}
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (blk : WB7Canon) (val : Nat → ℂ)
    (l : List (P7 × P7 × ZBeta7))
    (hbound : ∀ p ∈ l, wbOrbFast7 orb6 blk p.1 p.2.1 p.1 p.2.1 < 2 ^ d)
    (acc : BT ZBeta7 d) :
    (foldDiagBeta7 orb6 blk l acc).dotC ZBeta7.toC val =
      acc.dotC ZBeta7.toC val +
        (l.map fun p => star p.2.2.toC * p.2.2.toC * val (wbOrbFast7 orb6 blk p.1 p.2.1 p.1 p.2.1)).sum := by
  induction l generalizing acc with
  | nil => simp [foldDiagBeta7]
  | cons p rest ih =>
    rcases p with ⟨pa, ipa, ca⟩
    have hp := hbound (pa, ipa, ca) (by simp)
    have hrest : ∀ x ∈ rest, wbOrbFast7 orb6 blk x.1 x.2.1 x.1 x.2.1 < 2 ^ d :=
      fun x hx => hbound x (by simp [hx])
    dsimp only [foldDiagBeta7]
    rw [strictNat_eq, strictZBeta7_eq, strictZBeta7_eq, strictBT_eq, addAtFastBeta7_eq, ih hrest,
      BT.dotC_addAt ZBeta7.add ZBeta7.toC ZBeta7.toC_add acc _ hp,
      zb7MulFast_eq, zb7ConjFast_eq, ZBeta7.toC_mul, ZBeta7.toC_conj]
    simp only [List.map_cons, List.sum_cons]; ring

private lemma symmetrizeBeta7_dotC {d : ℕ} (invOrb : Nat → Nat) (upperBT : BT ZBeta7 d) (val : Nat → ℂ) :
    ∀ (n : ℕ) (acc : BT ZBeta7 d),
      (∀ k < n, k < 2 ^ d ∧ invOrb k < 2 ^ d) →
      (symmetrizeBeta7 invOrb upperBT n acc).dotC ZBeta7.toC val =
        acc.dotC ZBeta7.toC val +
          ∑ i : Fin n, ((upperBT.get i.1).toC * val i.1 + star (upperBT.get i.1).toC * val (invOrb i.1))
  | 0, acc, _ => by simp [symmetrizeBeta7]
  | n + 1, acc, hbd => by
    have hn : n < 2 ^ d ∧ invOrb n < 2 ^ d := hbd n (Nat.lt_succ_self n)
    have hprev : ∀ k < n, k < 2 ^ d ∧ invOrb k < 2 ^ d :=
      fun k hk => hbd k (Nat.lt_trans hk (Nat.lt_succ_self n))
    rw [Fin.sum_univ_castSucc]
    dsimp only [symmetrizeBeta7]
    rw [strictZBeta7_eq]
    rcases hv : upperBT.get n with ⟨va, vb⟩
    dsimp only
    split
    · change (symmetrizeBeta7 invOrb upperBT n acc).dotC ZBeta7.toC val = _
      rw [symmetrizeBeta7_dotC invOrb upperBT val n acc hprev]
      simp_all [Fin.val_castSucc, Fin.val_last, ZBeta7.toC]
    · rw [strictNat_eq, strictBT_eq, strictZBeta7_eq, strictBT_eq,
        addAtFastBeta7_eq, addAtFastBeta7_eq,
        symmetrizeBeta7_dotC invOrb upperBT val n _ hprev,
        BT.dotC_addAt ZBeta7.add ZBeta7.toC ZBeta7.toC_add _ _ hn.2,
        BT.dotC_addAt ZBeta7.add ZBeta7.toC ZBeta7.toC_add acc _ hn.1,
        zb7ConjFast_eq, ZBeta7.toC_conj]
      simp only [Fin.val_castSucc, Fin.val_last, hv]; ring

open scoped Classical in
theorem termBeta7Gen_dotC_nonneg7 {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d)
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (horb6 : ∀ k : Fin 5040,
      orb6 (p7OfNat k.1).p0 (p7OfNat k.1).p1 (p7OfNat k.1).p2 (p7OfNat k.1).p3
        (p7OfNat k.1).p4 (p7OfNat k.1).p5 = O.orb k.1)
    (invOrbFast : Nat → Nat)
    (hinvFast : ∀ c : Fin norb, invOrbFast c.1 = O.invOrb c.1)
    (blk : WB7Canon) (piIdx : Fin 5040) (cs : List (Fin blk.rd × ZBeta7))
    (preCs : List (P7 × P7 × ZBeta7)) (hpre : mkPreCs7 blk piIdx cs = preCs)
    (resBT : BT ZBeta7 d) (hbt : evalPreCsBeta7Fast7 (d := d) norb orb6 invOrbFast blk preCs = resBT)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (resBT.dotC ZBeta7.toC (orbSum7 O A)).re := by
  subst hbt; subst hpre
  unfold evalPreCsBeta7Fast7
  rw [strictBT_eq, strictBT_eq]
  have hpair_lt : ∀ p ∈ mkPreCs7 blk piIdx cs, ∀ q ∈ mkPreCs7 blk piIdx cs,
      wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1 < norb ∧
      wbOrbFast7 orb6 blk q.1 q.2.1 p.1 p.2.1 =
        invOrbFast (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1) := by
    intro p hp q hq
    rcases List.mem_map.mp hp with ⟨⟨a, ca⟩, _, rfl⟩
    rcases List.mem_map.mp hq with ⟨⟨b, cb⟩, _, rfl⟩
    dsimp only
    rw [wbOrbFast7_eq O orb6 horb6 blk piIdx a b, wbOrbFast7_eq O orb6 horb6 blk piIdx b a]
    let k_ab := finOfPerm7 (perm7OfFin piIdx * blk.tbl a b * (perm7OfFin piIdx)⁻¹)
    have hlt : O.orb k_ab.1 < norb := O.orb_lt k_ab
    refine ⟨hlt, ?_⟩
    rw [hinvFast ⟨O.orb k_ab.1, hlt⟩]
    have hinv_ab :
        perm7OfFin piIdx * blk.tbl b a * (perm7OfFin piIdx)⁻¹ = (perm7OfFin k_ab)⁻¹ := by
      dsimp only [k_ab]; rw [perm7OfFin_finOfPerm7, ← blk.tbl_inv a b]; group
    rw [hinv_ab, O.invOrb_spec k_ab]
  have hsym_bd : ∀ k < norb, k < 2 ^ d ∧ invOrbFast k < 2 ^ d := fun k hk => by
    rw [hinvFast ⟨k, hk⟩]
    exact ⟨lt_of_lt_of_le hk O.hnorb, lt_of_lt_of_le (O.invOrb_lt ⟨k, hk⟩) O.hnorb⟩
  set upperBT := foldUpperOnlyBeta7 (d := d) orb6 blk (mkPreCs7 blk piIdx cs) (BT.zero ZBeta7.zero d)
  set diagBT := foldDiagBeta7 (d := d) orb6 blk (mkPreCs7 blk piIdx cs) (BT.zero ZBeta7.zero d)
  rw [symmetrizeBeta7_dotC invOrbFast upperBT (orbSum7 O A) norb diagBT hsym_bd]
  let valSelf : Nat → ℂ := fun o => if o < norb then orbSum7 O A o else 0
  let valConj : Nat → ℂ := fun o => if o < norb then orbSum7 O A (invOrbFast o) else 0
  have hsum_split :
      ∑ i : Fin norb, ((upperBT.get i.1).toC * orbSum7 O A i.1 +
          star (upperBT.get i.1).toC * orbSum7 O A (invOrbFast i.1)) =
        upperBT.dotC ZBeta7.toC valSelf + star (upperBT.dotC ZBeta7.toC (fun o => star (valConj o))) := by
    have h1 :
        ∑ i : Fin norb, (upperBT.get i.1).toC * orbSum7 O A i.1 = upperBT.dotC ZBeta7.toC valSelf := by
      unfold BT.dotC
      have hf :
          ∑ i : Fin (2 ^ d), (upperBT.get i.1).toC * valSelf i.1 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ d) => i.1 < norb),
            (upperBT.get i.1).toC * valSelf i.1 := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.1 < norb <;> simp [hi, valSelf]
      rw [hf]
      refine Finset.sum_bij (fun (c : Fin norb) _ => (⟨c.1, lt_of_lt_of_le c.2 O.hnorb⟩ : Fin (2 ^ d)))
        ?_ ?_ ?_ ?_
      · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩
      · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
      · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro c _; simp [valSelf, c.2]
    have h2 :
        ∑ i : Fin norb, star (upperBT.get i.1).toC * orbSum7 O A (invOrbFast i.1) =
          star (upperBT.dotC ZBeta7.toC (fun o => star (valConj o))) := by
      unfold BT.dotC
      rw [star_sum]
      have hf :
          ∑ i : Fin (2 ^ d), star ((upperBT.get i.1).toC * star (valConj i.1)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ d) => i.1 < norb),
            star (upperBT.get i.1).toC * valConj i.1 := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.1 < norb
        · simp [hi, valConj, star_mul']
        · simp [hi, valConj]
      rw [hf]
      refine Finset.sum_bij (fun (c : Fin norb) _ => (⟨c.1, lt_of_lt_of_le c.2 O.hnorb⟩ : Fin (2 ^ d)))
        ?_ ?_ ?_ ?_
      · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩
      · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
      · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro c _; simp [valConj, c.2]
    rw [Finset.sum_add_distrib, h1, h2]
  rw [hsum_split]
  have hdiag_eq :
      diagBT.dotC ZBeta7.toC (orbSum7 O A) =
        ((mkPreCs7 blk piIdx cs).map fun p =>
          star p.2.2.toC * p.2.2.toC * orbSum7 O A (wbOrbFast7 orb6 blk p.1 p.2.1 p.1 p.2.1)).sum := by
    dsimp only [diagBT]
    rw [foldDiagBeta7_dotC orb6 blk (orbSum7 O A) _
      (fun p hp => lt_of_lt_of_le (hpair_lt p hp p hp).1 O.hnorb),
      BT.dotC_zero ZBeta7.zero ZBeta7.toC ZBeta7.toC_zero, zero_add]
  have hu1 :
      upperBT.dotC ZBeta7.toC valSelf =
        upperPairsSum7 (fun p q =>
          star p.2.2.toC * q.2.2.toC * orbSum7 O A (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1))
          (mkPreCs7 blk piIdx cs) := by
    dsimp only [upperBT]
    rw [foldUpperOnlyBeta7_dotC orb6 blk valSelf _
      (fun p hp q hq => lt_of_lt_of_le (hpair_lt p hp q hq).1 O.hnorb),
      BT.dotC_zero ZBeta7.zero ZBeta7.toC ZBeta7.toC_zero, zero_add]
    refine upperPairsSum7_congr _ fun p hp q hq => ?_
    simp [valSelf, (hpair_lt p hp q hq).1]
  have hu2 :
      star (upperBT.dotC ZBeta7.toC (fun o => star (valConj o))) =
        upperPairsSum7 (fun p q =>
          star q.2.2.toC * p.2.2.toC * orbSum7 O A (wbOrbFast7 orb6 blk q.1 q.2.1 p.1 p.2.1))
          (mkPreCs7 blk piIdx cs) := by
    dsimp only [upperBT]
    rw [foldUpperOnlyBeta7_dotC orb6 blk (fun o => star (valConj o)) _
      (fun p hp q hq => lt_of_lt_of_le (hpair_lt p hp q hq).1 O.hnorb),
      BT.dotC_zero ZBeta7.zero ZBeta7.toC ZBeta7.toC_zero, zero_add, upperPairsSum7_star]
    refine upperPairsSum7_congr _ fun p hp q hq => ?_
    have hlt := hpair_lt p hp q hq
    simp only [valConj, if_pos hlt.1, ← hlt.2, star_mul', star_star]
    ring
  rw [hdiag_eq, hu1, hu2, ← upperPairsSum7_add,
    diag_add_upper_eq_double_sum7 (fun p : P7 × P7 × ZBeta7 => p.2.2.toC)
      (fun p q => orbSum7 O A (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1)) (mkPreCs7 blk piIdx cs)]
  let fPair : Fin blk.rd → Fin blk.rd → ℂ := fun a b =>
    ∑ g : H, permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹)
  have hmap :
      ((mkPreCs7 blk piIdx cs).map fun p => ((mkPreCs7 blk piIdx cs).map fun q =>
        star p.2.2.toC * q.2.2.toC * orbSum7 O A (wbOrbFast7 orb6 blk p.1 p.2.1 q.1 q.2.1)).sum).sum =
      ((cs.map fun p => (p.1, p.2.toC)).map fun p =>
        ((cs.map fun q => (q.1, q.2.toC)).map fun q =>
          star p.2 * q.2 * fPair p.1 q.1).sum).sum := by
    simp only [mkPreCs7, List.map_map, Function.comp_def]
    congr 1; refine List.map_congr_left fun p _ => ?_
    congr 1; refine List.map_congr_left fun q _ => ?_
    rw [wbOrbFast7_eq O orb6 horb6 blk piIdx p.1 q.1, ← orbSum7_eq O A]
    congr 1; refine Finset.sum_congr rfl fun g _ => ?_
    rw [perm7OfFin_finOfPerm7]; apply congrArg (permProd A); group
  rw [hmap, sparse_double_sum_eq7 (cs.map fun p => (p.1, p.2.toC)) fPair]
  let cVec : Fin blk.rd → ℂ := fun a =>
    (((cs.map fun p => (p.1, p.2.toC)).filter fun p => p.1 == a).map fun p => p.2).sum
  have hswap :
      ∑ a : Fin blk.rd, ∑ b : Fin blk.rd, star (cVec a) * cVec b * fPair a b =
      ∑ g : H, ∑ a : Fin blk.rd, ∑ b : Fin blk.rd,
        star (cVec a) * cVec b *
          permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹) := by
    dsimp only [fPair]
    calc
      ∑ a, ∑ b, star (cVec a) * cVec b *
            ∑ g : H, permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹)
          = ∑ a, ∑ b, ∑ g : H, star (cVec a) * cVec b *
              permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
      _ = ∑ a, ∑ g : H, ∑ b, star (cVec a) * cVec b *
            permProd A ((g.1 * perm7OfFin piIdx) * blk.tbl a b * (g.1 * perm7OfFin piIdx)⁻¹) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap, Complex.re_sum]
  exact Finset.sum_nonneg fun g _ =>
    gram_sos_conj_nonneg blk.tbl (fun hB => blk.sos_nonneg hB) hA (g.1 * perm7OfFin piIdx) cVec

/-! ### Section 6: Weighted-BT Sums, Sharded Combinators & `cert7_of_bt_nonneg` -/

def sumWeightedInt7 {d : ℕ} (items : List (ℕ × BT ℤ d)) : BT ℤ d :=
  sumWeightedBT (0 : ℤ) (· + ·) (fun (w : ℕ) (x : ℤ) => (w : ℤ) * x) items

def sumWeightedOmega7 {d : ℕ} (items : List (ℕ × BT ZOmega d)) : BT ZOmega d :=
  sumWeightedBT ZOmega.zero ZOmega.add (fun (w : ℕ) (x : ZOmega) => ZOmega.smulInt (w : ℤ) x) items

def sumWeightedBeta7 {d : ℕ} (items : List (ℕ × BT ZBeta7 d)) : BT ZBeta7 d :=
  sumWeightedBT ZBeta7.zero ZBeta7.add (fun (w : ℕ) (x : ZBeta7) => ZBeta7.smulInt (w : ℤ) x) items

open scoped Classical in
theorem sumWeightedInt7_dotC_nonneg {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d) {A : Matrix (Fin 7) (Fin 7) ℂ}
    (items : List (ℕ × BT ℤ d))
    (hbt : ∀ p ∈ items, 0 ≤ (p.2.dotC (fun x : ℤ => (x : ℂ)) (orbSum7 O A)).re) :
    0 ≤ ((sumWeightedInt7 items).dotC (fun x : ℤ => (x : ℂ)) (orbSum7 O A)).re :=
  sumWeightedBT_dotC_nonneg (fun x : ℤ => (x : ℂ)) (0 : ℤ) (· + ·) (fun x : ℤ => (x : ℂ))
    (by simp) (fun x y => by simp) (fun w : ℕ => (w : ℝ)) (fun (w : ℕ) (x : ℤ) => (w : ℤ) * x)
    (fun w x => by simp) (orbSum7 O A) items (fun p _ => Nat.cast_nonneg p.1) hbt

open scoped Classical in
theorem sumWeightedOmega7_dotC_nonneg {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d) {A : Matrix (Fin 7) (Fin 7) ℂ}
    (items : List (ℕ × BT ZOmega d))
    (hbt : ∀ p ∈ items, 0 ≤ (p.2.dotC ZOmega.toC (orbSum7 O A)).re) :
    0 ≤ ((sumWeightedOmega7 items).dotC ZOmega.toC (orbSum7 O A)).re :=
  sumWeightedBT_dotC_nonneg ZOmega.toC ZOmega.zero ZOmega.add ZOmega.toC
    ZOmega.toC_zero ZOmega.toC_add (fun w : ℕ => (w : ℝ))
    (fun (w : ℕ) (x : ZOmega) => ZOmega.smulInt (w : ℤ) x)
    (fun w x => by rw [ZOmega.toC_smulInt]; simp) (orbSum7 O A) items
    (fun p _ => Nat.cast_nonneg p.1) hbt

open scoped Classical in
theorem sumWeightedBeta7_dotC_nonneg {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d) {A : Matrix (Fin 7) (Fin 7) ℂ}
    (items : List (ℕ × BT ZBeta7 d))
    (hbt : ∀ p ∈ items, 0 ≤ (p.2.dotC ZBeta7.toC (orbSum7 O A)).re) :
    0 ≤ ((sumWeightedBeta7 items).dotC ZBeta7.toC (orbSum7 O A)).re :=
  sumWeightedBT_dotC_nonneg ZBeta7.toC ZBeta7.zero ZBeta7.add ZBeta7.toC
    ZBeta7.toC_zero ZBeta7.toC_add (fun w : ℕ => (w : ℝ))
    (fun (w : ℕ) (x : ZBeta7) => ZBeta7.smulInt (w : ℤ) x)
    (fun w x => by rw [ZBeta7.toC_smulInt]; simp) (orbSum7 O A) items
    (fun p _ => Nat.cast_nonneg p.1) hbt

open scoped Classical in
theorem cert7_of_bt_nonneg {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    {R_out : Type} (O : OrbitData7 H norb d)
    (toC_out : R_out → ℂ) (certBT : BT R_out d)
    (targetScaled : Fin norb → R_out) (targetOrb : Fin norb → ℂ)
    (htarg : ∀ c : Fin norb, toC_out (targetScaled c) = (O.orbSize c : ℂ) * targetOrb c)
    (hcheck : ∀ c : Fin norb, certBT.get c.1 = targetScaled c)
    {A : Matrix (Fin 7) (Fin 7) ℂ}
    (hbt_nonneg : 0 ≤ (certBT.dotC toC_out (orbSum7 O A)).re) :
    0 ≤ (∑ k : Fin 5040, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm7OfFin k)).re := by
  have hlhs_eq :
      (Fintype.card H : ℂ) *
        ∑ k : Fin 5040, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm7OfFin k) =
      certBT.dotC toC_out (orbSum7 O A) := by
    have h1 :
        (Fintype.card H : ℂ) *
          ∑ k : Fin 5040, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm7OfFin k) =
        ∑ k : Fin 5040, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * orbSum7 O A (O.orb k.1) := by
      calc
        (Fintype.card H : ℂ) *
            ∑ k : Fin 5040, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm7OfFin k)
            = ∑ _g : H, ∑ k : Fin 5040,
                targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm7OfFin k) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ g : H, ∑ k : Fin 5040,
              targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (g.1 * perm7OfFin k * g.1⁻¹) := by
              refine Finset.sum_congr rfl fun g _ => ?_
              calc
                ∑ k : Fin 5040, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm7OfFin k)
                    = ∑ k : Fin 5040,
                        targetOrb ⟨O.orb (finOfPerm7 (perm7OfFin k)).1, O.orb_lt _⟩ *
                          permProd A (perm7OfFin k) :=
                      Finset.sum_congr rfl fun k _ => by simp only [finOfPerm7_perm7OfFin]
                _ = ∑ k : Fin 5040,
                        targetOrb ⟨O.orb (finOfPerm7 (g.1 * perm7OfFin k * g.1⁻¹)).1, O.orb_lt _⟩ *
                          permProd A (g.1 * perm7OfFin k * g.1⁻¹) :=
                      (perm7_conj_sum_equiv g.1 (fun σ =>
                        targetOrb ⟨O.orb (finOfPerm7 σ).1, O.orb_lt _⟩ * permProd A σ)).symm
                _ = ∑ k : Fin 5040,
                        targetOrb ⟨O.orb k.1, O.orb_lt k⟩ *
                          permProd A (g.1 * perm7OfFin k * g.1⁻¹) := by
                      refine Finset.sum_congr rfl fun k _ => ?_
                      have hfin : (⟨O.orb (finOfPerm7 (g.1 * perm7OfFin k * g.1⁻¹)).1,
                          O.orb_lt _⟩ : Fin norb) = ⟨O.orb k.1, O.orb_lt k⟩ := Fin.ext (O.orb_conj_inv g k)
                      rw [hfin]
        _ = ∑ k : Fin 5040, ∑ g : H,
              targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (g.1 * perm7OfFin k * g.1⁻¹) :=
              Finset.sum_comm
        _ = ∑ k : Fin 5040, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * orbSum7 O A (O.orb k.1) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.mul_sum, orbSum7_eq O A k]
    rw [h1]
    have h2 :
        ∑ k : Fin 5040, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * orbSum7 O A (O.orb k.1) =
        ∑ c : Fin norb, toC_out (targetScaled c) * orbSum7 O A c.1 := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun k : Fin 5040 => (⟨O.orb k.1, O.orb_lt k⟩ : Fin norb))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hfilt :
          Finset.univ.filter (fun k : Fin 5040 => (⟨O.orb k.1, O.orb_lt k⟩ : Fin norb) = c) =
          Finset.univ.filter (fun k : Fin 5040 => O.orb k.1 = c.1) := by
        ext k; simp [Fin.ext_iff]
      rw [hfilt]
      have hconst :
          ∑ k ∈ Finset.univ.filter (fun k : Fin 5040 => O.orb k.1 = c.1),
            targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * orbSum7 O A (O.orb k.1) =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin 5040 => O.orb k.1 = c.1),
            (targetOrb c * orbSum7 O A c.1) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkc : O.orb k.1 = c.1 := (Finset.mem_filter.mp hk).2
        have hkf : (⟨O.orb k.1, O.orb_lt k⟩ : Fin norb) = c := Fin.ext hkc
        rw [hkf, hkc]
      rw [hconst, Finset.sum_const, O.orbSize_spec c, nsmul_eq_mul, htarg c]
      ring
    rw [h2]
    unfold BT.dotC
    have hsplit :
        ∑ i : Fin (2 ^ d), toC_out (certBT.get i.1) * orbSum7 O A i.1 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ d) => i.1 < norb),
          toC_out (certBT.get i.1) * orbSum7 O A i.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 < norb
      · simp [hi]
      · simp [hi, orbSum7]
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
      ∑ k : Fin 5040, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm7OfFin k)).re =
      (Fintype.card H : ℝ) *
      (∑ k : Fin 5040, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm7OfFin k)).re := by
    simp
  rw [hre] at hbt_nonneg
  have hcard_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by positivity
  exact nonneg_of_mul_nonneg_right hbt_nonneg hcard_pos

lemma forall_mem_nil_fast7 {α : Type} (P : α → Prop) : ∀ x ∈ ([] : List α), P x := by
  intro x hx; cases hx

lemma forall_mem_cons_fast7 {α : Type} {P : α → Prop} {a : α} {as : List α}
    (ha : P a) (has : ∀ x ∈ as, P x) : ∀ x ∈ a :: as, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact ha
  · exact has x h

/-- Compatibility aliases and `cert7_dotC_nonneg_of_orb` for `Order7Base`. -/
abbrev evalPreCsOmega7 := @evalPreCsOmegaFast7
abbrev evalPreCsHeegner7 := @evalPreCsBeta7Fast7
abbrev termIntGen7_dotC_nonneg := @termIntGen_dotC_nonneg7

open scoped Classical in
theorem cert7_dotC_nonneg_of_orb {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d) {R_out : Type} (toC_out : R_out → ℂ)
    (certBT : BT R_out d) (targetScaled : Fin norb → R_out) (targetOrb : Fin norb → ℂ)
    (htarg : ∀ c : Fin norb, toC_out (targetScaled c) = (O.orbSize c : ℂ) * targetOrb c)
    (hcheck : ∀ c : Fin norb, certBT.get c.1 = targetScaled c)
    {A : Matrix (Fin 7) (Fin 7) ℂ}
    (hbt_nonneg : 0 ≤ (certBT.dotC toC_out (orbSum7 O A)).re) :
    0 ≤ (∑ k : Fin 5040, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm7OfFin k)).re :=
  cert7_of_bt_nonneg O toC_out certBT targetScaled targetOrb htarg hcheck hbt_nonneg

end LiebOrder7
