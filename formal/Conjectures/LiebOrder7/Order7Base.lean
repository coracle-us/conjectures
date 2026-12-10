import Conjectures.LiebOrder7.OrbitsS7
import Conjectures.LiebOrder7.FastWBSOS7

/-!
# Lieb's Permanental Dominance Conjecture (Order 7): Certificate Infrastructure

Provides:
1. Additive & scaling combinators over `BT R d` (`btFoldInt`, `btFoldOmega`, `btFoldHeegner7`)
   preserving `0 ≤ (bt.dotC toC val).re`.
2. Chunked sparse rank-1 WB-SOS evaluator bridges (`cert_int_dominance`, `cert_omega_dominance`,
   `cert_heegner7_dominance`) linking `termIntGen7_dotC_nonneg` / `termRingFast7_dotC_nonneg`
   and `cert7_dotC_nonneg_of_orb` directly to `d_chi_H H (cte_char_* i) A ≤ A.permanent.re`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5 LiebOrder6

namespace LiebOrder7

/-! ## 1. `BT.map` and `BT.zipWith` Preserving `dotC.re ≥ 0` -/

lemma bt_get_map {α β : Type} (f : α → β) :
    ∀ {d : ℕ} (t : BT α d) (i : ℕ), (t.map f).get i = f (t.get i)
  | 0, .leaf _, _ => rfl
  | _ + 1, .node l r, i => by
    simp only [BT.map, BT.get]
    split_ifs <;> exact bt_get_map f _ _

lemma bt_get_zipWith {α β γ : Type} (f : α → β → γ) :
    ∀ {d : ℕ} (t1 : BT α d) (t2 : BT β d) (i : ℕ),
      (t1.zipWith f t2).get i = f (t1.get i) (t2.get i)
  | 0, .leaf _, .leaf _, _ => rfl
  | _ + 1, .node l1 r1, .node l2 r2, i => by
    simp only [BT.zipWith, BT.get]
    split_ifs <;> exact bt_get_zipWith f _ _ _

lemma bt_dotC_zipWith {R : Type} (addR : R → R → R) (toC : R → ℂ)
    (hadd : ∀ x y, toC (addR x y) = toC x + toC y)
    {d : ℕ} (t1 t2 : BT R d) (val : Nat → ℂ) :
    (t1.zipWith addR t2).dotC toC val = t1.dotC toC val + t2.dotC toC val := by
  unfold BT.dotC
  simp_rw [bt_get_zipWith, hadd, add_mul, Finset.sum_add_distrib]

lemma bt_dotC_map_smulNat {R : Type} (smulR : ℕ → R → R) (toC : R → ℂ)
    (hsmul : ∀ (w : ℕ) (x : R), toC (smulR w x) = (w : ℂ) * toC x)
    (w : ℕ) {d : ℕ} (t : BT R d) (val : Nat → ℂ) :
    (t.map (smulR w)).dotC toC val = (w : ℂ) * t.dotC toC val := by
  unfold BT.dotC
  simp_rw [bt_get_map, hsmul, mul_assoc, ← Finset.mul_sum]

private lemma re_natCast_mul (n : ℕ) (z : ℂ) : ((n : ℂ) * z).re = (n : ℝ) * z.re := by
  simp [Complex.mul_re]

lemma bt_dotC_re_nonneg_foldl {R : Type} (zR : R) (addR : R → R → R) (smulR : ℕ → R → R)
    (toC : R → ℂ)
    (_hz : toC zR = 0)
    (hadd : ∀ x y, toC (addR x y) = toC x + toC y)
    (hsmul : ∀ (w : ℕ) (x : R), toC (smulR w x) = (w : ℂ) * toC x)
    {d : ℕ} (val : Nat → ℂ)
    (acc : BT R d) (hacc : 0 ≤ (acc.dotC toC val).re)
    (ts : List (ℕ × BT R d)) (hts : ∀ p ∈ ts, 0 ≤ (p.2.dotC toC val).re) :
    0 ≤ ((ts.foldl (fun a p => a.zipWith addR (p.2.map (smulR p.1))) acc).dotC toC val).re := by
  induction ts generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun p hp => hts p (List.mem_cons_of_mem hd hp))
    rw [bt_dotC_zipWith addR toC hadd, bt_dotC_map_smulNat smulR toC hsmul]
    have hhd := hts hd List.mem_cons_self
    simp only [Complex.add_re, re_natCast_mul]
    exact add_nonneg hacc (mul_nonneg (Nat.cast_nonneg _) hhd)

/-! ## 2. Chunked Weighted Term Evaluators for `ℤ`, `ZOmega`, `ZHeegner7` -/

def evalChunkInt7 (norb d : ℕ) (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (invOrbFast : Nat → Nat)
    (ts : List (ℕ × Σ blk : WB7Canon, Fin 5040 × List (Fin blk.rd × ℤ))) : BT ℤ d :=
  ts.foldl (fun acc p =>
    acc.zipWith Int.add
      ((evalPreCsIntGen7 (d := d) norb orb6 invOrbFast p.2.1
        (mkPreCs7 p.2.1 p.2.2.1 p.2.2.2)).map (fun x => (p.1 : ℤ) * x))) (BT.zero 0 d)

lemma evalChunkInt7_dotC_nonneg {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d)
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (horb6 : ∀ k : Fin 5040,
      orb6 (p7OfNat k.1).p0 (p7OfNat k.1).p1 (p7OfNat k.1).p2
           (p7OfNat k.1).p3 (p7OfNat k.1).p4 (p7OfNat k.1).p5 = O.orb k.1)
    (invOrbFast : Nat → Nat)
    (hinvFast : ∀ c : Fin norb, invOrbFast c.1 = O.invOrb c.1)
    (ts : List (ℕ × Σ blk : WB7Canon, Fin 5040 × List (Fin blk.rd × ℤ)))
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ ((evalChunkInt7 norb d orb6 invOrbFast ts).dotC (Int.cast : ℤ → ℂ) (orbSum7 O A)).re := by
  unfold evalChunkInt7
  refine bt_dotC_re_nonneg_foldl (0 : ℤ) Int.add (fun w x => (w : ℤ) * x) (Int.cast : ℤ → ℂ)
    Int.cast_zero Int.cast_add (fun w x => by push_cast; rfl) (orbSum7 O A)
    (BT.zero (0 : ℤ) d) (by rw [BT.dotC_zero _ _ Int.cast_zero]; simp)
    (ts.map fun p => (p.1, evalPreCsIntGen7 (d := d) norb orb6 invOrbFast p.2.1 (mkPreCs7 p.2.1 p.2.2.1 p.2.2.2)))
    ?_ |>.trans_eq ?_
  · intro q hq
    rw [List.mem_map] at hq
    rcases hq with ⟨p, _, rfl⟩
    exact termIntGen7_dotC_nonneg O orb6 horb6 invOrbFast hinvFast
      p.2.1 p.2.2.1 p.2.2.2 _ rfl _ rfl hA
  · congr 1
    rw [List.foldl_map]

def foldSumIntBT (d : ℕ) (bs : List (BT ℤ d)) : BT ℤ d :=
  bs.foldl (fun acc b => acc.zipWith Int.add b) (BT.zero 0 d)

lemma foldSumIntBT_dotC_nonneg {d : ℕ} (val : Nat → ℂ) (bs : List (BT ℤ d))
    (hbs : ∀ b ∈ bs, 0 ≤ (b.dotC (Int.cast : ℤ → ℂ) val).re) :
    0 ≤ ((foldSumIntBT d bs).dotC (Int.cast : ℤ → ℂ) val).re := by
  unfold foldSumIntBT
  have h := bt_dotC_re_nonneg_foldl (0 : ℤ) Int.add (fun w x => (w : ℤ) * x) (Int.cast : ℤ → ℂ)
    Int.cast_zero Int.cast_add (fun w x => by push_cast; rfl) val
    (BT.zero (0 : ℤ) d) (by rw [BT.dotC_zero _ _ Int.cast_zero]; simp)
    (bs.map fun b => (1, b)) (fun q hq => by
      rw [List.mem_map] at hq; rcases hq with ⟨b, hb, rfl⟩; exact hbs b hb)
  have heq : (bs.map fun b => ((1 : ℕ), b)).foldl
      (fun a p => a.zipWith Int.add (p.2.map (fun x => ((p.1 : ℕ) : ℤ) * x))) (BT.zero 0 d) =
      bs.foldl (fun acc b => acc.zipWith Int.add b) (BT.zero 0 d) := by
    rw [List.foldl_map]
    refine congrArg (fun fn => List.foldl fn (BT.zero 0 d) bs) ?_
    funext a b
    simp only [Nat.cast_one, one_mul]
    have hm : b.map (fun x : ℤ => x) = b := by
      clear * -; induction b with
      | leaf _ => rfl
      | node l r ihl ihr => simp [BT.map, ihl, ihr]
    rw [hm]
  rw [← heq]
  exact h

def evalChunkOmega7 (norb d : ℕ) (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (invOrbFast : Nat → Nat)
    (ts : List (ℕ × Σ blk : WB7Canon, Fin 5040 × List (Fin blk.rd × ZOmega))) : BT ZOmega d :=
  ts.foldl (fun acc p =>
    acc.zipWith ZOmega.add
      ((evalPreCsOmega7 (d := d) norb orb6 invOrbFast p.2.1
        (mkPreCs7 p.2.1 p.2.2.1 p.2.2.2)).map (fun x => ZOmega.smulInt (p.1 : ℤ) x))) (BT.zero ZOmega.zero d)

lemma evalChunkOmega7_dotC_nonneg {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d)
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (horb6 : ∀ k : Fin 5040,
      orb6 (p7OfNat k.1).p0 (p7OfNat k.1).p1 (p7OfNat k.1).p2
           (p7OfNat k.1).p3 (p7OfNat k.1).p4 (p7OfNat k.1).p5 = O.orb k.1)
    (invOrbFast : Nat → Nat)
    (hinvFast : ∀ c : Fin norb, invOrbFast c.1 = O.invOrb c.1)
    (ts : List (ℕ × Σ blk : WB7Canon, Fin 5040 × List (Fin blk.rd × ZOmega)))
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ ((evalChunkOmega7 norb d orb6 invOrbFast ts).dotC ZOmega.toC (orbSum7 O A)).re := by
  unfold evalChunkOmega7
  have hsmul : ∀ (w : ℕ) (x : ZOmega), ZOmega.toC (ZOmega.smulInt (w : ℤ) x) = (w : ℂ) * ZOmega.toC x := by
    intro w x; simp [ZOmega.toC, ZOmega.smulInt]; ring
  refine (bt_dotC_re_nonneg_foldl ZOmega.zero ZOmega.add (fun w x => ZOmega.smulInt (w : ℤ) x)
    ZOmega.toC ZOmega.toC_zero ZOmega.toC_add hsmul (orbSum7 O A)
    (BT.zero ZOmega.zero d) (by rw [BT.dotC_zero _ _ ZOmega.toC_zero]; simp)
    (ts.map fun p => (p.1, evalPreCsOmega7 (d := d) norb orb6 invOrbFast p.2.1 (mkPreCs7 p.2.1 p.2.2.1 p.2.2.2)))
    fun q hq => by
      rw [List.mem_map] at hq
      rcases hq with ⟨p, _, rfl⟩
      exact termOmegaGen_dotC_nonneg7 O orb6 horb6 invOrbFast hinvFast
        p.2.1 p.2.2.1 p.2.2.2 _ rfl _ rfl hA).trans_eq (by rw [List.foldl_map])

def foldSumOmegaBT (d : ℕ) (bs : List (BT ZOmega d)) : BT ZOmega d :=
  bs.foldl (fun acc b => acc.zipWith ZOmega.add b) (BT.zero ZOmega.zero d)

lemma foldSumOmegaBT_dotC_nonneg {d : ℕ} (val : Nat → ℂ) (bs : List (BT ZOmega d))
    (hbs : ∀ b ∈ bs, 0 ≤ (b.dotC ZOmega.toC val).re) :
    0 ≤ ((foldSumOmegaBT d bs).dotC ZOmega.toC val).re := by
  unfold foldSumOmegaBT
  have hsmul : ∀ (w : ℕ) (x : ZOmega), ZOmega.toC (ZOmega.smulInt (w : ℤ) x) = (w : ℂ) * ZOmega.toC x := by
    intro w x; simp [ZOmega.toC, ZOmega.smulInt]; ring
  have h := bt_dotC_re_nonneg_foldl ZOmega.zero ZOmega.add (fun w x => ZOmega.smulInt (w : ℤ) x) ZOmega.toC
    ZOmega.toC_zero ZOmega.toC_add hsmul val
    (BT.zero ZOmega.zero d) (by rw [BT.dotC_zero _ _ ZOmega.toC_zero]; simp)
    (bs.map fun b => ((1 : ℕ), b)) (fun q hq => by
      rw [List.mem_map] at hq; rcases hq with ⟨b, hb, rfl⟩; exact hbs b hb)
  have heq : (bs.map fun b => ((1 : ℕ), b)).foldl
      (fun a p => a.zipWith ZOmega.add (p.2.map (fun x => ZOmega.smulInt (p.1 : ℤ) x))) (BT.zero ZOmega.zero d) =
      bs.foldl (fun acc b => acc.zipWith ZOmega.add b) (BT.zero ZOmega.zero d) := by
    rw [List.foldl_map]
    refine congrArg (fun fn => List.foldl fn (BT.zero ZOmega.zero d) bs) ?_
    funext a b
    simp only [Nat.cast_one]
    have hm : b.map (fun x : ZOmega => ZOmega.smulInt (1 : ℤ) x) = b := by
      clear * -; induction b with
      | leaf x => exact congrArg BT.leaf (by cases x; simp [ZOmega.smulInt])
      | node l r ihl ihr => simp [BT.map, ihl, ihr]
    rw [hm]
  rw [← heq]
  exact h

def evalChunkHeegner7 (norb d : ℕ) (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (invOrbFast : Nat → Nat)
    (ts : List (ℕ × Σ blk : WB7Canon, Fin 5040 × List (Fin blk.rd × ZHeegner7))) : BT ZHeegner7 d :=
  ts.foldl (fun acc p =>
    acc.zipWith ZHeegner7.add
      ((evalPreCsHeegner7 (d := d) norb orb6 invOrbFast p.2.1
        (mkPreCs7 p.2.1 p.2.2.1 p.2.2.2)).map (fun x => ZHeegner7.smulInt (p.1 : ℤ) x))) (BT.zero ZHeegner7.zero d)

lemma evalChunkHeegner7_dotC_nonneg {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d)
    (orb6 : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (horb6 : ∀ k : Fin 5040,
      orb6 (p7OfNat k.1).p0 (p7OfNat k.1).p1 (p7OfNat k.1).p2
           (p7OfNat k.1).p3 (p7OfNat k.1).p4 (p7OfNat k.1).p5 = O.orb k.1)
    (invOrbFast : Nat → Nat)
    (hinvFast : ∀ c : Fin norb, invOrbFast c.1 = O.invOrb c.1)
    (ts : List (ℕ × Σ blk : WB7Canon, Fin 5040 × List (Fin blk.rd × ZHeegner7)))
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ ((evalChunkHeegner7 norb d orb6 invOrbFast ts).dotC ZHeegner7.toC (orbSum7 O A)).re := by
  unfold evalChunkHeegner7
  refine (bt_dotC_re_nonneg_foldl ZHeegner7.zero ZHeegner7.add (fun w x => ZHeegner7.smulInt (w : ℤ) x)
    ZHeegner7.toC zheegner7_toC_zero ZHeegner7.toC_add zheegner7_toC_smulNat (orbSum7 O A)
    (BT.zero ZHeegner7.zero d) (by rw [BT.dotC_zero _ _ zheegner7_toC_zero]; simp)
    (ts.map fun p => (p.1, evalPreCsHeegner7 (d := d) norb orb6 invOrbFast p.2.1 (mkPreCs7 p.2.1 p.2.2.1 p.2.2.2)))
    fun q hq => by
      rw [List.mem_map] at hq
      rcases hq with ⟨p, _, rfl⟩
      exact termBeta7Gen_dotC_nonneg7 O orb6 horb6 invOrbFast hinvFast
        p.2.1 p.2.2.1 p.2.2.2 _ rfl _ rfl hA).trans_eq (by rw [List.foldl_map])

def foldSumHeegner7BT (d : ℕ) (bs : List (BT ZHeegner7 d)) : BT ZHeegner7 d :=
  bs.foldl (fun acc b => acc.zipWith ZHeegner7.add b) (BT.zero ZHeegner7.zero d)

lemma foldSumHeegner7BT_dotC_nonneg {d : ℕ} (val : Nat → ℂ) (bs : List (BT ZHeegner7 d))
    (hbs : ∀ b ∈ bs, 0 ≤ (b.dotC ZHeegner7.toC val).re) :
    0 ≤ ((foldSumHeegner7BT d bs).dotC ZHeegner7.toC val).re := by
  unfold foldSumHeegner7BT
  have h := bt_dotC_re_nonneg_foldl ZHeegner7.zero ZHeegner7.add (fun w x => ZHeegner7.smulInt (w : ℤ) x)
    ZHeegner7.toC zheegner7_toC_zero ZHeegner7.toC_add zheegner7_toC_smulNat val
    (BT.zero ZHeegner7.zero d) (by rw [BT.dotC_zero _ _ zheegner7_toC_zero]; simp)
    (bs.map fun b => ((1 : ℕ), b)) (fun q hq => by
      rw [List.mem_map] at hq; rcases hq with ⟨b, hb, rfl⟩; exact hbs b hb)
  have heq : (bs.map fun b => ((1 : ℕ), b)).foldl
      (fun a p => a.zipWith ZHeegner7.add (p.2.map (fun x => ZHeegner7.smulInt (p.1 : ℤ) x))) (BT.zero ZHeegner7.zero d) =
      bs.foldl (fun acc b => acc.zipWith ZHeegner7.add b) (BT.zero ZHeegner7.zero d) := by
    rw [List.foldl_map]
    refine congrArg (fun fn => List.foldl fn (BT.zero ZHeegner7.zero d) bs) ?_
    funext a b
    simp only [Nat.cast_one]
    have hm : b.map (fun x : ZHeegner7 => ZHeegner7.smulInt (1 : ℤ) x) = b := by
      clear * -; induction b with
      | leaf x => exact congrArg BT.leaf (by cases x; simp [ZBeta7.smulInt])
      | node l r ihl ihr => simp [BT.map, ihl, ihr]
    rw [hm]
  rw [← heq]
  exact h

/-! ## 3. Universal Certificate-to-Dominance Bridges -/

open scoped Classical in
theorem dominance_of_cert_orb7 {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d)
    {R_out : Type} (toC_out : R_out → ℂ) (certBT : BT R_out d)
    (targetScaled : Fin norb → R_out)
    (χ : H → ℂ) (_hχ_one : χ 1 ≠ 0)
    (hconj : ∀ g x : H, χ (g * x * g⁻¹) = χ x)
    (scale : ℕ) (hscale : 0 < scale)
    (htarg : ∀ c : Fin norb,
      toC_out (targetScaled c) =
        ((O.orbSize c : ℂ) * (scale : ℂ)) *
          (if h : perm7OfFin (O.rep c) ∈ H then (1 : ℂ) - (χ 1)⁻¹ * χ ⟨perm7OfFin (O.rep c), h⟩ else 1))
    (hcheck : ∀ c : Fin norb, certBT.get c.1 = targetScaled c)
    {A : Matrix (Fin 7) (Fin 7) ℂ}
    (hbt_nonneg : 0 ≤ (certBT.dotC toC_out (orbSum7 O A)).re) :
    (d_chi_H H χ A).re ≤ A.permanent.re := by
  let targetOrb : Fin norb → ℂ := fun c =>
    (scale : ℂ) * (if h : perm7OfFin (O.rep c) ∈ H then (1 : ℂ) - (χ 1)⁻¹ * χ ⟨perm7OfFin (O.rep c), h⟩ else 1)
  have htarg' : ∀ c : Fin norb, toC_out (targetScaled c) = (O.orbSize c : ℂ) * targetOrb c := by
    intro c
    dsimp [targetOrb]
    rw [htarg c]
    ring
  have hnonneg := cert7_dotC_nonneg_of_orb O toC_out certBT targetScaled targetOrb htarg' hcheck hbt_nonneg
  have hperm_eq : ∀ k : Fin 5040,
      targetOrb ⟨O.orb k.1, O.orb_lt k⟩ =
        (scale : ℂ) * ((1 : ℂ) - normChar5040 H χ k) := by
    intro k
    dsimp [targetOrb, normChar5040]
    let c : Fin norb := ⟨O.orb k.1, O.orb_lt k⟩
    have hconj_k := O.toRep_conj k
    let u : H := ⟨perm7OfFin (O.toRep k), O.toRep_mem k⟩
    have hmem : perm7OfFin (O.rep c) ∈ H ↔ perm7OfFin k ∈ H := by
      rw [← hconj_k]
      constructor
      · intro h
        have hm := H.mul_mem (H.mul_mem (O.toRep_mem k) h) (H.inv_mem (O.toRep_mem k))
        simpa [mul_assoc] using hm
      · intro hk
        exact H.mul_mem (H.mul_mem (H.inv_mem (O.toRep_mem k)) hk) (O.toRep_mem k)
    split_ifs with hr hk
    · have hinv_conj : u⁻¹ * ⟨perm7OfFin k, hk⟩ * u = ⟨perm7OfFin (O.rep c), hr⟩ :=
        Subtype.ext hconj_k
      have hch_eq : χ ⟨perm7OfFin (O.rep c), hr⟩ = χ ⟨perm7OfFin k, hk⟩ := by
        rw [← hinv_conj]
        have hc := hconj u⁻¹ ⟨perm7OfFin k, hk⟩
        simpa using hc
      rw [hch_eq]
    · exact absurd (hmem.mp ‹_›) ‹_›
    · exact absurd (hmem.mpr ‹_›) ‹_›
    · ring
  have hsum_eq :
      (∑ k : Fin 5040, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm7OfFin k)) =
        (scale : ℂ) * (A.permanent - d_chi_H H χ A) := by
    have h1 : (∑ k : Fin 5040, targetOrb ⟨O.orb k.1, O.orb_lt k⟩ * permProd A (perm7OfFin k)) =
        (scale : ℂ) * ∑ k : Fin 5040, ((1 : ℂ) - normChar5040 H χ k) * permProd A (perm7OfFin k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hperm_eq k, mul_assoc]
    rw [h1]
    have hdiff : (∑ k : Fin 5040, ((1 : ℂ) - normChar5040 H χ k) * permProd A (perm7OfFin k)) =
        A.permanent - d_chi_H H χ A := by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, ← d_chi_H_eq_sum_normChar5040]
      rw [permanent_eq_sum_permProd, ← Fintype.sum_equiv perm7Equiv
        (fun k => permProd A (perm7OfFin k)) (fun σ => permProd A σ) (fun _ => rfl)]
    rw [hdiff]
  rw [hsum_eq, re_natCast_mul, Complex.sub_re] at hnonneg
  have hscale_pos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  nlinarith

lemma cte_char_conj_of_closure2 {H : Subgroup (Equiv.Perm (Fin 7))} {gA gB : Fin 5040}
    (hH_gen : H = Subgroup.closure ({perm7OfFin gA, perm7OfFin gB} : Set (Equiv.Perm (Fin 7))))
    {N k : ℕ} (inH : Fin 5040 → Bool) (hmem : ∀ p : Fin 5040, perm7OfFin p ∈ H ↔ inH p = true)
    (elem : Fin N → Fin 5040) (pos : Fin 5040 → Fin N)
    (helem_in : ∀ a : Fin N, inH (elem a) = true)
    (hpos_elem : ∀ a : Fin N, pos (elem a) = a)
    (helem_pos : ∀ p : Fin 5040, inH p = true → elem (pos p) = p)
    (clN : Fin N → Fin k)
    (h_conjA : ∀ a : Fin N, clN (pos (p7ConjFin gA (elem a))) = clN a)
    (h_conjB : ∀ a : Fin N, clN (pos (p7ConjFin gB (elem a))) = clN a)
    {R : Type} (f : Fin k → R) :
    ∀ g x : H,
      f (clN (pos (finOfPerm7 (g * x * g⁻¹).1))) = f (clN (pos (finOfPerm7 x.1))) := by
  let cl : H → Fin k := fun z => clN (pos (finOfPerm7 z.1))
  let e : Fin N ≃ H :=
    { toFun := fun a => ⟨perm7OfFin (elem a), (hmem (elem a)).mpr (helem_in a)⟩
      invFun := fun z => pos (finOfPerm7 z.1)
      left_inv := fun a => by dsimp; rw [finOfPerm7_perm7OfFin, hpos_elem]
      right_inv := fun z => by
        apply Subtype.ext; dsimp
        have hin : inH (finOfPerm7 z.1) = true := (hmem _).mp (by rw [perm7OfFin_finOfPerm7]; exact z.2)
        rw [helem_pos _ hin, perm7OfFin_finOfPerm7] }
  have hcl_e : ∀ a : Fin N, cl (e a) = clN a := fun a => by
    dsimp [cl, e]; rw [finOfPerm7_perm7OfFin, hpos_elem]
  have h_cl_conj : ∀ g x : H, cl (g * x * g⁻¹) = cl x := by
    have hact : ∀ (y : Equiv.Perm (Fin 7)) (hy : y ∈ H) (z : H),
        cl ⟨y * z.1 * y⁻¹, H.mul_mem (H.mul_mem hy z.2) (H.inv_mem hy)⟩ = cl z := by
      intro y hy
      rw [hH_gen] at hy
      refine Subgroup.closure_induction
        (p := fun y hy' => ∀ z : H, cl ⟨y * z.1 * y⁻¹, H.mul_mem (H.mul_mem (hH_gen.symm ▸ hy') z.2) (H.inv_mem (hH_gen.symm ▸ hy'))⟩ = cl z)
        (mem := fun y hy' z => by
          obtain ⟨a, rfl⟩ := e.surjective z
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy'
          rcases hy' with rfl | rfl
          · change clN (pos (finOfPerm7 (perm7OfFin gA * perm7OfFin (elem a) * (perm7OfFin gA)⁻¹))) = cl (e a)
            rw [finOfPerm7_conj, h_conjA a, hcl_e a]
          · change clN (pos (finOfPerm7 (perm7OfFin gB * perm7OfFin (elem a) * (perm7OfFin gB)⁻¹))) = cl (e a)
            rw [finOfPerm7_conj, h_conjB a, hcl_e a])
        (one := fun z => congrArg cl (Subtype.ext (by simp)))
        (mul := fun u v hu hv ihu ihv z => by
          let vz : H := ⟨v * z.1 * v⁻¹, H.mul_mem (H.mul_mem (hH_gen.symm ▸ hv) z.2) (H.inv_mem (hH_gen.symm ▸ hv))⟩
          have heq : (⟨(u * v) * z.1 * (u * v)⁻¹, H.mul_mem (H.mul_mem (hH_gen.symm ▸ Subgroup.mul_mem _ hu hv) z.2)
              (H.inv_mem (hH_gen.symm ▸ Subgroup.mul_mem _ hu hv))⟩ : H) =
              ⟨u * vz.1 * u⁻¹, H.mul_mem (H.mul_mem (hH_gen.symm ▸ hu) vz.2) (H.inv_mem (hH_gen.symm ▸ hu))⟩ :=
            Subtype.ext (by dsimp [vz]; group)
          rw [heq, ihu vz, ihv z])
        (inv := fun u hu ihu z => by
          let uz : H := ⟨u⁻¹ * z.1 * u⁻¹⁻¹, H.mul_mem (H.mul_mem (hH_gen.symm ▸ Subgroup.inv_mem _ hu) z.2)
              (H.inv_mem (hH_gen.symm ▸ Subgroup.inv_mem _ hu))⟩
          have heq : (⟨u * uz.1 * u⁻¹, H.mul_mem (H.mul_mem (hH_gen.symm ▸ hu) uz.2)
              (H.inv_mem (hH_gen.symm ▸ hu))⟩ : H) = z := Subtype.ext (by dsimp [uz]; group)
          exact (ihu uz).symm.trans (by rw [heq]))
        hy
    intro g x
    exact hact g.1 g.2 x
  intro g x
  exact congrArg f (h_cl_conj g x)

/-! ## 4. Group Conjugacy & Certificate Wrappers -/

def d7IdxsList : List ℕ := [0, 719, 873, 839, 1744, 1583, 2610, 2429, 3456, 3295, 4200, 4166, 4320, 5039]

lemma d7_mem_iff_list (k : Fin 5040) : perm7OfFin k ∈ canonD7 ↔ k.1 ∈ d7IdxsList := by
  constructor
  · intro hk
    rcases mem_canonD7_cases (perm7OfFin k) hk with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hk_eq : k = finOfPerm7 (t7 ^ j.1) := by rw [← hj, finOfPerm7_perm7OfFin]
      rw [hk_eq]
      fin_cases j <;> decide
    · have hk_eq : k = finOfPerm7 (t7 ^ j.1 * m_neg7) := by rw [← hj, finOfPerm7_perm7OfFin]
      rw [hk_eq]
      fin_cases j <;> decide
  · intro hk
    have ht7 : t7 ∈ canonD7 := Subgroup.subset_closure (by simp)
    have hm : m_neg7 ∈ canonD7 := Subgroup.subset_closure (by simp)
    simp only [d7IdxsList, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    · first
      | (rw [show k = 0 from Fin.ext h, perm7OfFin_zero]; exact canonD7.one_mem)
      | (rw [show k = ⟨719, by decide⟩ from Fin.ext h, show perm7OfFin ⟨719, by decide⟩ = m_neg7 from by apply Equiv.ext; intro i; fin_cases i <;> decide]; exact hm)
      | (rw [show k = ⟨873, by decide⟩ from Fin.ext h, show perm7OfFin ⟨873, by decide⟩ = t7 from by apply Equiv.ext; intro i; fin_cases i <;> decide]; exact ht7)
      | (rw [show k = ⟨839, by decide⟩ from Fin.ext h, show perm7OfFin ⟨839, by decide⟩ = t7 * m_neg7 from by apply Equiv.ext; intro i; fin_cases i <;> decide]; exact canonD7.mul_mem ht7 hm)
      | (rw [show k = ⟨1744, by decide⟩ from Fin.ext h, show perm7OfFin ⟨1744, by decide⟩ = t7 ^ 2 from by apply Equiv.ext; intro i; fin_cases i <;> decide]; exact canonD7.pow_mem ht7 2)
      | (rw [show k = ⟨1583, by decide⟩ from Fin.ext h, show perm7OfFin ⟨1583, by decide⟩ = t7 ^ 2 * m_neg7 from by apply Equiv.ext; intro i; fin_cases i <;> decide]; exact canonD7.mul_mem (canonD7.pow_mem ht7 2) hm)
      | (rw [show k = ⟨2610, by decide⟩ from Fin.ext h, show perm7OfFin ⟨2610, by decide⟩ = t7 ^ 3 from by apply Equiv.ext; intro i; fin_cases i <;> decide]; exact canonD7.pow_mem ht7 3)
      | (rw [show k = ⟨2429, by decide⟩ from Fin.ext h, show perm7OfFin ⟨2429, by decide⟩ = t7 ^ 3 * m_neg7 from by apply Equiv.ext; intro i; fin_cases i <;> decide]; exact canonD7.mul_mem (canonD7.pow_mem ht7 3) hm)
      | (rw [show k = ⟨3456, by decide⟩ from Fin.ext h, show perm7OfFin ⟨3456, by decide⟩ = t7 ^ 4 from by apply Equiv.ext; intro i; fin_cases i <;> decide]; exact canonD7.pow_mem ht7 4)
      | (rw [show k = ⟨3295, by decide⟩ from Fin.ext h, show perm7OfFin ⟨3295, by decide⟩ = t7 ^ 4 * m_neg7 from by apply Equiv.ext; intro i; fin_cases i <;> decide]; exact canonD7.mul_mem (canonD7.pow_mem ht7 4) hm)
      | (rw [show k = ⟨4200, by decide⟩ from Fin.ext h, show perm7OfFin ⟨4200, by decide⟩ = t7 ^ 5 from by apply Equiv.ext; intro i; fin_cases i <;> decide]; exact canonD7.pow_mem ht7 5)
      | (rw [show k = ⟨4166, by decide⟩ from Fin.ext h, show perm7OfFin ⟨4166, by decide⟩ = t7 ^ 5 * m_neg7 from by apply Equiv.ext; intro i; fin_cases i <;> decide]; exact canonD7.mul_mem (canonD7.pow_mem ht7 5) hm)
      | (rw [show k = ⟨4320, by decide⟩ from Fin.ext h, show perm7OfFin ⟨4320, by decide⟩ = t7 ^ 6 from by apply Equiv.ext; intro i; fin_cases i <;> decide]; exact canonD7.pow_mem ht7 6)
      | (rw [show k = ⟨5039, by decide⟩ from Fin.ext h, show perm7OfFin ⟨5039, by decide⟩ = t7 ^ 6 * m_neg7 from by apply Equiv.ext; intro i; fin_cases i <;> decide]; exact canonD7.mul_mem (canonD7.pow_mem ht7 6) hm)

private lemma forall_fin2520_b {P : Fin 2520 → Prop}
    (h : ∀ s : Fin 7, ∀ q : Fin 15, ∀ r : Fin 24, P ⟨360 * s.1 + 24 * q.1 + r.1, by omega⟩) :
    ∀ k : Fin 2520, P k := by
  intro k
  have hk : (⟨360 * (k.1 / 360) + 24 * ((k.1 % 360) / 24) + (k.1 % 360) % 24, by omega⟩ : Fin 2520) = k := by
    apply Fin.ext; dsimp; omega
  rw [← hk]
  exact h ⟨k.1 / 360, by omega⟩ ⟨(k.1 % 360) / 24, by omega⟩ ⟨(k.1 % 360) % 24, by omega⟩

lemma cte_char_F21_conj (i : Fin 5) (g x : canonF21) :
    cte_char_F21 i (g * x * g⁻¹) = cte_char_F21 i x := by
  refine cte_char_conj_of_closure2 (gA := cte_gA_F21) (gB := cte_gB_F21)
    (by have hA : perm7OfFin cte_gA_F21 = t7 := by apply Equiv.ext; intro r; fin_cases r <;> decide
        have hB : perm7OfFin cte_gB_F21 = m_27 := by apply Equiv.ext; intro r; fin_cases r <;> decide
        rw [hA, hB]; rfl)
    cte_inH_F21 cte_mem_F21_iff cte_elem_F21 cte_pos_F21
    (by decide +kernel) (by decide +kernel) (by apply forall_fin5040; decide +kernel)
    cte_cl_F21 (by decide +kernel) (by decide +kernel)
    (fun c => ZOHeegner7.toC (cte_tbl_F21 i c)) g x

lemma cte_char_AGL17_conj (i : Fin 7) (g x : canonAGL17) :
    cte_char_AGL17 i (g * x * g⁻¹) = cte_char_AGL17 i x := by
  refine cte_char_conj_of_closure2 (gA := cte_gA_AGL17) (gB := cte_gB_AGL17)
    (by have hA : perm7OfFin cte_gA_AGL17 = t7 := by apply Equiv.ext; intro r; fin_cases r <;> decide
        have hB : perm7OfFin cte_gB_AGL17 = m_37 := by apply Equiv.ext; intro r; fin_cases r <;> decide
        rw [hA, hB]; rfl)
    cte_inH_AGL17 cte_mem_AGL17_iff cte_elem_AGL17 cte_pos_AGL17
    (by decide +kernel) (by decide +kernel) (by apply forall_fin5040; decide +kernel)
    cte_cl_AGL17 (by decide +kernel) (by decide +kernel)
    (fun c => ZOmega.toC (cte_tbl_AGL17 i c)) g x

lemma cte_char_PSL27_conj (i : Fin 6) (g x : canonPSL27) :
    cte_char_PSL27 i (g * x * g⁻¹) = cte_char_PSL27 i x := by
  refine cte_char_conj_of_closure2 (gA := cte_gA_PSL27) (gB := cte_gB_PSL27)
    (by have hA : perm7OfFin cte_gA_PSL27 = t7 := by apply Equiv.ext; intro r; fin_cases r <;> decide
        have hB : perm7OfFin cte_gB_PSL27 = psl_s7 := by apply Equiv.ext; intro r; fin_cases r <;> decide
        rw [hA, hB]; rfl)
    cte_inH_PSL27 cte_mem_PSL27_iff cte_elem_PSL27 cte_pos_PSL27
    (by decide +kernel) (by decide +kernel) (by apply forall_fin5040; decide +kernel)
    cte_cl_PSL27 (by decide +kernel) (by decide +kernel)
    (fun c => ZHeegner7.toC (cte_tbl_PSL27 i c)) g x

lemma cte_char_A7_conj (i : Fin 9) (g x : canonA7) :
    cte_char_A7 i (g * x * g⁻¹) = cte_char_A7 i x := by
  refine cte_char_conj_of_closure2 cte_canonA7_eq
    cte_inH_A7 cte_mem_A7_iff cte_elem_A7 cte_pos_A7
    (by apply forall_fin2520_b; decide +kernel)
    (by apply forall_fin2520_b; decide +kernel)
    (by apply forall_fin5040; decide +kernel)
    cte_cl_A7
    (by apply forall_fin2520_b; decide +kernel)
    (by apply forall_fin2520_b; decide +kernel)
    (fun c => ZHeegner7.toC (cte_tbl_A7 i c)) g x

lemma cte_char_S7_conj (i : Fin 15) (g x : canonS7) :
    cte_char_S7 i (g * x * g⁻¹) = cte_char_S7 i x := by
  refine cte_char_conj_of_closure2 cte_canonS7_eq
    cte_inH_S7 (fun _ => by simp [canonS7, cte_inH_S7]) cte_elem_S7 cte_pos_S7
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    cte_cl_S7
    (by apply forall_fin5040; decide +kernel)
    (by apply forall_fin5040; decide +kernel)
    (fun c => (cte_tbl_S7 i c : ℂ)) g x

theorem dominance_canonD7_triv_of_cert
    (chunks : List (BT ℤ 9)) (targetBT : BT ℤ 9) (scale : ℕ) (hscale : 0 < scale)
    (hfold : foldSumIntBT 9 chunks = targetBT)
    (hcheck : ∀ c : Fin 387, targetBT.get c.1 =
      if (orbitData_D7.rep c).1 ∈ d7IdxsList then 0
      else ((orbitData_D7.orbSize c * scale : ℕ) : ℤ))
    {A : Matrix (Fin 7) (Fin 7) ℂ}
    (hchunks : ∀ b ∈ chunks, 0 ≤ (b.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_D7 A)).re) :
    (d_chi_H canonD7 (fun _ => (1 : ℂ)) A).re ≤ A.permanent.re := by
  let targetScaled : Fin 387 → ℤ := fun c =>
    if (orbitData_D7.rep c).1 ∈ d7IdxsList then 0
    else ((orbitData_D7.orbSize c * scale : ℕ) : ℤ)
  refine dominance_of_cert_orb7 orbitData_D7 (Int.cast : ℤ → ℂ) targetBT targetScaled
    (fun _ => (1 : ℂ)) one_ne_zero (fun _ _ => rfl) scale hscale ?_ hcheck ?_
  · intro c
    dsimp [targetScaled]
    by_cases hmem : perm7OfFin (orbitData_D7.rep c) ∈ canonD7
    · rw [if_pos hmem, if_pos ((d7_mem_iff_list _).mp hmem)]
      simp
    · have hnotin : (orbitData_D7.rep c).1 ∉ d7IdxsList :=
        fun ht => hmem ((d7_mem_iff_list _).mpr ht)
      rw [if_neg hmem, if_neg hnotin]
      push_cast; ring
  · rw [← hfold]
    exact foldSumIntBT_dotC_nonneg (orbSum7 orbitData_D7 A) chunks hchunks

open scoped Classical in
theorem dominance_of_cert_int7
    {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d)
    (χ : H → ℂ) (hχ_one : χ 1 ≠ 0) (hconj : ∀ g x : H, χ (g * x * g⁻¹) = χ x)
    (deg : ℕ) (hdeg : 0 < deg)
    (scale : ℕ) (hscale : 0 < scale)
    (chunks : List (BT ℤ d)) (targetBT : BT ℤ d)
    (hfold : (foldSumIntBT d chunks).map (fun x => (deg : ℤ) * x) = targetBT)
    (targetScaled : Fin norb → ℤ)
    (hcheck : ∀ c : Fin norb, targetBT.get c.1 = targetScaled c)
    (htarg : ∀ c : Fin norb,
      ((targetScaled c : ℤ) : ℂ) =
        ((O.orbSize c : ℂ) * ((scale * deg : ℕ) : ℂ)) *
          (if h : perm7OfFin (O.rep c) ∈ H then (1 : ℂ) - (χ 1)⁻¹ * χ ⟨perm7OfFin (O.rep c), h⟩ else 1))
    {A : Matrix (Fin 7) (Fin 7) ℂ}
    (hchunks : ∀ b ∈ chunks, 0 ≤ (b.dotC (Int.cast : ℤ → ℂ) (orbSum7 O A)).re) :
    (d_chi_H H χ A).re ≤ A.permanent.re := by
  refine dominance_of_cert_orb7 O (Int.cast : ℤ → ℂ) targetBT targetScaled χ hχ_one hconj
    (scale * deg) (Nat.mul_pos hscale hdeg) htarg hcheck ?_
  rw [← hfold, bt_dotC_map_smulNat (fun w x => (w : ℤ) * x) (Int.cast : ℤ → ℂ)
    (fun w x => by push_cast; rfl)]
  rw [re_natCast_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (foldSumIntBT_dotC_nonneg _ chunks hchunks)

open scoped Classical in
theorem dominance_of_cert_omega7
    {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d)
    (χ : H → ℂ) (hχ_one : χ 1 ≠ 0) (hconj : ∀ g x : H, χ (g * x * g⁻¹) = χ x)
    (deg : ℕ) (hdeg : 0 < deg)
    (scale : ℕ) (hscale : 0 < scale)
    (chunks : List (BT ZOmega d)) (targetBT : BT ZOmega d)
    (hfold : (foldSumOmegaBT d chunks).map (fun x => ZOmega.smulInt (deg : ℤ) x) = targetBT)
    (targetScaled : Fin norb → ZOmega)
    (hcheck : ∀ c : Fin norb, targetBT.get c.1 = targetScaled c)
    (htarg : ∀ c : Fin norb,
      ZOmega.toC (targetScaled c) =
        ((O.orbSize c : ℂ) * ((scale * deg : ℕ) : ℂ)) *
          (if h : perm7OfFin (O.rep c) ∈ H then (1 : ℂ) - (χ 1)⁻¹ * χ ⟨perm7OfFin (O.rep c), h⟩ else 1))
    {A : Matrix (Fin 7) (Fin 7) ℂ}
    (hchunks : ∀ b ∈ chunks, 0 ≤ (b.dotC ZOmega.toC (orbSum7 O A)).re) :
    (d_chi_H H χ A).re ≤ A.permanent.re := by
  refine dominance_of_cert_orb7 O ZOmega.toC targetBT targetScaled χ hχ_one hconj
    (scale * deg) (Nat.mul_pos hscale hdeg) htarg hcheck ?_
  have hsmul : ∀ (w : ℕ) (x : ZOmega), ZOmega.toC (ZOmega.smulInt (w : ℤ) x) = (w : ℂ) * ZOmega.toC x := by
    intro w x; simp [ZOmega.toC, ZOmega.smulInt]; ring
  rw [← hfold, bt_dotC_map_smulNat (fun w x => ZOmega.smulInt (w : ℤ) x) ZOmega.toC hsmul]
  rw [re_natCast_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (foldSumOmegaBT_dotC_nonneg _ chunks hchunks)

open scoped Classical in
theorem dominance_of_cert_heegner7
    {H : Subgroup (Equiv.Perm (Fin 7))} {norb d : ℕ}
    (O : OrbitData7 H norb d)
    (χ : H → ℂ) (hχ_one : χ 1 ≠ 0) (hconj : ∀ g x : H, χ (g * x * g⁻¹) = χ x)
    (deg : ℕ) (hdeg : 0 < deg)
    (scale : ℕ) (hscale : 0 < scale)
    (chunks : List (BT ZHeegner7 d)) (targetBT : BT ZHeegner7 d)
    (hfold : (foldSumHeegner7BT d chunks).map (fun x => ZHeegner7.smulInt (deg : ℤ) x) = targetBT)
    (targetScaled : Fin norb → ZHeegner7)
    (hcheck : ∀ c : Fin norb, targetBT.get c.1 = targetScaled c)
    (htarg : ∀ c : Fin norb,
      ZHeegner7.toC (targetScaled c) =
        ((O.orbSize c : ℂ) * ((scale * deg : ℕ) : ℂ)) *
          (if h : perm7OfFin (O.rep c) ∈ H then (1 : ℂ) - (χ 1)⁻¹ * χ ⟨perm7OfFin (O.rep c), h⟩ else 1))
    {A : Matrix (Fin 7) (Fin 7) ℂ}
    (hchunks : ∀ b ∈ chunks, 0 ≤ (b.dotC ZHeegner7.toC (orbSum7 O A)).re) :
    (d_chi_H H χ A).re ≤ A.permanent.re := by
  refine dominance_of_cert_orb7 O ZHeegner7.toC targetBT targetScaled χ hχ_one hconj
    (scale * deg) (Nat.mul_pos hscale hdeg) htarg hcheck ?_
  rw [← hfold, bt_dotC_map_smulNat (fun w x => ZHeegner7.smulInt (w : ℤ) x) ZHeegner7.toC zheegner7_toC_smulNat]
  rw [re_natCast_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (foldSumHeegner7BT_dotC_nonneg _ chunks hchunks)

private lemma star_cte_char_conj {H : Subgroup (Equiv.Perm (Fin 7))} (χ : H → ℂ)
    (hc : ∀ g x : H, χ (g * x * g⁻¹) = χ x) (g x : H) :
    star (χ (g * x * g⁻¹)) = star (χ x) :=
  congrArg star (hc g x)

theorem cert_F21_ind1_dominance
    (scale : ℕ) (hscale : 0 < scale)
    (chunks : List (BT ZHeegner7 8)) (targetBT : BT ZHeegner7 8)
    (hfold : (foldSumHeegner7BT 8 chunks).map (fun x => ZHeegner7.smulInt 3 x) = targetBT)
    (hcheck : ∀ c : Fin 254, targetBT.get c.1 =
      ZHeegner7.smulInt ((orbitData_F21.orbSize c * scale : ℕ) : ℤ)
        (if cte_inH_F21 (orbitData_F21.rep c) then
          ZHeegner7.add ⟨3, 0⟩ (ZHeegner7.smulInt (-1) (ZHeegner7.conj
            ⟨(cte_tbl_F21 ⟨3, by decide⟩ (cte_cl_F21 (cte_pos_F21 (orbitData_F21.rep c)))).a,
             (cte_tbl_F21 ⟨3, by decide⟩ (cte_cl_F21 (cte_pos_F21 (orbitData_F21.rep c)))).c⟩))
        else ⟨3, 0⟩))
    (hchunks : ∀ {B : Matrix (Fin 7) (Fin 7) ℂ}, B.PosSemidef →
      ∀ b ∈ chunks, 0 ≤ (b.dotC ZHeegner7.toC (orbSum7 orbitData_F21 B)).re)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonF21 (cte_char_F21 ⟨3, by decide⟩) A).re ≤ A.permanent.re := by
  have hstar_dom : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef →
      (d_chi_H canonF21 (fun g => star (cte_char_F21 ⟨3, by decide⟩ g)) B).re ≤ B.permanent.re := by
    intro B hB
    let targetScaled : Fin 254 → ZHeegner7 := fun c =>
      ZHeegner7.smulInt ((orbitData_F21.orbSize c * scale : ℕ) : ℤ)
        (if cte_inH_F21 (orbitData_F21.rep c) then
          ZHeegner7.add ⟨3, 0⟩ (ZHeegner7.smulInt (-1) (ZHeegner7.conj
            ⟨(cte_tbl_F21 ⟨3, by decide⟩ (cte_cl_F21 (cte_pos_F21 (orbitData_F21.rep c)))).a,
             (cte_tbl_F21 ⟨3, by decide⟩ (cte_cl_F21 (cte_pos_F21 (orbitData_F21.rep c)))).c⟩))
        else ⟨3, 0⟩)
    have hbd : ∀ cl : Fin 5,
        (cte_tbl_F21 3 cl).b = 0 ∧ (cte_tbl_F21 3 cl).d = 0 := by
      decide
    have h1_base : cte_char_F21 3 1 = (3 : ℂ) := by
      dsimp [cte_char_F21]; rw [finOfPerm7_one]
      rw [show cte_tbl_F21 3 (cte_cl_F21 (cte_pos_F21 0)) = ⟨3, 0, 0, 0⟩ from by decide]
      simp [ZOHeegner7.toC]
    have h1 : star (cte_char_F21 3 1) = (3 : ℂ) := by
      rw [h1_base]; simp
    refine dominance_of_cert_heegner7 orbitData_F21 (fun g => star (cte_char_F21 ⟨3, by decide⟩ g))
      (by simpa using (by rw [h1]; norm_num : star (cte_char_F21 3 1) ≠ 0))
      (star_cte_char_conj _ (cte_char_F21_conj ⟨3, by decide⟩))
      3 (by decide) scale hscale chunks targetBT hfold targetScaled hcheck ?_ (hchunks hB)
    intro c
    dsimp [targetScaled]
    simp only [ZBeta7.toC_smulInt]
    by_cases hm : perm7OfFin (orbitData_F21.rep c) ∈ canonF21
    · rw [dif_pos hm, if_pos ((cte_mem_F21_iff _).mp hm)]
      simp only [ZBeta7.toC_add, ZBeta7.toC_smulInt, ZBeta7.toC_conj]
      have hbd_c := hbd (cte_cl_F21 (cte_pos_F21 (orbitData_F21.rep c)))
      have hchar_eq : cte_char_F21 3 ⟨perm7OfFin (orbitData_F21.rep c), hm⟩ =
          ZBeta7.toC ⟨(cte_tbl_F21 3 (cte_cl_F21 (cte_pos_F21 (orbitData_F21.rep c)))).a,
            (cte_tbl_F21 3 (cte_cl_F21 (cte_pos_F21 (orbitData_F21.rep c)))).c⟩ := by
        dsimp [cte_char_F21]; rw [finOfPerm7_perm7OfFin]
        simp [ZOHeegner7.toC, ZBeta7.toC, hbd_c.1, hbd_c.2]
      change _ = ↑(orbitData_F21.orbSize c) * ↑(scale * 3) *
        (1 - (star (cte_char_F21 3 1))⁻¹ * star (cte_char_F21 3 ⟨perm7OfFin (orbitData_F21.rep c), hm⟩))
      rw [hchar_eq, h1_base]
      simp only [ZBeta7.toC, Complex.star_def, map_ofNat]; push_cast; field_simp; ring
    · rw [dif_neg hm, if_neg (fun ht => hm ((cte_mem_F21_iff _).mpr ht))]
      simp only [ZBeta7.toC]
      push_cast; ring
  have hst := dominance_of_star_char7 (fun g => star (cte_char_F21 ⟨3, by decide⟩ g)) hstar_dom hA
  simpa [star_star] using hst

theorem cert_AGL17_int_dominance (i₀ : Fin 7) (deg : ℕ) (hdeg : 0 < deg)
    (h1_eq : cte_tbl_AGL17 i₀ (cte_cl_AGL17 (cte_pos_AGL17 0)) = ⟨(deg : ℤ), 0⟩)
    (hb0 : ∀ cl : Fin 7, (cte_tbl_AGL17 i₀ cl).b = 0)
    (scale : ℕ) (hscale : 0 < scale)
    (chunks : List (BT ℤ 8)) (targetBT : BT ℤ 8)
    (hfold : (foldSumIntBT 8 chunks).map (fun x => (deg : ℤ) * x) = targetBT)
    (hcheck : ∀ c : Fin 137, targetBT.get c.1 =
      ((orbitData_AGL17.orbSize c * scale : ℕ) : ℤ) *
        (if cte_inH_AGL17 (orbitData_AGL17.rep c) then
          (deg : ℤ) - (cte_tbl_AGL17 i₀ (cte_cl_AGL17 (cte_pos_AGL17 (orbitData_AGL17.rep c)))).a
        else (deg : ℤ)))
    {A : Matrix (Fin 7) (Fin 7) ℂ}
    (hchunks : ∀ b ∈ chunks, 0 ≤ (b.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_AGL17 A)).re) :
    (d_chi_H canonAGL17 (cte_char_AGL17 i₀) A).re ≤ A.permanent.re := by
  let targetScaled : Fin 137 → ℤ := fun c =>
    ((orbitData_AGL17.orbSize c * scale : ℕ) : ℤ) *
      (if cte_inH_AGL17 (orbitData_AGL17.rep c) then
        (deg : ℤ) - (cte_tbl_AGL17 i₀ (cte_cl_AGL17 (cte_pos_AGL17 (orbitData_AGL17.rep c)))).a
      else (deg : ℤ))
  have h1 : cte_char_AGL17 i₀ 1 = (deg : ℂ) := by
    dsimp [cte_char_AGL17]; rw [finOfPerm7_one, h1_eq]; simp [ZOmega.toC]
  refine dominance_of_cert_int7 orbitData_AGL17 (cte_char_AGL17 i₀)
    (by rw [h1]; exact Nat.cast_ne_zero.mpr hdeg.ne') (cte_char_AGL17_conj i₀)
    deg hdeg scale hscale chunks targetBT hfold targetScaled hcheck ?_ hchunks
  intro c; dsimp [targetScaled]
  by_cases hm : perm7OfFin (orbitData_AGL17.rep c) ∈ canonAGL17
  · rw [dif_pos hm, if_pos ((cte_mem_AGL17_iff _).mp hm)]
    have hch : cte_char_AGL17 i₀ ⟨perm7OfFin (orbitData_AGL17.rep c), hm⟩ =
        ((cte_tbl_AGL17 i₀ (cte_cl_AGL17 (cte_pos_AGL17 (orbitData_AGL17.rep c)))).a : ℂ) := by
      dsimp [cte_char_AGL17]; rw [finOfPerm7_perm7OfFin]
      simp [ZOmega.toC, hb0]
    rw [hch, h1]; push_cast; field_simp; try ring
  · rw [dif_neg hm, if_neg (fun ht => hm ((cte_mem_AGL17_iff _).mpr ht))]
    push_cast; try ring

theorem cert_AGL17_omega_star_dominance (i₀ : Fin 7) (deg : ℕ) (hdeg : 0 < deg)
    (h1_eq : cte_tbl_AGL17 i₀ (cte_cl_AGL17 (cte_pos_AGL17 0)) = ⟨(deg : ℤ), 0⟩)
    (scale : ℕ) (hscale : 0 < scale)
    (chunks : List (BT ZOmega 8)) (targetBT : BT ZOmega 8)
    (hfold : (foldSumOmegaBT 8 chunks).map (fun x => ZOmega.smulInt (deg : ℤ) x) = targetBT)
    (hcheck : ∀ c : Fin 137, targetBT.get c.1 =
      ZOmega.smulInt ((orbitData_AGL17.orbSize c * scale : ℕ) : ℤ)
        (if cte_inH_AGL17 (orbitData_AGL17.rep c) then
          ZOmega.add ⟨(deg : ℤ), 0⟩ (ZOmega.smulInt (-1)
            (ZOmega.conj (cte_tbl_AGL17 i₀ (cte_cl_AGL17 (cte_pos_AGL17 (orbitData_AGL17.rep c))))))
        else ⟨(deg : ℤ), 0⟩))
    (hchunks : ∀ {B : Matrix (Fin 7) (Fin 7) ℂ}, B.PosSemidef →
      ∀ b ∈ chunks, 0 ≤ (b.dotC ZOmega.toC (orbSum7 orbitData_AGL17 B)).re)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonAGL17 (cte_char_AGL17 i₀) A).re ≤ A.permanent.re := by
  have hstar_dom : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef →
      (d_chi_H canonAGL17 (fun g => star (cte_char_AGL17 i₀ g)) B).re ≤ B.permanent.re := by
    intro B hB
    let targetScaled : Fin 137 → ZOmega := fun c =>
      ZOmega.smulInt ((orbitData_AGL17.orbSize c * scale : ℕ) : ℤ)
        (if cte_inH_AGL17 (orbitData_AGL17.rep c) then
          ZOmega.add ⟨(deg : ℤ), 0⟩ (ZOmega.smulInt (-1)
            (ZOmega.conj (cte_tbl_AGL17 i₀ (cte_cl_AGL17 (cte_pos_AGL17 (orbitData_AGL17.rep c))))))
        else ⟨(deg : ℤ), 0⟩)
    have h1_base : cte_char_AGL17 i₀ 1 = (deg : ℂ) := by
      dsimp [cte_char_AGL17]; rw [finOfPerm7_one, h1_eq]; simp [ZOmega.toC]
    have h1 : star (cte_char_AGL17 i₀ 1) = (deg : ℂ) := by
      rw [h1_base]; simp
    refine dominance_of_cert_omega7 orbitData_AGL17 (fun g => star (cte_char_AGL17 i₀ g))
      (by rw [h1]; exact Nat.cast_ne_zero.mpr hdeg.ne') (star_cte_char_conj _ (cte_char_AGL17_conj i₀))
      deg hdeg scale hscale chunks targetBT hfold targetScaled hcheck ?_ (hchunks hB)
    intro c; dsimp [targetScaled]
    have hsmul : ∀ (w : ℤ) (x : ZOmega), ZOmega.toC (ZOmega.smulInt w x) = (w : ℂ) * ZOmega.toC x := by
      intro w x; simp [ZOmega.toC, ZOmega.smulInt]; ring
    rw [hsmul]
    by_cases hm : perm7OfFin (orbitData_AGL17.rep c) ∈ canonAGL17
    · rw [dif_pos hm, if_pos ((cte_mem_AGL17_iff _).mp hm)]
      rw [ZOmega.toC_add, hsmul, ZOmega.toC_conj]
      have hch : cte_char_AGL17 i₀ ⟨perm7OfFin (orbitData_AGL17.rep c), hm⟩ =
          ZOmega.toC (cte_tbl_AGL17 i₀ (cte_cl_AGL17 (cte_pos_AGL17 (orbitData_AGL17.rep c)))) := by
        dsimp [cte_char_AGL17]; rw [finOfPerm7_perm7OfFin]
      rw [hch, h1_base, show ZOmega.toC ⟨(deg : ℤ), 0⟩ = (deg : ℂ) from by simp [ZOmega.toC]]
      simp only [Complex.star_def, map_natCast]; push_cast; field_simp; ring
    · rw [dif_neg hm, if_neg (fun ht => hm ((cte_mem_AGL17_iff _).mpr ht))]
      rw [show ZOmega.toC ⟨(deg : ℤ), 0⟩ = (deg : ℂ) from by simp [ZOmega.toC]]
      push_cast; ring
  have hst := dominance_of_star_char7 (fun g => star (cte_char_AGL17 i₀ g)) hstar_dom hA
  simpa [star_star] using hst

theorem cert_PSL27_int_dominance (i₀ : Fin 6) (deg : ℕ) (hdeg : 0 < deg)
    (h1_eq : cte_tbl_PSL27 i₀ (cte_cl_PSL27 (cte_pos_PSL27 0)) = ⟨(deg : ℤ), 0⟩)
    (hb0 : ∀ cl : Fin 6, (cte_tbl_PSL27 i₀ cl).b = 0)
    (scale : ℕ) (hscale : 0 < scale)
    (chunks : List (BT ℤ 6)) (targetBT : BT ℤ 6)
    (hfold : (foldSumIntBT 6 chunks).map (fun x => (deg : ℤ) * x) = targetBT)
    (hcheck : ∀ c : Fin 46, targetBT.get c.1 =
      ((orbitData_PSL27.orbSize c * scale : ℕ) : ℤ) *
        (if cte_inH_PSL27 (orbitData_PSL27.rep c) then
          (deg : ℤ) - (cte_tbl_PSL27 i₀ (cte_cl_PSL27 (cte_pos_PSL27 (orbitData_PSL27.rep c)))).a
        else (deg : ℤ)))
    {A : Matrix (Fin 7) (Fin 7) ℂ}
    (hchunks : ∀ b ∈ chunks, 0 ≤ (b.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_PSL27 A)).re) :
    (d_chi_H canonPSL27 (cte_char_PSL27 i₀) A).re ≤ A.permanent.re := by
  let targetScaled : Fin 46 → ℤ := fun c =>
    ((orbitData_PSL27.orbSize c * scale : ℕ) : ℤ) *
      (if cte_inH_PSL27 (orbitData_PSL27.rep c) then
        (deg : ℤ) - (cte_tbl_PSL27 i₀ (cte_cl_PSL27 (cte_pos_PSL27 (orbitData_PSL27.rep c)))).a
      else (deg : ℤ))
  have h1 : cte_char_PSL27 i₀ 1 = (deg : ℂ) := by
    dsimp [cte_char_PSL27]; rw [finOfPerm7_one, h1_eq]; simp [ZBeta7.toC]
  refine dominance_of_cert_int7 orbitData_PSL27 (cte_char_PSL27 i₀)
    (by rw [h1]; exact Nat.cast_ne_zero.mpr hdeg.ne') (cte_char_PSL27_conj i₀)
    deg hdeg scale hscale chunks targetBT hfold targetScaled hcheck ?_ hchunks
  intro c; dsimp [targetScaled]
  by_cases hm : perm7OfFin (orbitData_PSL27.rep c) ∈ canonPSL27
  · rw [dif_pos hm, if_pos ((cte_mem_PSL27_iff _).mp hm)]
    have hch : cte_char_PSL27 i₀ ⟨perm7OfFin (orbitData_PSL27.rep c), hm⟩ =
        ((cte_tbl_PSL27 i₀ (cte_cl_PSL27 (cte_pos_PSL27 (orbitData_PSL27.rep c)))).a : ℂ) := by
      dsimp [cte_char_PSL27]; rw [finOfPerm7_perm7OfFin]; simp [ZBeta7.toC, hb0]
    rw [hch, h1]; push_cast; field_simp; try ring
  · rw [dif_neg hm, if_neg (fun ht => hm ((cte_mem_PSL27_iff _).mpr ht))]
    push_cast; try ring

theorem cert_PSL27_heegner7_star_dominance (i₀ : Fin 6) (deg : ℕ) (hdeg : 0 < deg)
    (h1_eq : cte_tbl_PSL27 i₀ (cte_cl_PSL27 (cte_pos_PSL27 0)) = ⟨(deg : ℤ), 0⟩)
    (scale : ℕ) (hscale : 0 < scale)
    (chunks : List (BT ZHeegner7 6)) (targetBT : BT ZHeegner7 6)
    (hfold : (foldSumHeegner7BT 6 chunks).map (fun x => ZHeegner7.smulInt (deg : ℤ) x) = targetBT)
    (hcheck : ∀ c : Fin 46, targetBT.get c.1 =
      ZHeegner7.smulInt ((orbitData_PSL27.orbSize c * scale : ℕ) : ℤ)
        (if cte_inH_PSL27 (orbitData_PSL27.rep c) then
          ZHeegner7.add ⟨(deg : ℤ), 0⟩ (ZHeegner7.smulInt (-1)
            (ZHeegner7.conj (cte_tbl_PSL27 i₀ (cte_cl_PSL27 (cte_pos_PSL27 (orbitData_PSL27.rep c))))))
        else ⟨(deg : ℤ), 0⟩))
    (hchunks : ∀ {B : Matrix (Fin 7) (Fin 7) ℂ}, B.PosSemidef →
      ∀ b ∈ chunks, 0 ≤ (b.dotC ZHeegner7.toC (orbSum7 orbitData_PSL27 B)).re)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonPSL27 (cte_char_PSL27 i₀) A).re ≤ A.permanent.re := by
  have hstar_dom : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef →
      (d_chi_H canonPSL27 (fun g => star (cte_char_PSL27 i₀ g)) B).re ≤ B.permanent.re := by
    intro B hB
    let targetScaled : Fin 46 → ZHeegner7 := fun c =>
      ZHeegner7.smulInt ((orbitData_PSL27.orbSize c * scale : ℕ) : ℤ)
        (if cte_inH_PSL27 (orbitData_PSL27.rep c) then
          ZHeegner7.add ⟨(deg : ℤ), 0⟩ (ZHeegner7.smulInt (-1)
            (ZHeegner7.conj (cte_tbl_PSL27 i₀ (cte_cl_PSL27 (cte_pos_PSL27 (orbitData_PSL27.rep c))))))
        else ⟨(deg : ℤ), 0⟩)
    have h1_base : cte_char_PSL27 i₀ 1 = (deg : ℂ) := by
      dsimp [cte_char_PSL27]; rw [finOfPerm7_one, h1_eq]; simp [ZBeta7.toC]
    have h1 : star (cte_char_PSL27 i₀ 1) = (deg : ℂ) := by
      rw [h1_base]; simp
    refine dominance_of_cert_heegner7 orbitData_PSL27 (fun g => star (cte_char_PSL27 i₀ g))
      (by rw [h1]; exact Nat.cast_ne_zero.mpr hdeg.ne') (star_cte_char_conj _ (cte_char_PSL27_conj i₀))
      deg hdeg scale hscale chunks targetBT hfold targetScaled hcheck ?_ (hchunks hB)
    intro c; dsimp [targetScaled]
    simp only [ZBeta7.toC_smulInt]
    by_cases hm : perm7OfFin (orbitData_PSL27.rep c) ∈ canonPSL27
    · rw [dif_pos hm, if_pos ((cte_mem_PSL27_iff _).mp hm)]
      simp only [ZBeta7.toC_add, ZBeta7.toC_smulInt, ZBeta7.toC_conj]
      have hch : cte_char_PSL27 i₀ ⟨perm7OfFin (orbitData_PSL27.rep c), hm⟩ =
          ZBeta7.toC (cte_tbl_PSL27 i₀ (cte_cl_PSL27 (cte_pos_PSL27 (orbitData_PSL27.rep c)))) := by
        dsimp [cte_char_PSL27]; rw [finOfPerm7_perm7OfFin]
      rw [hch, h1_base]
      simp only [ZBeta7.toC, Complex.star_def, map_natCast]; push_cast; field_simp; ring
    · rw [dif_neg hm, if_neg (fun ht => hm ((cte_mem_PSL27_iff _).mpr ht))]
      simp only [ZBeta7.toC]; push_cast; ring
  have hst := dominance_of_star_char7 (fun g => star (cte_char_PSL27 i₀ g)) hstar_dom hA
  simpa [star_star] using hst

theorem cert_A7_split_dominance
    (scale : ℕ) (hscale : 0 < scale)
    (chunks : List (BT ZHeegner7 4)) (targetBT : BT ZHeegner7 4)
    (hfold : (foldSumHeegner7BT 4 chunks).map (fun x => ZHeegner7.smulInt 10 x) = targetBT)
    (hcheck : ∀ c : Fin 16, targetBT.get c.1 =
      ZHeegner7.smulInt ((orbitData_A7.orbSize c * scale : ℕ) : ℤ)
        (if cte_inH_A7 (orbitData_A7.rep c) then
          ZHeegner7.add ⟨10, 0⟩ (ZHeegner7.smulInt (-1)
            (ZHeegner7.conj (cte_tbl_A7 ⟨6, by decide⟩ (cte_cl_A7 (cte_pos_A7 (orbitData_A7.rep c))))))
        else ⟨10, 0⟩))
    (hchunks : ∀ {B : Matrix (Fin 7) (Fin 7) ℂ}, B.PosSemidef →
      ∀ b ∈ chunks, 0 ≤ (b.dotC ZHeegner7.toC (orbSum7 orbitData_A7 B)).re)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonA7 (cte_char_A7 ⟨6, by decide⟩) A).re ≤ A.permanent.re := by
  have hstar_dom : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef →
      (d_chi_H canonA7 (fun g => star (cte_char_A7 ⟨6, by decide⟩ g)) B).re ≤ B.permanent.re := by
    intro B hB
    let targetScaled : Fin 16 → ZHeegner7 := fun c =>
      ZHeegner7.smulInt ((orbitData_A7.orbSize c * scale : ℕ) : ℤ)
        (if cte_inH_A7 (orbitData_A7.rep c) then
          ZHeegner7.add ⟨10, 0⟩ (ZHeegner7.smulInt (-1)
            (ZHeegner7.conj (cte_tbl_A7 ⟨6, by decide⟩ (cte_cl_A7 (cte_pos_A7 (orbitData_A7.rep c))))))
        else ⟨10, 0⟩)
    have h1_base : cte_char_A7 6 1 = (10 : ℂ) := by
      dsimp [cte_char_A7]; rw [finOfPerm7_one]
      rw [show cte_tbl_A7 6 (cte_cl_A7 (cte_pos_A7 0)) = ⟨10, 0⟩ from by decide]
      simp [ZBeta7.toC]
    have h1 : star (cte_char_A7 6 1) = (10 : ℂ) := by
      rw [h1_base]; simp
    refine dominance_of_cert_heegner7 orbitData_A7 (fun g => star (cte_char_A7 ⟨6, by decide⟩ g))
      (by simpa using (by rw [h1]; norm_num : star (cte_char_A7 6 1) ≠ 0))
      (star_cte_char_conj _ (cte_char_A7_conj ⟨6, by decide⟩))
      10 (by decide) scale hscale chunks targetBT hfold targetScaled hcheck ?_ (hchunks hB)
    intro c; dsimp [targetScaled]
    simp only [ZBeta7.toC_smulInt]
    by_cases hm : perm7OfFin (orbitData_A7.rep c) ∈ canonA7
    · rw [dif_pos hm, if_pos ((cte_mem_A7_iff _).mp hm)]
      simp only [ZBeta7.toC_add, ZBeta7.toC_smulInt, ZBeta7.toC_conj]
      have hch : cte_char_A7 6 ⟨perm7OfFin (orbitData_A7.rep c), hm⟩ =
          ZBeta7.toC (cte_tbl_A7 6 (cte_cl_A7 (cte_pos_A7 (orbitData_A7.rep c)))) := by
        dsimp [cte_char_A7]; rw [finOfPerm7_perm7OfFin]
      change _ = ↑(orbitData_A7.orbSize c) * ↑(scale * 10) *
        (1 - (star (cte_char_A7 6 1))⁻¹ * star (cte_char_A7 6 ⟨perm7OfFin (orbitData_A7.rep c), hm⟩))
      rw [hch, h1_base]
      simp only [ZBeta7.toC, Complex.star_def, map_ofNat]; push_cast; field_simp; ring
    · rw [dif_neg hm, if_neg (fun ht => hm ((cte_mem_A7_iff _).mpr ht))]
      simp only [ZBeta7.toC]; push_cast; ring
  have hst := dominance_of_star_char7 (fun g => star (cte_char_A7 ⟨6, by decide⟩ g)) hstar_dom hA
  simpa [star_star] using hst

theorem cert_S7_int_dominance (i₀ : Fin 15) (deg : ℕ) (hdeg : 0 < deg)
    (h1_eq : cte_tbl_S7 i₀ (cte_cl_S7 (cte_pos_S7 0)) = (deg : ℤ))
    (scale : ℕ) (hscale : 0 < scale)
    (chunks : List (BT ℤ 4)) (targetBT : BT ℤ 4)
    (hfold : (foldSumIntBT 4 chunks).map (fun x => (deg : ℤ) * x) = targetBT)
    (hcheck : ∀ c : Fin 15, targetBT.get c.1 =
      ((orbitData_S7.orbSize c * scale : ℕ) : ℤ) *
        ((deg : ℤ) - cte_tbl_S7 i₀ (cte_cl_S7 (cte_pos_S7 (orbitData_S7.rep c)))))
    {A : Matrix (Fin 7) (Fin 7) ℂ}
    (hchunks : ∀ b ∈ chunks, 0 ≤ (b.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re) :
    (d_chi_H canonS7 (cte_char_S7 i₀) A).re ≤ A.permanent.re := by
  let targetScaled : Fin 15 → ℤ := fun c =>
    ((orbitData_S7.orbSize c * scale : ℕ) : ℤ) *
      ((deg : ℤ) - cte_tbl_S7 i₀ (cte_cl_S7 (cte_pos_S7 (orbitData_S7.rep c))))
  have h1 : cte_char_S7 i₀ 1 = (deg : ℂ) := by
    dsimp [cte_char_S7]; rw [finOfPerm7_one, h1_eq]; rfl
  refine dominance_of_cert_int7 orbitData_S7 (cte_char_S7 i₀)
    (by rw [h1]; exact Nat.cast_ne_zero.mpr hdeg.ne') (cte_char_S7_conj i₀)
    deg hdeg scale hscale chunks targetBT hfold targetScaled hcheck ?_ hchunks
  intro c; dsimp [targetScaled]
  have hm : perm7OfFin (orbitData_S7.rep c) ∈ canonS7 := Subgroup.mem_top _
  rw [dif_pos hm]
  have hch : cte_char_S7 i₀ ⟨perm7OfFin (orbitData_S7.rep c), hm⟩ =
      ((cte_tbl_S7 i₀ (cte_cl_S7 (cte_pos_S7 (orbitData_S7.rep c))) : ℤ) : ℂ) := by
    dsimp [cte_char_S7]; rw [finOfPerm7_perm7OfFin]
  rw [hch, h1]; push_cast; field_simp; try ring

end LiebOrder7
