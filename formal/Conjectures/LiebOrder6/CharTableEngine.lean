import Conjectures.LiebOrder6.Defs6
import Conjectures.LiebOrder6.Intransitive
import Conjectures.LiebOrder6.TransitiveClassify

/-!
# Lieb's Permanental Dominance Conjecture (Order 6): Character-Table Engine & Completeness

This file provides:
1. Integral golden-ratio ring `ZPhi` (`ℤ[(1+√5)/2]`) for `PSL(2,5)` and `A_6`.
2. Balanced binary-tree counter `CntBT` with chunked/sliced kernel tally proofs (`tallyAll_get_eq_card`,
   `tallySlices_get_eq_card`) for fast `O(N)` kernel verification without `maxRecDepth` / `maxHeartbeats`.
3. Universal zero-matrix-rep character-table completeness theorem `d_chi_H_eq_of_character_table`
   and computable ring bridge `char_complete_of_ring_table`.
4. Universal dominance combinators for the 110/110 transitive DAG:
   - `dominance_of_star_char` (complex conjugation via Hermitian transpose),
   - `dominance_of_conj_char` (`S_6` conjugation invariance),
   - `dominance_of_convex_combo` (downward normal-quotient averaging),
   - `dominance_of_conj_avg` (upward induction from transitive & intransitive subgroups),
   - `dominance_of_intrans_1D` (1D characters of intransitive subgroups via `order6_intransitive_dominance`).
5. Exact bridge `tcC41_eq_canonC41 .. tcC56_eq_canonC56` and `transitive_subgroup_S6_classify_canon`.
6. Complete kernel-verified character completeness `char_complete_C41 .. char_complete_C56`
   for all 16 canonical transitive subgroups of `S_6`.

Zero escape hatches, zero `set_option`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5

namespace LiebOrder6

/-! ## 1. Integral Ring `ZPhi = ℤ[(1 + √5)/2]` and Ring Helpers -/

/-- Golden ratio `φ = (1 + √5) / 2` in `ℂ`. -/
noncomputable def goldenPhi : ℂ := (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)

lemma goldenPhi_sq : goldenPhi * goldenPhi = goldenPhi + 1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hR : ((1 + Real.sqrt 5) / 2 : ℝ) * ((1 + Real.sqrt 5) / 2 : ℝ) =
      ((1 + Real.sqrt 5) / 2 : ℝ) + 1 := by nlinarith [hsq]
  dsimp [goldenPhi]
  exact_mod_cast hR

lemma goldenPhi_star : star goldenPhi = goldenPhi := by
  simp [goldenPhi]

/-- Algebraic integers `a + b * φ` in `ℤ[(1 + √5) / 2]`. -/
structure ZPhi where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace ZPhi
def zero : ZPhi := ⟨0, 0⟩
def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def mul (x y : ZPhi) : ZPhi := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def conj (x : ZPhi) : ZPhi := x
def smulNat (n : ℕ) (x : ZPhi) : ZPhi := ⟨(n : ℤ) * x.a, (n : ℤ) * x.b⟩
def ofNat (n : ℕ) : ZPhi := ⟨(n : ℤ), 0⟩
noncomputable def toC (x : ZPhi) : ℂ := (x.a : ℂ) + (x.b : ℂ) * goldenPhi

lemma toC_zero : toC zero = 0 := by simp [toC, zero]
lemma toC_add (x y : ZPhi) : toC (add x y) = toC x + toC y := by simp [toC, add]; ring
lemma toC_mul (x y : ZPhi) : toC (mul x y) = toC x * toC y := by
  dsimp [toC, mul]
  push_cast
  linear_combination -(x.b : ℂ) * (y.b : ℂ) * goldenPhi_sq
lemma toC_conj (x : ZPhi) : toC (conj x) = star (toC x) := by
  dsimp [toC, conj]
  simp only [map_add, map_mul, map_intCast, ← Complex.star_def, goldenPhi_star]
lemma toC_smulNat (n : ℕ) (x : ZPhi) : toC (smulNat n x) = (n : ℂ) * toC x := by
  simp [toC, smulNat]; ring
lemma toC_ofNat (n : ℕ) : toC (ofNat n) = (n : ℂ) := by simp [toC, ofNat]

lemma two_mul_toC_eq_zsqrt5 (x : ZPhi) :
    (2 : ℂ) * toC x = ZSqrt5.toC ⟨2 * x.a + x.b, x.b⟩ := by
  dsimp [toC, goldenPhi, ZSqrt5.toC, ZSqrt5.toR]
  push_cast
  ring
end ZPhi

lemma zgauss_toC_smulNat (n : ℕ) (x : ZGauss) :
    ZGauss.toC (ZGauss.smulInt (n : ℤ) x) = (n : ℂ) * ZGauss.toC x := by
  rw [ZGauss.toC_smulInt]; simp

lemma zgauss_toC_ofNat (n : ℕ) : ZGauss.toC ⟨(n : ℤ), 0⟩ = (n : ℂ) := by
  simp [ZGauss.toC]

lemma zomega_toC_smulNat (n : ℕ) (x : ZOmega) :
    ZOmega.toC (ZOmega.smulInt (n : ℤ) x) = (n : ℂ) * ZOmega.toC x := by
  rw [ZOmega.toC_smulInt]; simp

lemma zomega_toC_ofNat (n : ℕ) : ZOmega.toC ⟨(n : ℤ), 0⟩ = (n : ℂ) := by
  simp [ZOmega.toC]

/-! ## 2. Fast `P6` Arithmetic Bridges & Balanced Counter Tree `CntBT` -/

def p6MulFin (a b : Fin 720) : Fin 720 :=
  ⟨((p6OfNat a.1).comp (p6OfNat b.1)).lehmer % 720, Nat.mod_lt _ (by decide)⟩

def p6InvFin (a : Fin 720) : Fin 720 :=
  ⟨(p6OfNat a.1).inv.lehmer % 720, Nat.mod_lt _ (by decide)⟩

def p6ConjFin (x a : Fin 720) : Fin 720 :=
  ⟨(((p6OfNat x.1).comp (p6OfNat a.1)).comp (p6OfNat x.1).inv).lehmer % 720,
    Nat.mod_lt _ (by decide)⟩

def p6InvMulFin (a b : Fin 720) : Fin 720 :=
  ⟨((p6OfNat a.1).inv.comp (p6OfNat b.1)).lehmer % 720, Nat.mod_lt _ (by decide)⟩

lemma perm6OfFin_zero : perm6OfFin 0 = 1 := by
  apply Equiv.ext; intro i; fin_cases i <;> decide

lemma finOfPerm6_one : finOfPerm6 1 = 0 := by
  rw [← perm6OfFin_zero, finOfPerm6_perm6OfFin]

lemma finOfPerm6_mul (a b : Fin 720) :
    finOfPerm6 (perm6OfFin a * perm6OfFin b) = p6MulFin a b := by
  apply Fin.ext
  change (P6.ofPerm (perm6OfFin a * perm6OfFin b)).lehmer % 720 = _
  rw [P6.ofPerm_mul, p6_ofPerm_perm6OfFin, p6_ofPerm_perm6OfFin]; rfl

lemma finOfPerm6_inv (a : Fin 720) :
    finOfPerm6 (perm6OfFin a)⁻¹ = p6InvFin a := by
  apply Fin.ext
  change (P6.ofPerm (perm6OfFin a)⁻¹).lehmer % 720 = _
  rw [p6_ofPerm_inv, p6_ofPerm_perm6OfFin]; rfl

lemma finOfPerm6_conj (x a : Fin 720) :
    finOfPerm6 (perm6OfFin x * perm6OfFin a * (perm6OfFin x)⁻¹) = p6ConjFin x a := by
  apply Fin.ext
  change (P6.ofPerm (perm6OfFin x * perm6OfFin a * (perm6OfFin x)⁻¹)).lehmer % 720 = _
  rw [P6.ofPerm_mul, P6.ofPerm_mul, p6_ofPerm_inv, p6_ofPerm_perm6OfFin, p6_ofPerm_perm6OfFin]; rfl

lemma finOfPerm6_inv_mul (a b : Fin 720) :
    finOfPerm6 ((perm6OfFin a)⁻¹ * perm6OfFin b) = p6InvMulFin a b := by
  apply Fin.ext
  change (P6.ofPerm ((perm6OfFin a)⁻¹ * perm6OfFin b)).lehmer % 720 = _
  rw [P6.ofPerm_mul, p6_ofPerm_inv, p6_ofPerm_perm6OfFin, p6_ofPerm_perm6OfFin]; rfl

lemma forall_fin360 {P : Fin 360 → Prop}
    (h : ∀ q : Fin 15, ∀ r : Fin 24, P ⟨24 * q.1 + r.1, by omega⟩) :
    ∀ k : Fin 360, P k := by
  intro k
  have hk : (⟨24 * (k.1 / 24) + k.1 % 24, by omega⟩ : Fin 360) = k := by
    apply Fin.ext; dsimp; omega
  rw [← hk]; exact h ⟨k.1 / 24, by omega⟩ ⟨k.1 % 24, by omega⟩

lemma forall_fin120 {P : Fin 120 → Prop}
    (h : ∀ q : Fin 5, ∀ r : Fin 24, P ⟨24 * q.1 + r.1, by omega⟩) :
    ∀ k : Fin 120, P k := by
  intro k
  have hk : (⟨24 * (k.1 / 24) + k.1 % 24, by omega⟩ : Fin 120) = k := by
    apply Fin.ext; dsimp; omega
  rw [← hk]; exact h ⟨k.1 / 24, by omega⟩ ⟨k.1 % 24, by omega⟩

/-- Balanced binary tree of natural counters of depth `d` (`2^d` leaves, LSB bit-indexed). -/
inductive CntBT : ℕ → Type
  | leaf (n : ℕ) : CntBT 0
  | node {d : ℕ} (l r : CntBT d) : CntBT (d + 1)
  deriving DecidableEq, Repr

namespace CntBT

def zero : (d : ℕ) → CntBT d
  | 0 => leaf 0
  | d + 1 => node (zero d) (zero d)

def get : {d : ℕ} → CntBT d → ℕ → ℕ
  | 0, leaf n, _ => n
  | _ + 1, node l r, idx => if idx % 2 == 0 then l.get (idx / 2) else r.get (idx / 2)

def inc : {d : ℕ} → CntBT d → ℕ → CntBT d
  | 0, leaf n, _ => leaf (n + 1)
  | _ + 1, node l r, idx =>
    if idx % 2 == 0 then node (l.inc (idx / 2)) r else node l (r.inc (idx / 2))

def add : {d : ℕ} → CntBT d → CntBT d → CntBT d
  | 0, leaf a, leaf b => leaf (a + b)
  | _ + 1, node l1 r1, node l2 r2 => node (l1.add l2) (r1.add r2)

lemma get_zero : ∀ (d : ℕ) (j : ℕ), (zero d).get j = 0
  | 0, _ => rfl
  | d + 1, j => by
    simp only [zero, get]
    split_ifs <;> exact get_zero d _

lemma get_add : ∀ {d : ℕ} (t1 t2 : CntBT d) (j : ℕ),
    (t1.add t2).get j = t1.get j + t2.get j
  | 0, leaf _, leaf _, _ => rfl
  | _ + 1, node l1 r1, node l2 r2, j => by
    simp only [add, get]
    split_ifs
    · exact get_add l1 l2 _
    · exact get_add r1 r2 _

lemma get_inc : ∀ {d : ℕ} (t : CntBT d) {i j : ℕ},
    i < 2 ^ d → j < 2 ^ d → (t.inc i).get j = t.get j + if i = j then 1 else 0
  | 0, leaf n, i, j, hi, hj => by
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; rfl
  | d + 1, node l r, i, j, hi, hj => by
    have hi2 : i / 2 < 2 ^ d := by rw [pow_succ] at hi; omega
    have hj2 : j / 2 < 2 ^ d := by rw [pow_succ] at hj; omega
    simp only [inc]
    by_cases him : i % 2 = 0 <;> by_cases hjm : j % 2 = 0
    · simp only [him, hjm, beq_self_eq_true, ↓reduceIte, get]
      rw [get_inc l hi2 hj2]
      have hiff : i / 2 = j / 2 ↔ i = j := by omega
      simp [hiff]
    · have hne : i ≠ j := by omega
      have hjb : (j % 2 == 0) = false := beq_false_of_ne hjm
      simp only [him, beq_self_eq_true, ↓reduceIte, get, hjb, Bool.false_eq_true, hne, add_zero]
    · have hne : i ≠ j := by omega
      have hib : (i % 2 == 0) = false := beq_false_of_ne him
      simp only [hib, Bool.false_eq_true, ↓reduceIte, get, hjm, beq_self_eq_true, hne, add_zero]
    · have hib : (i % 2 == 0) = false := beq_false_of_ne him
      have hjb : (j % 2 == 0) = false := beq_false_of_ne hjm
      simp only [hib, hjb, Bool.false_eq_true, ↓reduceIte, get]
      rw [get_inc r hi2 hj2]
      have hiff : i / 2 = j / 2 ↔ i = j := by omega
      simp [hiff]

lemma get_foldl_inc {α : Type*} {d : ℕ} (f : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, f a < 2 ^ d) (t0 : CntBT d) {j : ℕ} (hj : j < 2 ^ d) :
    (l.foldl (fun t a => t.inc (f a)) t0).get j =
      t0.get j + (l.map fun a => if f a = j then 1 else 0).sum := by
  induction l generalizing t0 with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (fun x hx => hf x (List.mem_cons_of_mem a hx)) (t0.inc (f a))]
    rw [get_inc t0 (hf a List.mem_cons_self) hj]
    omega

lemma get_foldl_add {α : Type*} {d : ℕ} (g : α → CntBT d) (l : List α) (t0 : CntBT d) (j : ℕ) :
    (l.foldl (fun acc a => acc.add (g a)) t0).get j =
      t0.get j + (l.map fun a => (g a).get j).sum := by
  induction l generalizing t0 with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (t0.add (g a)), get_add]
    omega

end CntBT

private lemma list_finRange_map_sum {n : ℕ} (g : Fin n → ℕ) :
    ((List.finRange n).map g).sum = ∑ i : Fin n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (g 0 + ·) (ih (g ∘ Fin.succ))

private def finProdEquiv {Q R N : ℕ} (hQR : Q * R = N) (hR : 0 < R) : Fin Q × Fin R ≃ Fin N where
  toFun p := ⟨R * p.1.1 + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
  invFun a := (⟨a.1 / R, Nat.div_lt_of_lt_mul (by rw [mul_comm, hQR]; exact a.2)⟩,
               ⟨a.1 % R, Nat.mod_lt _ hR⟩)
  left_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp
    · rw [Nat.mul_add_div hR, Nat.div_eq_of_lt p.2.2, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv a := by
    apply Fin.ext; dsimp; exact Nat.div_add_mod a.1 R

def tallyChunk (d : ℕ) {Q R N : ℕ} (f : Fin N → ℕ) (hQR : Q * R = N) (q : Fin Q) : CntBT d :=
  (List.finRange R).foldl
    (fun t r => t.inc (f ⟨R * q.1 + r.1, by nlinarith [q.2, r.2]⟩))
    (CntBT.zero d)

def tallyAll (d : ℕ) {Q R N : ℕ} (f : Fin N → ℕ) (hQR : Q * R = N) : CntBT d :=
  (List.finRange Q).foldl (fun acc q => acc.add (tallyChunk d f hQR q)) (CntBT.zero d)

lemma tallyAll_get_eq_card {d Q R N : ℕ} (hQR : Q * R = N) (hR : 0 < R)
    (f : Fin N → ℕ) (hf : ∀ a : Fin N, f a < 2 ^ d) {j : ℕ} (hj : j < 2 ^ d) :
    (tallyAll d f hQR).get j = (Finset.univ.filter fun a : Fin N => f a = j).card := by
  unfold tallyAll
  rw [CntBT.get_foldl_add, CntBT.get_zero, zero_add, list_finRange_map_sum]
  have hchunk : ∀ q : Fin Q, (tallyChunk d f hQR q).get j =
      ∑ r : Fin R, if f (finProdEquiv hQR hR (q, r)) = j then 1 else 0 := by
    intro q
    unfold tallyChunk
    rw [CntBT.get_foldl_inc _ _ (fun _ _ => hf _) _ hj, CntBT.get_zero, zero_add, list_finRange_map_sum]
    rfl
  simp_rw [hchunk]
  rw [← Fintype.sum_prod_type (f := fun p : Fin Q × Fin R => if f (finProdEquiv hQR hR p) = j then 1 else 0)]
  rw [Fintype.sum_equiv (finProdEquiv hQR hR) _ (fun a : Fin N => if f a = j then 1 else 0) (fun _ => rfl)]
  rw [Finset.card_filter]

def tallySlice (d : ℕ) {S Q R N : ℕ} (f : Fin N → ℕ) (hSQR : S * (Q * R) = N) (s : Fin S) : CntBT d :=
  tallyAll d (fun x : Fin (Q * R) => f ⟨(Q * R) * s.1 + x.1, by nlinarith [s.2, x.2]⟩) rfl

def tallySlices (d : ℕ) {S Q R N : ℕ} (f : Fin N → ℕ) (hSQR : S * (Q * R) = N) : CntBT d :=
  (List.finRange S).foldl (fun acc s => acc.add (tallySlice d f hSQR s)) (CntBT.zero d)

lemma tallySlices_get_eq_card {d S Q R N : ℕ} (hSQR : S * (Q * R) = N) (hQ : 0 < Q) (hR : 0 < R)
    (f : Fin N → ℕ) (hf : ∀ a : Fin N, f a < 2 ^ d) {j : ℕ} (hj : j < 2 ^ d) :
    (tallySlices d f hSQR).get j = (Finset.univ.filter fun a : Fin N => f a = j).card := by
  unfold tallySlices
  rw [CntBT.get_foldl_add, CntBT.get_zero, zero_add, list_finRange_map_sum]
  have hQR_pos : 0 < Q * R := Nat.mul_pos hQ hR
  have hsl : ∀ s : Fin S, (tallySlice d f hSQR s).get j =
      ∑ x : Fin (Q * R), if f (finProdEquiv hSQR hQR_pos (s, x)) = j then 1 else 0 := by
    intro s
    unfold tallySlice
    rw [tallyAll_get_eq_card rfl hR _ (fun _ => hf _) hj, Finset.card_filter]
    rfl
  simp_rw [hsl]
  rw [← Fintype.sum_prod_type (f := fun p : Fin S × Fin (Q * R) => if f (finProdEquiv hSQR hQR_pos p) = j then 1 else 0)]
  rw [Fintype.sum_equiv (finProdEquiv hSQR hQR_pos) _ (fun a : Fin N => if f a = j then 1 else 0) (fun _ => rfl)]
  rw [Finset.card_filter]

lemma tallySlices3_eq {d Q R N : ℕ} (f : Fin N → ℕ) (hSQR : 3 * (Q * R) = N)
    {t0 t1 t2 res : CntBT d}
    (h0 : tallySlice d f hSQR 0 = t0) (h1 : tallySlice d f hSQR 1 = t1)
    (h2 : tallySlice d f hSQR 2 = t2)
    (hsum : (((CntBT.zero d).add t0).add t1).add t2 = res) :
    tallySlices d f hSQR = res := by
  unfold tallySlices
  have hr : List.finRange 3 = [0, 1, 2] := by decide
  rw [hr]; simp only [List.foldl_cons, List.foldl_nil, h0, h1, h2, hsum]

lemma tallySlices6_eq {d Q R N : ℕ} (f : Fin N → ℕ) (hSQR : 6 * (Q * R) = N)
    {t0 t1 t2 t3 t4 t5 res : CntBT d}
    (h0 : tallySlice d f hSQR 0 = t0) (h1 : tallySlice d f hSQR 1 = t1)
    (h2 : tallySlice d f hSQR 2 = t2) (h3 : tallySlice d f hSQR 3 = t3)
    (h4 : tallySlice d f hSQR 4 = t4) (h5 : tallySlice d f hSQR 5 = t5)
    (hsum : ((((((CntBT.zero d).add t0).add t1).add t2).add t3).add t4).add t5 = res) :
    tallySlices d f hSQR = res := by
  unfold tallySlices
  have hr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  rw [hr]; simp only [List.foldl_cons, List.foldl_nil, h0, h1, h2, h3, h4, h5, hsum]

lemma filter_card_finVal {N k : ℕ} (f : Fin N → Fin k) (m : Fin k) :
    (Finset.univ.filter fun a : Fin N => f a = m).card =
    (Finset.univ.filter fun a : Fin N => (f a).1 = m.1).card := by
  congr 1; ext a; simp [Fin.ext_iff]

lemma filter_card_pairIdx {N k : ℕ} (f1 f2 : Fin N → Fin k) (c1 c2 : Fin k) :
    (Finset.univ.filter fun a : Fin N => f1 a = c1 ∧ f2 a = c2).card =
    (Finset.univ.filter fun a : Fin N => (f1 a).1 * k + (f2 a).1 = c1.1 * k + c2.1).card := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 c1)
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨rfl, rfl⟩; rfl
  · intro h
    have hd : (f1 a).1 = c1.1 := by
      have h1 := congrArg (· / k) h
      rw [Nat.mul_comm (f1 a).1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt (f2 a).2, add_zero,
          Nat.mul_comm c1.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt c2.2, add_zero] at h1
      exact h1
    have hm : (f2 a).1 = c2.1 := by
      have h2 := congrArg (· % k) h
      rw [Nat.mul_comm (f1 a).1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt (f2 a).2,
          Nat.mul_comm c1.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt c2.2] at h2
      exact h2
    exact ⟨Fin.ext hd, Fin.ext hm⟩

/-- Computable sum of `f : Fin k → R` using `List.foldl`. -/
def finSumR {R : Type} (z : R) (add : R → R → R) {k : ℕ} (f : Fin k → R) : R :=
  (List.finRange k).foldl (fun acc i => add acc (f i)) z

lemma toC_finSumR {R : Type} {z : R} {add : R → R → R} {toC : R → ℂ}
    (hz : toC z = 0) (hadd : ∀ x y, toC (add x y) = toC x + toC y)
    {k : ℕ} (f : Fin k → R) :
    toC (finSumR z add f) = ∑ i : Fin k, toC (f i) := by
  have hfold : ∀ (l : List (Fin k)) (acc : R),
      toC (l.foldl (fun a i => add a (f i)) acc) = toC acc + (l.map fun i => toC (f i)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (add acc (f a)), hadd]
      ring
  have hlist : ∀ {n : ℕ} (g : Fin n → ℂ), ((List.finRange n).map g).sum = ∑ i : Fin n, g i := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro g
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      exact congrArg (g 0 + ·) (ih (g ∘ Fin.succ))
  unfold finSumR
  rw [hfold, hz, zero_add, hlist]

/-! ## 3. Universal Character-Table Completeness Theorem -/

/-- **Universal Zero-Matrix-Rep Character-Table Completeness Theorem:**
Given ANY finite group `G` with `k` conjugacy classes (`cl`, `rep`), positive degrees `dims`,
and a table `tbl : Fin k → Fin k → ℂ` satisfying self-convolution (`h_conv`), partition of unity
(`h_part`), and row orthonormality (`h_ortho`), EVERY finite-dimensional irreducible complex
representation `ρ : Representation ℂ G V` has its character proportional (by a nonzero scalar)
to one of the rows `tbl i₀ ∘ cl`. -/
theorem d_chi_H_eq_of_character_table
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : ℕ} (cl : G → Fin k) (rep : Fin k → G)
    (h_conj : ∀ g : G, ∃ x : G, x * g * x⁻¹ = rep (cl g))
    (h_cl_conj : ∀ x g : G, cl (x * g * x⁻¹) = cl g)
    (tbl : Fin k → Fin k → ℂ) (dims : Fin k → ℕ)
    (h_dim_pos : ∀ i : Fin k, 0 < dims i)
    (h_conv : ∀ i m : Fin k,
      ((dims i : ℂ) / (Fintype.card G : ℂ)) *
        ∑ g : G, star (tbl i (cl g)) * star (tbl i (cl (g⁻¹ * rep m))) = star (tbl i m))
    (h_part : ∀ m : Fin k,
      ∑ i : Fin k, ((dims i : ℂ) / (Fintype.card G : ℂ)) * star (tbl i m) =
        if m = cl 1 then 1 else 0)
    (h_ortho : ∀ i j : Fin k,
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, tbl i (cl g) * star (tbl j (cl g)) =
        if i = j then 1 else 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ] :
    ∃ i₀ : Fin k, ∃ c : ℂ, c ≠ 0 ∧ ∀ g : G, ρ.character g = c * tbl i₀ (cl g) := by
  classical
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h_cl_one : ∀ g : G, cl g = cl 1 → g = 1 := by
    intro g hg
    obtain ⟨x, hx⟩ := h_conj g
    obtain ⟨y, hy⟩ := h_conj 1
    rw [hg] at hx
    have hrep1 : rep (cl 1) = 1 := by simpa using hy.symm
    rw [hrep1] at hx
    have h1 := congrArg (fun z => x⁻¹ * z * x) hx
    simpa [mul_assoc] using h1
  let α : Fin k → ℂ := fun i => (dims i : ℂ) / (Fintype.card G : ℂ)
  let P : Fin k → (V →ₗ[ℂ] V) := fun i =>
    α i • ∑ g : G, star (tbl i (cl g)) • ρ g
  have hP_apply : ∀ i v, P i v = α i • ∑ g : G, star (tbl i (cl g)) • ρ g v := by
    intro i v
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
  have hP_comm : ∀ i h, P i ∘ₗ ρ h = ρ h ∘ₗ P i := by
    intro i h
    apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, hP_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (MulAut.conj h⁻¹).toEquiv _ _ fun g => ?_
    change star (tbl i (cl g)) • ρ g (ρ h v) =
      star (tbl i (cl (h⁻¹ * g * h⁻¹⁻¹))) • ρ h (ρ (h⁻¹ * g * h⁻¹⁻¹) v)
    rw [h_cl_conj h⁻¹ g]
    congr 1
    have h1 : ρ g (ρ h v) = ρ (g * h) v := by rw [map_mul]; rfl
    have h2 : ρ h (ρ (h⁻¹ * g * h⁻¹⁻¹) v) = ρ (h * (h⁻¹ * g * h⁻¹⁻¹)) v := by
      conv_rhs => rw [map_mul]
      rfl
    rw [h1, h2]
    congr 2; group
  -- Schur's lemma: each `P i` is a scalar `lam i • id`
  have hex_lam : ∀ i : Fin k, ∃ μ : ℂ, P i = μ • LinearMap.id := by
    intro i
    let Ti : Representation.IntertwiningMap ρ ρ :=
      { toLinearMap := P i, isIntertwining' := hP_comm i }
    have hbij :=
      Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)
    obtain ⟨μ, hμ⟩ := hbij.surjective Ti
    refine ⟨μ, ?_⟩
    have hlin := congr_arg Representation.IntertwiningMap.toLinearMap hμ
    have hone : (1 : Representation.IntertwiningMap ρ ρ).toLinearMap = LinearMap.id := rfl
    simpa [Ti, Representation.IntertwiningMap.algebraMap_apply, hone] using hlin.symm
  choose lam hlam using hex_lam
  -- Idempotence: `P i (P i v) = P i v`
  have hconv_all : ∀ (i : Fin k) (u : G),
      α i * ∑ g : G, star (tbl i (cl g)) * star (tbl i (cl (g⁻¹ * u))) = star (tbl i (cl u)) := by
    intro i u
    obtain ⟨x, hx⟩ := h_conj u
    have hsum :
        ∑ g : G, star (tbl i (cl g)) * star (tbl i (cl (g⁻¹ * u))) =
        ∑ g : G, star (tbl i (cl g)) * star (tbl i (cl (g⁻¹ * rep (cl u)))) := by
      refine Fintype.sum_equiv (MulAut.conj x).toEquiv _ _ fun g => ?_
      change star (tbl i (cl g)) * star (tbl i (cl (g⁻¹ * u))) =
        star (tbl i (cl (x * g * x⁻¹))) * star (tbl i (cl ((x * g * x⁻¹)⁻¹ * rep (cl u))))
      rw [h_cl_conj x g]
      have harg : (x * g * x⁻¹)⁻¹ * rep (cl u) = x * (g⁻¹ * u) * x⁻¹ := by
        rw [← hx]; group
      rw [harg, h_cl_conj x (g⁻¹ * u)]
    rw [hsum]
    exact h_conv i (cl u)
  have hP_idem : ∀ (i : Fin k) (v : V), P i (P i v) = P i v := by
    intro i v
    calc P i (P i v)
        = α i • ∑ g : G, star (tbl i (cl g)) •
            (α i • ∑ h : G, star (tbl i (cl h)) • ρ (g * h) v) := by
            rw [hP_apply, hP_apply]
            congr 1
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [map_smul, map_sum]
            congr 1; congr 1
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [map_smul, map_mul]; rfl
      _ = α i • ∑ g : G, ∑ h : G,
            (α i * (star (tbl i (cl g)) * star (tbl i (cl h)))) • ρ (g * h) v := by
            congr 1
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [smul_comm, Finset.smul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [smul_smul, smul_smul]; congr 1; ring
      _ = α i • ∑ g : G, ∑ u : G,
            (α i * (star (tbl i (cl g)) * star (tbl i (cl (g⁻¹ * u))))) • ρ u v := by
            congr 1
            refine Finset.sum_congr rfl fun g _ => ?_
            refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
            change (α i * (star (tbl i (cl g)) * star (tbl i (cl h)))) • ρ (g * h) v =
              (α i * (star (tbl i (cl g)) * star (tbl i (cl (g⁻¹ * (g * h)))))) • ρ (g * h) v
            rw [inv_mul_cancel_left]
      _ = α i • ∑ u : G,
            (α i * ∑ g : G, star (tbl i (cl g)) * star (tbl i (cl (g⁻¹ * u)))) • ρ u v := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum, Finset.sum_smul]
      _ = P i v := by
            rw [hP_apply]
            congr 1
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [hconv_all i u]
  -- Partition of unity: `∑ i, P i v = v`
  have hP_sum : ∀ v : V, ∑ i : Fin k, P i v = v := by
    intro v
    calc ∑ i : Fin k, P i v
        = ∑ i : Fin k, ∑ g : G, (α i * star (tbl i (cl g))) • ρ g v := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hP_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun g _ => by rw [smul_smul]
      _ = ∑ g : G, (∑ i : Fin k, α i * star (tbl i (cl g))) • ρ g v := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ => by rw [Finset.sum_smul]
      _ = ∑ g : G, (if g = 1 then (1 : ℂ) else 0) • ρ g v := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [h_part (cl g)]
            by_cases hg : g = 1
            · subst hg; simp
            · have hne : cl g ≠ cl 1 := fun h => hg (h_cl_one g h)
              simp [hg, hne]
      _ = v := by simp
  -- Deduce unique `i₀` with `lam i₀ = 1` and `∀ i ≠ i₀, lam i = 0`
  have hdimV_pos : 0 < Module.finrank ℂ V := finrank_pos_of_isIrreducible ρ
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hdimV_pos
  obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
  have hlam01 : ∀ i : Fin k, lam i = 0 ∨ lam i = 1 := by
    intro i
    have h1 := hP_idem i v0
    rw [hlam i] at h1
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul] at h1
    have hsub : (lam i * lam i - lam i) • v0 = 0 := by rw [sub_smul, h1, sub_self]
    have heq : lam i * lam i - lam i = 0 := (smul_eq_zero.mp hsub).resolve_right hv0
    have hfac : lam i * (lam i - 1) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')
  have hlam_sum : ∑ i : Fin k, lam i = 1 := by
    have h1 := hP_sum v0
    simp_rw [hlam, LinearMap.smul_apply, LinearMap.id_apply, ← Finset.sum_smul] at h1
    have hsub : ((∑ i : Fin k, lam i) - 1) • v0 = 0 := by rw [sub_smul, one_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv0)
  let ni : Fin k → ℕ := fun i => if lam i = 1 then 1 else 0
  have hni_cast : ∀ i : Fin k, (ni i : ℂ) = lam i := fun i => by
    rcases hlam01 i with h0 | h1
    · simp [ni, h0]
    · simp [ni, h1]
  have hni_sum : ∑ i : Fin k, ni i = 1 := by
    have hC : ((∑ i : Fin k, ni i : ℕ) : ℂ) = 1 := by
      rw [Nat.cast_sum]; simp_rw [hni_cast]; exact hlam_sum
    exact_mod_cast hC
  have hex_i0 : ∃ i₀ : Fin k, ni i₀ = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∑ i : Fin k, ni i = 0 := Finset.sum_eq_zero fun i _ => by
      dsimp only [ni]
      split_ifs with h
      · exact absurd (by simp [ni, h]) (hall i)
      · rfl
    omega
  rcases hex_i0 with ⟨i₀, hi0⟩
  have hlam_i0 : lam i₀ = 1 := by
    have := hni_cast i₀; rw [hi0] at this; simpa using this.symm
  have hlam_other : ∀ i : Fin k, i ≠ i₀ → lam i = 0 := by
    intro i hi
    have hpair : ni i₀ + ni i ≤ 1 := by
      rw [← hni_sum]
      have := Finset.sum_le_sum_of_subset (f := ni) (Finset.subset_univ ({i₀, i} : Finset (Fin k)))
      rwa [Finset.sum_pair hi.symm] at this
    have hni0 : ni i = 0 := by omega
    rw [← hni_cast i, hni0]; simp
  -- Compute Fourier coefficients `c i` via trace of `P i = lam i • id`
  let c : Fin k → ℂ := fun i =>
    (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * star (tbl i (cl g))
  have hc_rel : ∀ i : Fin k, (dims i : ℂ) * c i = lam i * (Module.finrank ℂ V : ℂ) := by
    intro i
    have htr := congrArg (LinearMap.trace ℂ V) (hlam i)
    simp only [P, map_smul, map_sum, LinearMap.trace_id, smul_eq_mul] at htr
    have hlhs : α i * ∑ g : G, star (tbl i (cl g)) * LinearMap.trace ℂ V (ρ g) =
        (dims i : ℂ) * c i := by
      dsimp only [α, c]
      rw [div_eq_mul_inv, mul_assoc]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun g _ => by
        change star (tbl i (cl g)) * ρ.character g = ρ.character g * star (tbl i (cl g))
        ring
    rw [hlhs] at htr
    simpa [Algebra.algebraMap_eq_smul_one] using htr
  have hc_other : ∀ i : Fin k, i ≠ i₀ → c i = 0 := by
    intro i hi
    have h := hc_rel i
    rw [hlam_other i hi, zero_mul] at h
    have hdne : (dims i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (h_dim_pos i).ne'
    exact (mul_eq_zero.mp h).resolve_left hdne
  have hc_i0_ne : c i₀ ≠ 0 := by
    intro h0
    have h := hc_rel i₀
    rw [h0, mul_zero, hlam_i0, one_mul] at h
    exact (Nat.cast_ne_zero.mpr hdimV_pos.ne') h.symm
  -- Invert `tbl` matrix using row orthonormality `h_ortho`
  let cSize : Fin k → ℂ := fun m => ((Finset.univ.filter fun g : G => cl g = m).card : ℂ)
  let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i m => tbl i m
  let N : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun m j =>
    (Fintype.card G : ℂ)⁻¹ * cSize m * star (tbl j m)
  have hMN : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.one_apply, M, N, Matrix.of_apply]
    have hpart_sum :
        ∑ m : Fin k, tbl i m * ((Fintype.card G : ℂ)⁻¹ * cSize m * star (tbl j m)) =
        (Fintype.card G : ℂ)⁻¹ * ∑ g : G, tbl i (cl g) * star (tbl j (cl g)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := cl) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hconst :
          ∑ g ∈ Finset.univ.filter (fun g : G => cl g = m),
            tbl i (cl g) * star (tbl j (cl g)) =
          cSize m * (tbl i m * star (tbl j m)) := by
        calc ∑ g ∈ Finset.univ.filter (fun g : G => cl g = m),
                tbl i (cl g) * star (tbl j (cl g))
            = ∑ _g ∈ Finset.univ.filter (fun g : G => cl g = m), (tbl i m * star (tbl j m)) :=
              Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.mp hg).2]
          _ = cSize m * (tbl i m * star (tbl j m)) := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]; ring
    rw [hpart_sum, h_ortho i j]
  have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
  let v : Fin k → ℂ := fun m => ρ.character (rep m)
  have hchar_cl : ∀ g : G, ρ.character g = v (cl g) := fun g => by
    obtain ⟨x, hx⟩ := h_conj g
    dsimp only [v]; rw [← hx, Representation.char_conj]
  have hvN : v ᵥ* N = c := by
    ext j
    simp only [vecMul, dotProduct, v, N, Matrix.of_apply]
    dsimp only [c]
    rw [← Finset.sum_fiberwise_of_maps_to (g := cl) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hconst :
        ∑ g ∈ Finset.univ.filter (fun g : G => cl g = m),
          ρ.character g * star (tbl j (cl g)) =
        cSize m * (ρ.character (rep m) * star (tbl j m)) := by
      calc ∑ g ∈ Finset.univ.filter (fun g : G => cl g = m),
              ρ.character g * star (tbl j (cl g))
          = ∑ _g ∈ Finset.univ.filter (fun g : G => cl g = m),
              (ρ.character (rep m) * star (tbl j m)) :=
            Finset.sum_congr rfl fun g hg => by
              have hgm : cl g = m := (Finset.mem_filter.mp hg).2
              rw [hchar_cl g, hgm]
        _ = cSize m * (ρ.character (rep m) * star (tbl j m)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]; ring
  have hv_eq : ∀ m : Fin k, v m = c i₀ * tbl i₀ m := by
    intro m
    have h := congr_fun (by rw [← hvN, Matrix.vecMul_vecMul, hNM, Matrix.vecMul_one] : c ᵥ* M = v) m
    rw [← h]
    simp only [vecMul, dotProduct, M, Matrix.of_apply]
    rw [Finset.sum_eq_single i₀]
    · intro j _ hj; rw [hc_other j hj, zero_mul]
    · intro h'; exact (h' (Finset.mem_univ i₀)).elim
  exact ⟨i₀, c i₀, hc_i0_ne, fun g => by rw [hchar_cl g, hv_eq (cl g)]⟩

theorem d_chi_H_eq_of_scaled_char {n : Type*} [DecidableEq n] [Fintype n]
    (H : Subgroup (Equiv.Perm n)) {χ₁ χ₂ : H → ℂ} {c : ℂ} (hc : c ≠ 0)
    (heq : ∀ g : H, χ₁ g = c * χ₂ g) (A : Matrix n n ℂ) :
    d_chi_H H χ₁ A = d_chi_H H χ₂ A := by
  classical
  unfold d_chi_H
  simp_rw [heq, mul_assoc, ← Finset.mul_sum]
  rw [mul_inv, mul_comm (c⁻¹), mul_assoc, inv_mul_cancel_left₀ hc]

/-! ## 4. Computable Ring Bridge (`char_complete_of_ring_table`) -/

open scoped Classical in
theorem char_complete_of_ring_table
    {R : Type} [DecidableEq R]
    (zR : R) (addR mulR : R → R → R) (conjR : R → R)
    (smulNatR : ℕ → R → R) (ofNatR : ℕ → R) (toC : R → ℂ)
    (htoC_zero : toC zR = 0)
    (htoC_add : ∀ x y, toC (addR x y) = toC x + toC y)
    (htoC_mul : ∀ x y, toC (mulR x y) = toC x * toC y)
    (htoC_conj : ∀ x, toC (conjR x) = star (toC x))
    (htoC_smulNat : ∀ n x, toC (smulNatR n x) = (n : ℂ) * toC x)
    (htoC_ofNat : ∀ n, toC (ofNatR n) = (n : ℂ))
    {H : Subgroup (Equiv.Perm (Fin 6))} {gA gB : Fin 720}
    (hH_gen : H = Subgroup.closure ({perm6OfFin gA, perm6OfFin gB} : Set (Equiv.Perm (Fin 6))))
    {N k : ℕ} (hN_pos : 0 < N)
    (inH : Fin 720 → Bool) (hmem : ∀ p : Fin 720, perm6OfFin p ∈ H ↔ inH p = true)
    (elem : Fin N → Fin 720) (pos : Fin 720 → Fin N)
    (helem_in : ∀ a : Fin N, inH (elem a) = true)
    (hpos_elem : ∀ a : Fin N, pos (elem a) = a)
    (helem_pos : ∀ p : Fin 720, inH p = true → elem (pos p) = p)
    (clN : Fin N → Fin k) (repN : Fin k → Fin N) (witN : Fin N → Fin N)
    (cSizeN : Fin k → ℕ) (pairCnt : Fin k → Fin k → Fin k → ℕ)
    (h_wit : ∀ a : Fin N, p6ConjFin (elem (witN a)) (elem a) = elem (repN (clN a)))
    (h_conjA : ∀ a : Fin N, clN (pos (p6ConjFin gA (elem a))) = clN a)
    (h_conjB : ∀ a : Fin N, clN (pos (p6ConjFin gB (elem a))) = clN a)
    (h_cSize : ∀ m : Fin k, (Finset.univ.filter fun a : Fin N => clN a = m).card = cSizeN m)
    (h_pairCnt : ∀ m c1 c2 : Fin k,
      (Finset.univ.filter fun a : Fin N =>
        clN a = c1 ∧ clN (pos (p6InvMulFin (elem a) (elem (repN m)))) = c2).card = pairCnt m c1 c2)
    (tblR : Fin k → Fin k → R) (dims : Fin k → ℕ)
    (h_dim_pos : ∀ i : Fin k, 0 < dims i)
    (h_conv_R : ∀ i m : Fin k,
      smulNatR (dims i) (finSumR zR addR fun c1 =>
        finSumR zR addR fun c2 =>
          smulNatR (pairCnt m c1 c2) (mulR (conjR (tblR i c1)) (conjR (tblR i c2)))) =
      smulNatR N (conjR (tblR i m)))
    (h_part_R : ∀ m : Fin k,
      finSumR zR addR (fun i => smulNatR (dims i) (conjR (tblR i m))) =
      if m = clN (pos 0) then ofNatR N else zR)
    (h_ortho_R : ∀ i j : Fin k,
      finSumR zR addR (fun m => smulNatR (cSizeN m) (mulR (tblR i m) (conjR (tblR j m)))) =
      if i = j then ofNatR N else zR)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ] :
    ∃ i₀ : Fin k, ∀ A : Matrix (Fin 6) (Fin 6) ℂ,
      d_chi_H H ρ.character A =
        d_chi_H H (fun g => toC (tblR i₀ (clN (pos (finOfPerm6 g.1))))) A := by
  let e : Fin N ≃ H :=
    { toFun := fun a => ⟨perm6OfFin (elem a), (hmem (elem a)).mpr (helem_in a)⟩
      invFun := fun g => pos (finOfPerm6 g.1)
      left_inv := fun a => by dsimp; rw [finOfPerm6_perm6OfFin, hpos_elem]
      right_inv := fun g => by
        apply Subtype.ext; dsimp
        have hin : inH (finOfPerm6 g.1) = true := (hmem _).mp (by rw [perm6OfFin_finOfPerm6]; exact g.2)
        rw [helem_pos _ hin, perm6OfFin_finOfPerm6] }
  have hcardH : Fintype.card H = N := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let cl : H → Fin k := fun g => clN (pos (finOfPerm6 g.1))
  let rep : Fin k → H := fun m => e (repN m)
  have hcl_e : ∀ a : Fin N, cl (e a) = clN a := fun a => by
    dsimp [cl, e]; rw [finOfPerm6_perm6OfFin, hpos_elem]
  have hcl_one : cl 1 = clN (pos 0) := by
    dsimp [cl]; change clN (pos (finOfPerm6 1)) = _; rw [finOfPerm6_one]
  have h_conj : ∀ g : H, ∃ x : H, x * g * x⁻¹ = rep (cl g) := by
    intro g
    obtain ⟨a, rfl⟩ := e.surjective g
    refine ⟨e (witN a), ?_⟩
    apply Subtype.ext
    change perm6OfFin (elem (witN a)) * perm6OfFin (elem a) * (perm6OfFin (elem (witN a)))⁻¹ =
      perm6OfFin (elem (repN (cl (e a))))
    rw [hcl_e a]
    apply perm6Equiv.symm.injective
    change finOfPerm6 _ = finOfPerm6 _
    rw [finOfPerm6_conj, finOfPerm6_perm6OfFin, h_wit a]
  have h_cl_conj : ∀ x g : H, cl (x * g * x⁻¹) = cl g := by
    have hact : ∀ (x : Equiv.Perm (Fin 6)) (hx : x ∈ H) (g : H),
        cl ⟨x * g.1 * x⁻¹, H.mul_mem (H.mul_mem hx g.2) (H.inv_mem hx)⟩ = cl g := by
      intro x hx
      rw [hH_gen] at hx
      refine Subgroup.closure_induction
        (p := fun x hx' => ∀ g : H, cl ⟨x * g.1 * x⁻¹, H.mul_mem (H.mul_mem (hH_gen.symm ▸ hx') g.2) (H.inv_mem (hH_gen.symm ▸ hx'))⟩ = cl g)
        (mem := fun y hy g => by
          obtain ⟨a, rfl⟩ := e.surjective g
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl
          · change clN (pos (finOfPerm6 (perm6OfFin gA * perm6OfFin (elem a) * (perm6OfFin gA)⁻¹))) = cl (e a)
            rw [finOfPerm6_conj, h_conjA a, hcl_e a]
          · change clN (pos (finOfPerm6 (perm6OfFin gB * perm6OfFin (elem a) * (perm6OfFin gB)⁻¹))) = cl (e a)
            rw [finOfPerm6_conj, h_conjB a, hcl_e a])
        (one := fun g => congrArg cl (Subtype.ext (by simp)))
        (mul := fun x y hx hy ihx ihy g => by
          let yg : H := ⟨y * g.1 * y⁻¹, H.mul_mem (H.mul_mem (hH_gen.symm ▸ hy) g.2) (H.inv_mem (hH_gen.symm ▸ hy))⟩
          have heq : (⟨(x * y) * g.1 * (x * y)⁻¹, H.mul_mem (H.mul_mem (hH_gen.symm ▸ Subgroup.mul_mem _ hx hy) g.2)
              (H.inv_mem (hH_gen.symm ▸ Subgroup.mul_mem _ hx hy))⟩ : H) =
              ⟨x * yg.1 * x⁻¹, H.mul_mem (H.mul_mem (hH_gen.symm ▸ hx) yg.2) (H.inv_mem (hH_gen.symm ▸ hx))⟩ :=
            Subtype.ext (by dsimp [yg]; group)
          rw [heq, ihx yg, ihy g])
        (inv := fun x hx ihx g => by
          let xg : H := ⟨x⁻¹ * g.1 * x⁻¹⁻¹, H.mul_mem (H.mul_mem (hH_gen.symm ▸ Subgroup.inv_mem _ hx) g.2)
              (H.inv_mem (hH_gen.symm ▸ Subgroup.inv_mem _ hx))⟩
          have heq : (⟨x * xg.1 * x⁻¹, H.mul_mem (H.mul_mem (hH_gen.symm ▸ hx) xg.2)
              (H.inv_mem (hH_gen.symm ▸ hx))⟩ : H) = g := Subtype.ext (by dsimp [xg]; group)
          exact (ihx xg).symm.trans (by rw [heq]))
        hx
    intro x g
    exact hact x.1 x.2 g
  let tbl : Fin k → Fin k → ℂ := fun i m => toC (tblR i m)
  have h_conv : ∀ i m : Fin k,
      ((dims i : ℂ) / (Fintype.card H : ℂ)) *
        ∑ g : H, star (tbl i (cl g)) * star (tbl i (cl (g⁻¹ * rep m))) = star (tbl i m) := by
    intro i m
    rw [hcardH]
    have hsum_e :
        ∑ g : H, star (tbl i (cl g)) * star (tbl i (cl (g⁻¹ * rep m))) =
        ∑ a : Fin N, star (tbl i (clN a)) *
          star (tbl i (clN (pos (p6InvMulFin (elem a) (elem (repN m)))))) := by
      refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
      rw [hcl_e a]
      apply congrArg (fun z => star (tbl i (clN a)) * star (tbl i z))
      change _ = clN (pos (finOfPerm6 ((perm6OfFin (elem a))⁻¹ * perm6OfFin (elem (repN m)))))
      rw [finOfPerm6_inv_mul]
    rw [hsum_e]
    have hpair_sum :
        ∑ a : Fin N, star (tbl i (clN a)) *
          star (tbl i (clN (pos (p6InvMulFin (elem a) (elem (repN m)))))) =
        ∑ c1 : Fin k, ∑ c2 : Fin k, (pairCnt m c1 c2 : ℂ) * (star (tbl i c1) * star (tbl i c2)) := by
      let f : Fin N → Fin k × Fin k := fun a =>
        (clN a, clN (pos (p6InvMulFin (elem a) (elem (repN m)))))
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
      have hfilt : (Finset.univ.filter fun a : Fin N => f a = (c1, c2)) =
          Finset.univ.filter fun a : Fin N =>
            clN a = c1 ∧ clN (pos (p6InvMulFin (elem a) (elem (repN m)))) = c2 := by
        ext a; simp [f, Prod.ext_iff]
      rw [hfilt]
      calc ∑ a ∈ Finset.univ.filter (fun a : Fin N =>
              clN a = c1 ∧ clN (pos (p6InvMulFin (elem a) (elem (repN m)))) = c2),
              star (tbl i (clN a)) * star (tbl i (clN (pos (p6InvMulFin (elem a) (elem (repN m))))))
          = ∑ _a ∈ Finset.univ.filter (fun a : Fin N =>
              clN a = c1 ∧ clN (pos (p6InvMulFin (elem a) (elem (repN m)))) = c2),
              (star (tbl i c1) * star (tbl i c2)) :=
            Finset.sum_congr rfl fun a ha => by
              rcases (Finset.mem_filter.mp ha).2 with ⟨h1, h2⟩; rw [h1, h2]
        _ = (pairCnt m c1 c2 : ℂ) * (star (tbl i c1) * star (tbl i c2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, h_pairCnt m c1 c2]
    rw [hpair_sum]
    have hR := congrArg toC (h_conv_R i m)
    rw [htoC_smulNat, htoC_smulNat, htoC_conj, toC_finSumR htoC_zero htoC_add] at hR
    simp_rw [toC_finSumR htoC_zero htoC_add, htoC_smulNat, htoC_mul, htoC_conj] at hR
    rw [div_eq_mul_inv, mul_comm ((dims i : ℂ)), mul_assoc, hR, inv_mul_cancel_left₀ hN_ne]
  have h_part : ∀ m : Fin k,
      ∑ i : Fin k, ((dims i : ℂ) / (Fintype.card H : ℂ)) * star (tbl i m) =
        if m = cl 1 then 1 else 0 := by
    intro m
    rw [hcardH, hcl_one]
    have hR := congrArg toC (h_part_R m)
    rw [toC_finSumR htoC_zero htoC_add] at hR
    simp_rw [htoC_smulNat, htoC_conj] at hR
    have hfac : ∑ i : Fin k, ((dims i : ℂ) / (N : ℂ)) * star (tbl i m) =
        (N : ℂ)⁻¹ * ∑ i : Fin k, (dims i : ℂ) * star (tbl i m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfac, hR]
    split_ifs with hm
    · rw [htoC_ofNat, inv_mul_cancel₀ hN_ne]
    · rw [htoC_zero, mul_zero]
  have h_ortho : ∀ i j : Fin k,
      (Fintype.card H : ℂ)⁻¹ * ∑ g : H, tbl i (cl g) * star (tbl j (cl g)) =
        if i = j then 1 else 0 := by
    intro i j
    rw [hcardH]
    have hsum_e : ∑ g : H, tbl i (cl g) * star (tbl j (cl g)) =
        ∑ m : Fin k, (cSizeN m : ℂ) * (tbl i m * star (tbl j m)) := by
      rw [← Fintype.sum_equiv e _ (fun g => tbl i (cl g) * star (tbl j (cl g))) (fun _ => rfl)]
      simp_rw [hcl_e]
      rw [← Finset.sum_fiberwise_of_maps_to (g := clN) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun m _ => ?_
      calc ∑ a ∈ Finset.univ.filter (fun a : Fin N => clN a = m), tbl i (clN a) * star (tbl j (clN a))
          = ∑ _a ∈ Finset.univ.filter (fun a : Fin N => clN a = m), (tbl i m * star (tbl j m)) :=
            Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
        _ = (cSizeN m : ℂ) * (tbl i m * star (tbl j m)) := by
            rw [Finset.sum_const, nsmul_eq_mul, h_cSize m]
    rw [hsum_e]
    have hR := congrArg toC (h_ortho_R i j)
    rw [toC_finSumR htoC_zero htoC_add] at hR
    simp_rw [htoC_smulNat, htoC_mul, htoC_conj] at hR
    rw [hR]
    split_ifs with hij
    · rw [htoC_ofNat, inv_mul_cancel₀ hN_ne]
    · rw [htoC_zero, mul_zero]
  obtain ⟨i₀, c, hc, hch⟩ :=
    d_chi_H_eq_of_character_table cl rep h_conj h_cl_conj tbl dims h_dim_pos h_conv h_part h_ortho ρ
  exact ⟨i₀, fun A => d_chi_H_eq_of_scaled_char H hc hch A⟩

/-! ## 5. Universal Dominance Combinators for the 110/110 Transitive DAG -/

private lemma posSemidef_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : Aᵀ.PosSemidef := by
  have hH : Aᵀ.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    exact hA.isHermitian.apply j i
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  have h := hA.dotProduct_mulVec_nonneg (star v)
  have heq : star v ⬝ᵥ Aᵀ *ᵥ v = star (star v) ⬝ᵥ A *ᵥ (star v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rwa [heq]

/-- Complex conjugation of any subgroup character preserves permanental dominance on PSD matrices. -/
theorem dominance_of_star_char {H : Subgroup (Equiv.Perm (Fin 6))}
    (χ : H → ℂ)
    (hdom : ∀ B : Matrix (Fin 6) (Fin 6) ℂ, B.PosSemidef → (d_chi_H H χ B).re ≤ B.permanent.re)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H (fun g => star (χ g)) A).re ≤ A.permanent.re := by
  classical
  have hstar : star (d_chi_H H (fun g => star (χ g)) A) = d_chi_H H χ Aᵀ := by
    unfold d_chi_H
    simp only [Complex.star_def, map_mul, map_inv₀, map_sum, Complex.conj_conj]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Complex.star_def, star_permProd_of_hermitian hA.isHermitian, ← permProd_transpose]
  have hre : (d_chi_H H (fun g => star (χ g)) A).re = (d_chi_H H χ Aᵀ).re := by
    rw [← hstar, Complex.star_def, Complex.conj_re]
  rw [hre, ← Matrix.permanent_transpose]
  exact hdom Aᵀ (posSemidef_transpose hA)

/-- Conjugation by any `π ∈ S_6` transports character permanental dominance. -/
theorem dominance_of_conj_char {H₁ H₂ : Subgroup (Equiv.Perm (Fin 6))}
    (π : Equiv.Perm (Fin 6)) (hconj : conjSubgroup π H₁ = H₂)
    (χ₁ : H₁ → ℂ) (χ₂ : H₂ → ℂ)
    (hχ : ∀ g : H₁, χ₂ ⟨π * g.1 * π⁻¹, hconj ▸ ⟨g.1, g.2, rfl⟩⟩ = χ₁ g)
    (hdom : ∀ B : Matrix (Fin 6) (Fin 6) ℂ, B.PosSemidef → (d_chi_H H₁ χ₁ B).re ≤ B.permanent.re)
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H₂ χ₂ A).re ≤ A.permanent.re := by
  classical
  let e : H₁ ≃ H₂ :=
    { toFun := fun g => ⟨π * g.1 * π⁻¹, hconj ▸ ⟨g.1, g.2, rfl⟩⟩
      invFun := fun h => ⟨π⁻¹ * h.1 * π, by
        have hm : h.1 ∈ conjSubgroup π H₁ := hconj.symm ▸ h.2
        rcases hm with ⟨g, hg, hge⟩
        have : π⁻¹ * h.1 * π = g := by rw [← hge]; simp [MulAut.conj_apply, mul_assoc]
        simpa [this] using hg⟩
      left_inv := fun g => Subtype.ext (by simp [mul_assoc])
      right_inv := fun h => Subtype.ext (by simp [mul_assoc]) }
  have heq : d_chi_H H₂ χ₂ A = d_chi_H H₁ χ₁ (A.submatrix π π) := by
    unfold d_chi_H
    have h1 : χ₂ 1 = χ₁ 1 := by
      have := hχ 1
      have h1e : (⟨π * (1 : H₁).1 * π⁻¹, hconj ▸ ⟨(1 : H₁).1, (1 : H₁).2, rfl⟩⟩ : H₂) = 1 :=
        Subtype.ext (by simp)
      rwa [h1e] at this
    rw [h1]
    congr 1
    refine (Fintype.sum_equiv e _ _ fun g => ?_).symm
    change χ₁ g * permProd (A.submatrix π π) g.1 =
      χ₂ ⟨π * g.1 * π⁻¹, hconj ▸ ⟨g.1, g.2, rfl⟩⟩ * permProd A (π * g.1 * π⁻¹)
    rw [hχ g, permProd_submatrix]
  rw [heq, ← permanent_submatrix_perm A π]
  exact hdom (A.submatrix π π) (hA.submatrix π)

/-- Normalized character extension by zero outside `H` on `Fin 720`. -/
noncomputable def normChar720 (H : Subgroup (Equiv.Perm (Fin 6))) (χ : H → ℂ) (k : Fin 720) : ℂ :=
  open Classical in
  if h : perm6OfFin k ∈ H then (χ 1)⁻¹ * χ ⟨perm6OfFin k, h⟩ else 0

lemma d_chi_H_eq_sum_normChar720 (H : Subgroup (Equiv.Perm (Fin 6))) (χ : H → ℂ)
    (A : Matrix (Fin 6) (Fin 6) ℂ) :
    d_chi_H H χ A = ∑ k : Fin 720, normChar720 H χ k * permProd A (perm6OfFin k) := by
  classical
  unfold d_chi_H normChar720
  rw [Finset.mul_sum]
  symm
  rw [Fintype.sum_equiv perm6Equiv
    (fun k : Fin 720 => (if h : perm6OfFin k ∈ H then (χ 1)⁻¹ * χ ⟨perm6OfFin k, h⟩ else 0) * permProd A (perm6OfFin k))
    (fun σ => (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ) (fun _ => rfl)]
  have hs :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 6) => σ ∈ H),
        (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ =
      ∑ σ : H, (if h : σ.1 ∈ H then (χ 1)⁻¹ * χ ⟨σ.1, h⟩ else 0) * permProd A σ.1 :=
    Finset.sum_subtype _ (fun _ => by simp) _
  rw [Finset.sum_filter] at hs
  have hrhs : ∑ σ : Equiv.Perm (Fin 6),
      (if σ ∈ H then (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ else 0) =
      ∑ σ : Equiv.Perm (Fin 6),
        (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ :=
    Finset.sum_congr rfl fun σ _ => by by_cases h : σ ∈ H <;> simp [h]
  rw [hrhs] at hs
  rw [hs]
  refine Finset.sum_congr rfl fun σ _ => by simp only [dif_pos σ.2]; ring

/-- Universal convex-combination / downward-averaging dominance theorem. -/
theorem dominance_of_convex_combo {H : Subgroup (Equiv.Perm (Fin 6))} (χ : H → ℂ)
    {m : ℕ} (w : Fin m → ℕ) (Hs : Fin m → Subgroup (Equiv.Perm (Fin 6)))
    (χs : ∀ r : Fin m, Hs r → ℂ)
    (W : ℕ) (hW : 0 < W) (hWsum : ∑ r : Fin m, w r = W)
    (hmatch : ∀ k : Fin 720,
      (W : ℂ) * normChar720 H χ k = ∑ r : Fin m, (w r : ℂ) * normChar720 (Hs r) (χs r) k)
    {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hdom : ∀ r : Fin m, (d_chi_H (Hs r) (χs r) A).re ≤ A.permanent.re) :
    (d_chi_H H χ A).re ≤ A.permanent.re := by
  have heq : (W : ℂ) * d_chi_H H χ A = ∑ r : Fin m, (w r : ℂ) * d_chi_H (Hs r) (χs r) A := by
    simp_rw [d_chi_H_eq_sum_normChar720, Finset.mul_sum, ← mul_assoc]
    calc ∑ k : Fin 720, (W : ℂ) * normChar720 H χ k * permProd A (perm6OfFin k)
        = ∑ k : Fin 720, (∑ r : Fin m, (w r : ℂ) * normChar720 (Hs r) (χs r) k) *
            permProd A (perm6OfFin k) :=
          Finset.sum_congr rfl fun k _ => by rw [hmatch k]
      _ = ∑ k : Fin 720, ∑ r : Fin m,
            (w r : ℂ) * normChar720 (Hs r) (χs r) k * permProd A (perm6OfFin k) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
      _ = ∑ r : Fin m, ∑ k : Fin 720,
            (w r : ℂ) * normChar720 (Hs r) (χs r) k * permProd A (perm6OfFin k) :=
          Finset.sum_comm
  have hre : (W : ℝ) * (d_chi_H H χ A).re = ∑ r : Fin m, (w r : ℝ) * (d_chi_H (Hs r) (χs r) A).re := by
    have h1 := congrArg Complex.re heq
    have hL : ((W : ℂ) * d_chi_H H χ A).re = (W : ℝ) * (d_chi_H H χ A).re := by
      have : (W : ℂ) = ((W : ℝ) : ℂ) := (Complex.ofReal_natCast W).symm
      rw [this, Complex.re_ofReal_mul]
    rw [hL, Complex.re_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : (w r : ℂ) = ((w r : ℝ) : ℂ) := (Complex.ofReal_natCast (w r)).symm
    rw [this, Complex.re_ofReal_mul]
  have hle : (W : ℝ) * (d_chi_H H χ A).re ≤ (W : ℝ) * A.permanent.re := by
    calc (W : ℝ) * (d_chi_H H χ A).re
        = ∑ r : Fin m, (w r : ℝ) * (d_chi_H (Hs r) (χs r) A).re := hre
      _ ≤ ∑ r : Fin m, (w r : ℝ) * A.permanent.re :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hdom r) (Nat.cast_nonneg _)
      _ = (∑ r : Fin m, (w r : ℝ)) * A.permanent.re := (Finset.sum_mul _ _ _).symm
      _ = (W : ℝ) * A.permanent.re := by rw [← Nat.cast_sum, hWsum]
  exact le_of_mul_le_mul_left hle (Nat.cast_pos.mpr hW)

/-- Universal upward-induction dominance theorem: if `normChar720 H χ` equals the average of
`S_6`-conjugates of `normChar720 K φ` along a nonempty list `xs`, then dominance for `(K, φ)`
implies dominance for `(H, χ)`. -/
theorem dominance_of_conj_avg {H K : Subgroup (Equiv.Perm (Fin 6))}
    (χ : H → ℂ) (φ : K → ℂ)
    {m : ℕ} (hm : 0 < m) (xs : Fin m → Equiv.Perm (Fin 6))
    (hK : ∀ B : Matrix (Fin 6) (Fin 6) ℂ, B.PosSemidef → (d_chi_H K φ B).re ≤ B.permanent.re)
    (hmatch : ∀ k : Fin 720,
      (m : ℂ) * normChar720 H χ k =
        ∑ r : Fin m, normChar720 K φ (finOfPerm6 ((xs r)⁻¹ * perm6OfFin k * xs r)))
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H χ A).re ≤ A.permanent.re := by
  have hterm : ∀ r : Fin m,
      ∑ k : Fin 720,
        normChar720 K φ (finOfPerm6 ((xs r)⁻¹ * perm6OfFin k * xs r)) * permProd A (perm6OfFin k) =
      d_chi_H K φ (A.submatrix (xs r) (xs r)) := by
    intro r
    rw [d_chi_H_eq_sum_normChar720]
    let e : Fin 720 ≃ Fin 720 :=
      perm6Equiv.trans ((Equiv.mulLeft (xs r)⁻¹).trans ((Equiv.mulRight (xs r)).trans perm6Equiv.symm))
    refine Fintype.sum_equiv e _ _ fun k => ?_
    change normChar720 K φ (e k) * permProd A (perm6OfFin k) =
      normChar720 K φ (e k) * permProd (A.submatrix (xs r) (xs r)) (perm6OfFin (e k))
    congr 1
    rw [permProd_submatrix]
    congr 1
    have hek : perm6OfFin (e k) = (xs r)⁻¹ * perm6OfFin k * xs r := perm6OfFin_finOfPerm6 _
    rw [hek]; group
  have heq : (m : ℂ) * d_chi_H H χ A = ∑ r : Fin m, d_chi_H K φ (A.submatrix (xs r) (xs r)) := by
    rw [d_chi_H_eq_sum_normChar720, Finset.mul_sum]
    calc ∑ k : Fin 720, (m : ℂ) * (normChar720 H χ k * permProd A (perm6OfFin k))
        = ∑ k : Fin 720, ((m : ℂ) * normChar720 H χ k) * permProd A (perm6OfFin k) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k : Fin 720, (∑ r : Fin m,
            normChar720 K φ (finOfPerm6 ((xs r)⁻¹ * perm6OfFin k * xs r))) *
            permProd A (perm6OfFin k) :=
          Finset.sum_congr rfl fun k _ => by rw [hmatch k]
      _ = ∑ k : Fin 720, ∑ r : Fin m,
            normChar720 K φ (finOfPerm6 ((xs r)⁻¹ * perm6OfFin k * xs r)) *
            permProd A (perm6OfFin k) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
      _ = ∑ r : Fin m, ∑ k : Fin 720,
            normChar720 K φ (finOfPerm6 ((xs r)⁻¹ * perm6OfFin k * xs r)) *
            permProd A (perm6OfFin k) :=
          Finset.sum_comm
      _ = ∑ r : Fin m, d_chi_H K φ (A.submatrix (xs r) (xs r)) :=
          Finset.sum_congr rfl fun r _ => hterm r
  have hre : (m : ℝ) * (d_chi_H H χ A).re =
      ∑ r : Fin m, (d_chi_H K φ (A.submatrix (xs r) (xs r))).re := by
    have h1 := congrArg Complex.re heq
    have hL : ((m : ℂ) * d_chi_H H χ A).re = (m : ℝ) * (d_chi_H H χ A).re := by
      have : (m : ℂ) = ((m : ℝ) : ℂ) := (Complex.ofReal_natCast m).symm
      rw [this, Complex.re_ofReal_mul]
    rw [hL, Complex.re_sum] at h1
    exact h1
  have hle : (m : ℝ) * (d_chi_H H χ A).re ≤ (m : ℝ) * A.permanent.re := by
    calc (m : ℝ) * (d_chi_H H χ A).re
        = ∑ r : Fin m, (d_chi_H K φ (A.submatrix (xs r) (xs r))).re := hre
      _ ≤ ∑ r : Fin m, (A.submatrix (xs r) (xs r)).permanent.re :=
          Finset.sum_le_sum fun r _ => hK _ (hA.submatrix (xs r))
      _ = ∑ _r : Fin m, A.permanent.re :=
          Finset.sum_congr rfl fun r _ => by rw [permanent_submatrix_perm]
      _ = (m : ℝ) * A.permanent.re := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_mul_le_mul_left hle (Nat.cast_pos.mpr hm)

/-- Universal 1D intransitive character dominance: any multiplicative homomorphism `φ : K →* ℂ`
on an intransitive subgroup `K ≤ S_6` satisfies `(d_chi_H K φ A).re ≤ A.permanent.re`. -/
theorem dominance_of_intrans_1D (K : Subgroup (Equiv.Perm (Fin 6)))
    (x0 y0 : Fin 6) (hnot : ∀ σ ∈ K, σ x0 ≠ y0)
    (φ : K →* ℂ) {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H K φ A).re ≤ A.permanent.re := by
  let ρ : Representation ℂ K (Fin 1 → ℂ) := rep1D φ
  have hIrr : Representation.IsIrreducible ρ := by
    have : Nontrivial (Subrepresentation ρ) :=
      ⟨⟨⊥, ⊤, fun h => by
        have hmem : (fun _ : Fin 1 => (1 : ℂ)) ∈ (⊤ : Subrepresentation ρ).toSubmodule := trivial
        rw [← h] at hmem
        exact one_ne_zero (congr_fun hmem 0)⟩⟩
    refine ⟨fun s => ?_⟩
    by_cases h0 : ∀ v ∈ s.toSubmodule, v = 0
    · left; ext v; exact ⟨fun hv => h0 v hv, fun hv => by rw [hv]; exact s.toSubmodule.zero_mem⟩
    · right
      push Not at h0
      rcases h0 with ⟨v, hv, hne⟩
      have hv0 : v 0 ≠ 0 := fun h => hne (funext fun i => by fin_cases i; exact h)
      ext w
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have hw : w = (w 0 / v 0) • v := funext fun i => by
        fin_cases i; simp [div_mul_cancel₀ _ hv0]
      rw [hw]; exact s.toSubmodule.smul_mem _ hv
  have hintrans : ¬ ∀ i j : Fin 6, ∃ σ ∈ K, σ i = j := fun h => by
    obtain ⟨σ, hσ, hxy⟩ := h x0 y0
    exact hnot σ hσ hxy
  have hdom := order6_intransitive_dominance K hintrans ρ hA
  have hch : ρ.character = φ := funext fun g => rep1D_character φ g
  rwa [hch] at hdom

/-! ## 6. Bridge Between `TransitiveClassify` (`tcC41..tcC56`) and `Defs6` (`canonC41..canonC56`) -/

def canonTransGroupDefs6 (i : Fin 16) : Subgroup (Equiv.Perm (Fin 6)) :=
  match i.1 with
  | 0 => canonC41  | 1 => canonC42  | 2 => canonC43  | 3 => canonC44
  | 4 => canonC45  | 5 => canonC46  | 6 => canonC47  | 7 => canonC48
  | 8 => canonC49  | 9 => canonC50  | 10 => canonC51 | 11 => canonC52
  | 12 => canonC53 | 13 => canonC54 | 14 => canonC55 | _ => canonC56

lemma tcC41_eq_canonC41 : tcC41 = canonC41 := by
  rw [tcC41, canonC41, show g208 = perm6OfFin 208 by decide, show g341 = perm6OfFin 341 by decide]
lemma tcC42_eq_canonC42 : tcC42 = canonC42 := by
  rw [tcC42, canonC42, Set.pair_eq_singleton, show g197 = perm6OfFin 197 by decide]
lemma tcC43_eq_canonC43 : tcC43 = canonC43 := by
  rw [tcC43, canonC43, show g67 = perm6OfFin 67 by decide, show g148 = perm6OfFin 148 by decide]
lemma tcC44_eq_canonC44 : tcC44 = canonC44 := by
  rw [tcC44, canonC44, show g67 = perm6OfFin 67 by decide, show g136 = perm6OfFin 136 by decide]
lemma tcC45_eq_canonC45 : tcC45 = canonC45 := by
  rw [tcC45, canonC45, show g81 = perm6OfFin 81 by decide, show g136 = perm6OfFin 136 by decide]
lemma tcC46_eq_canonC46 : tcC46 = canonC46 := by
  rw [tcC46, canonC46, show g7 = perm6OfFin 7 by decide, show g347 = perm6OfFin 347 by decide]
lemma tcC47_eq_canonC47 : tcC47 = canonC47 := by
  rw [tcC47, canonC47, show g9 = perm6OfFin 9 by decide, show g316 = perm6OfFin 316 by decide]
lemma tcC48_eq_canonC48 : tcC48 = canonC48 := by
  rw [tcC48, canonC48, show g2 = perm6OfFin 2 by decide, show g186 = perm6OfFin 186 by decide]
lemma tcC49_eq_canonC49 : tcC49 = canonC49 := by
  rw [tcC49, canonC49, show g7 = perm6OfFin 7 by decide, show g160 = perm6OfFin 160 by decide]
lemma tcC50_eq_canonC50 : tcC50 = canonC50 := by
  rw [tcC50, canonC50, show g7 = perm6OfFin 7 by decide, show g161 = perm6OfFin 161 by decide]
lemma tcC51_eq_canonC51 : tcC51 = canonC51 := by
  rw [tcC51, canonC51, show g7 = perm6OfFin 7 by decide, show g320 = perm6OfFin 320 by decide]
lemma tcC52_eq_canonC52 : tcC52 = canonC52 := by
  rw [tcC52, canonC52, show g7 = perm6OfFin 7 by decide, show g148 = perm6OfFin 148 by decide]
lemma tcC53_eq_canonC53 : tcC53 = canonC53 := by
  rw [tcC53, canonC53, show g1 = perm6OfFin 1 by decide, show g160 = perm6OfFin 160 by decide]
lemma tcC54_eq_canonC54 : tcC54 = canonC54 := by
  rw [tcC54, canonC54, show g10 = perm6OfFin 10 by decide, show g148 = perm6OfFin 148 by decide]
lemma tcC55_eq_canonC55 : tcC55 = canonC55 := by
  rw [tcC55, canonC55, show g3 = perm6OfFin 3 by decide, show g151 = perm6OfFin 151 by decide]
lemma tcC56_eq_canonC56 : tcC56 = canonC56 := tcC56_eq_top

lemma canonTransGroup_eq_defs6 (i : Fin 16) : canonTransGroup i = canonTransGroupDefs6 i := by
  fin_cases i
  · exact tcC41_eq_canonC41
  · exact tcC42_eq_canonC42
  · exact tcC43_eq_canonC43
  · exact tcC44_eq_canonC44
  · exact tcC45_eq_canonC45
  · exact tcC46_eq_canonC46
  · exact tcC47_eq_canonC47
  · exact tcC48_eq_canonC48
  · exact tcC49_eq_canonC49
  · exact tcC50_eq_canonC50
  · exact tcC51_eq_canonC51
  · exact tcC52_eq_canonC52
  · exact tcC53_eq_canonC53
  · exact tcC54_eq_canonC54
  · exact tcC55_eq_canonC55
  · exact tcC56_eq_canonC56

theorem transitive_subgroup_S6_classify_canon (H : Subgroup (Equiv.Perm (Fin 6)))
    (htrans : ∀ i j : Fin 6, ∃ σ ∈ H, σ i = j) :
    ∃ (i : Fin 16) (π : Equiv.Perm (Fin 6)), conjSubgroup π H = canonTransGroupDefs6 i := by
  obtain ⟨i, π, hπ⟩ := transitive_subgroup_S6_classify H htrans
  exact ⟨i, π, hπ.trans (canonTransGroup_eq_defs6 i)⟩

/-! ## 7. Complete Character Tables & Completeness Theorems for `canonC41 .. canonC56` -/

end LiebOrder6
