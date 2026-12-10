import Conjectures.LiebOrder7.Defs7
import Conjectures.LiebOrder7.TransitiveClassify7
import Conjectures.LiebOrder6.CharTableEngine
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RepresentationTheory.Submodule

/-!
# Lieb's Permanental Dominance Conjecture (Order 7): Character-Table Engine & Completeness

Provides for Order 7 (`Fin 5040` / `Equiv.Perm (Fin 7)`):
1. Fast `P7` index arithmetic (`p7MulFin`, `p7InvFin`, `p7ConjFin`, `p7InvMulFin`) and equivalences.
2. Composite quadratic-integer ring `ZOHeegner7 = ℤ[ω, β]` (for `F_21`, which combines `ω` and `β`)
   and `ZHeegner7` ring-table helpers.
3. Generic `tallySlicesList_eq` over `CntBT` for fast `O(N)` kernel verification of `5040`-entry
   and `2520`-entry pair-count tables.
4. `char_complete_of_ring_table7` reusing `Conjectures.LiebOrder6.CharTableEngine.d_chi_H_eq_of_character_table`.
5. Universal `Fin 7` dominance combinators:
   `d_chi_H_congr_subgroup7`, `dominance_of_eq_char_H7`, `dominance_of_star_char7`,
   `dominance_of_conj_char7`, `normChar5040`, `dominance_of_downward_2_7`, `dominance_of_convex_combo7`.
6. Pure linear-algebraic character completeness for `canonC7` (7/7 1D unitary irreps) and
   `canonD7` (all `1D` + `2D` irreps without needing cubic fields).
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5 LiebOrder6

namespace LiebOrder7

/-! ## 1. Fast `P7` Index Arithmetic on `Fin 5040` -/

def p7MulFin (a b : Fin 5040) : Fin 5040 :=
  ⟨((p7OfNat a.1).comp (p7OfNat b.1)).lehmer % 5040, Nat.mod_lt _ (by decide)⟩

def p7InvFin (a : Fin 5040) : Fin 5040 :=
  ⟨(p7OfNat a.1).inv.lehmer % 5040, Nat.mod_lt _ (by decide)⟩

def p7ConjFin (x a : Fin 5040) : Fin 5040 :=
  ⟨(((p7OfNat x.1).comp (p7OfNat a.1)).comp (p7OfNat x.1).inv).lehmer % 5040,
    Nat.mod_lt _ (by decide)⟩

def p7InvMulFin (a b : Fin 5040) : Fin 5040 :=
  ⟨((p7OfNat a.1).inv.comp (p7OfNat b.1)).lehmer % 5040, Nat.mod_lt _ (by decide)⟩

lemma perm7OfFin_zero : perm7OfFin 0 = 1 := by
  apply Equiv.ext; intro i; fin_cases i <;> decide

lemma finOfPerm7_one : finOfPerm7 1 = 0 := by
  rw [← perm7OfFin_zero, finOfPerm7_perm7OfFin]

lemma finOfPerm7_mul (a b : Fin 5040) :
    finOfPerm7 (perm7OfFin a * perm7OfFin b) = p7MulFin a b := by
  apply Fin.ext
  change (P7.ofPerm (perm7OfFin a * perm7OfFin b)).lehmer % 5040 = _
  rw [P7.ofPerm_mul, p7_ofPerm_perm7OfFin, p7_ofPerm_perm7OfFin]; rfl

lemma finOfPerm7_inv (a : Fin 5040) :
    finOfPerm7 (perm7OfFin a)⁻¹ = p7InvFin a := by
  apply Fin.ext
  change (P7.ofPerm (perm7OfFin a)⁻¹).lehmer % 5040 = _
  rw [p7_ofPerm_inv, p7_ofPerm_perm7OfFin]; rfl

lemma finOfPerm7_conj (x a : Fin 5040) :
    finOfPerm7 (perm7OfFin x * perm7OfFin a * (perm7OfFin x)⁻¹) = p7ConjFin x a := by
  apply Fin.ext
  change (P7.ofPerm (perm7OfFin x * perm7OfFin a * (perm7OfFin x)⁻¹)).lehmer % 5040 = _
  rw [P7.ofPerm_mul, P7.ofPerm_mul, p7_ofPerm_inv, p7_ofPerm_perm7OfFin, p7_ofPerm_perm7OfFin]; rfl

lemma finOfPerm7_inv_mul (a b : Fin 5040) :
    finOfPerm7 ((perm7OfFin a)⁻¹ * perm7OfFin b) = p7InvMulFin a b := by
  apply Fin.ext
  change (P7.ofPerm ((perm7OfFin a)⁻¹ * perm7OfFin b)).lehmer % 5040 = _
  rw [P7.ofPerm_mul, p7_ofPerm_inv, p7_ofPerm_perm7OfFin, p7_ofPerm_perm7OfFin]; rfl

lemma finOfPerm7_inv_conj {x xi : Fin 5040} (hxi : p7InvFin x = xi) (k : Fin 5040) :
    finOfPerm7 ((perm7OfFin x)⁻¹ * perm7OfFin k * perm7OfFin x) = p7ConjFin xi k := by
  have h1 : (perm7OfFin x)⁻¹ = perm7OfFin xi := by
    rw [← perm7OfFin_finOfPerm7 (perm7OfFin x)⁻¹, finOfPerm7_inv, hxi]
  have h2 : perm7OfFin x = (perm7OfFin xi)⁻¹ := by rw [← h1, inv_inv]
  rw [← finOfPerm7_conj xi k]
  exact congrArg finOfPerm7 (congrArg₂ (· * ·) (congrArg (· * perm7OfFin k) h1) h2)

/-! ## 2. Ring Helpers (`ZHeegner7` and `ZOHeegner7 = ℤ[ω, β]`) -/

lemma zheegner7_toC_zero : ZHeegner7.toC ZHeegner7.zero = 0 := by
  simp [ZBeta7.toC, ZBeta7.zero]

lemma zheegner7_toC_smulNat (n : ℕ) (x : ZHeegner7) :
    ZHeegner7.toC (ZHeegner7.smulInt (n : ℤ) x) = (n : ℂ) * ZHeegner7.toC x := by
  simp [ZBeta7.toC, ZBeta7.smulInt]; ring

lemma zheegner7_toC_ofNat (n : ℕ) : ZHeegner7.toC ⟨(n : ℤ), 0⟩ = (n : ℂ) := by
  simp [ZBeta7.toC]

/-- Composite ring `ℤ[ω, β]` where `ω^2 + ω + 1 = 0` (`omega3`) and `β^2 + β + 2 = 0` (`beta7`),
representing `a + b*ω + c*β + d*ω*β` (`F_21` character ring). -/
structure ZOHeegner7 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

namespace ZOHeegner7

def zero : ZOHeegner7 := ⟨0, 0, 0, 0⟩
def add (x y : ZOHeegner7) : ZOHeegner7 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def smulNat (n : ℕ) (x : ZOHeegner7) : ZOHeegner7 :=
  ⟨(n : ℤ) * x.a, (n : ℤ) * x.b, (n : ℤ) * x.c, (n : ℤ) * x.d⟩
def ofNat (n : ℕ) : ZOHeegner7 := ⟨(n : ℤ), 0, 0, 0⟩

def mul (x y : ZOHeegner7) : ZOHeegner7 :=
  ⟨x.a * y.a - x.b * y.b - 2 * x.c * y.c + 2 * x.d * y.d,
   x.a * y.b + x.b * y.a - x.b * y.b - 2 * x.c * y.d - 2 * x.d * y.c + 2 * x.d * y.d,
   x.a * y.c + x.c * y.a - x.b * y.d - x.d * y.b - x.c * y.c + x.d * y.d,
   x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b - x.b * y.d - x.d * y.b - x.c * y.d - x.d * y.c + x.d * y.d⟩

def conj (x : ZOHeegner7) : ZOHeegner7 :=
  ⟨x.a - x.b - x.c + x.d, -x.b + x.d, -x.c + x.d, x.d⟩

noncomputable def toC (x : ZOHeegner7) : ℂ :=
  (x.a : ℂ) + (x.b : ℂ) * omega3 + (x.c : ℂ) * beta7 + (x.d : ℂ) * omega3 * beta7

lemma toC_zero : toC zero = 0 := by simp [toC, zero]
lemma toC_add (x y : ZOHeegner7) : toC (add x y) = toC x + toC y := by simp [toC, add]; ring
lemma toC_smulNat (n : ℕ) (x : ZOHeegner7) : toC (smulNat n x) = (n : ℂ) * toC x := by
  simp [toC, smulNat]; ring
lemma toC_ofNat (n : ℕ) : toC (ofNat n) = (n : ℂ) := by simp [toC, ofNat]

lemma toC_mul (x y : ZOHeegner7) : toC (mul x y) = toC x * toC y := by
  dsimp [toC, mul]
  push_cast
  have ho0 : omega3 ^ 2 + omega3 + 1 = 0 := by linear_combination omega3_sq
  have hb0 : beta7 ^ 2 + beta7 + 2 = 0 := by linear_combination beta7_sq
  linear_combination
    -((x.b : ℂ) * y.b + (x.b * y.d + x.d * y.b) * beta7 + (x.d : ℂ) * y.d * beta7 ^ 2) * ho0 -
    ((x.c : ℂ) * y.c + (x.c * y.d + x.d * y.c) * omega3 + (x.d : ℂ) * y.d * (-1 - omega3)) * hb0

lemma toC_conj (x : ZOHeegner7) : toC (conj x) = star (toC x) := by
  dsimp [toC, conj]
  simp only [map_add, map_mul, map_intCast, ← Complex.star_def, omega3_star, beta7_star]
  push_cast; ring

end ZOHeegner7

/-! ## 3. Sliced `CntBT` Tally Bridge for `S_7` / `A_7` -/

lemma tallySlicesList_eq {d S Q R N : ℕ} (f : Fin N → ℕ) (hSQR : S * (Q * R) = N)
    (ts : List (CntBT d)) (hlen : ts.length = S)
    (hslices : ∀ s : Fin S, tallySlice d f hSQR s = ts[s.1]'(hlen ▸ s.2))
    (res : CntBT d) (hsum : ts.foldl CntBT.add (CntBT.zero d) = res) :
    tallySlices d f hSQR = res := by
  unfold tallySlices
  have hfold : ∀ (l : List (Fin S)) (t0 : CntBT d),
      l.foldl (fun acc s => acc.add (tallySlice d f hSQR s)) t0 =
      (l.map fun s => ts[s.1]'(hlen ▸ s.2)).foldl CntBT.add t0 := by
    intro l t0
    induction l generalizing t0 with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.foldl_cons, List.map_cons, hslices a]
      exact ih _
  rw [hfold]
  have hmap : (List.finRange S).map (fun s : Fin S => ts[s.1]'(hlen ▸ s.2)) = ts := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp
  rw [hmap, hsum]

/-! ## 4. Computable Ring-Table Character Completeness (`Fin 5040`) -/

open scoped Classical in
theorem char_complete_of_ring_table7
    {R : Type} [DecidableEq R]
    (zR : R) (addR mulR : R → R → R) (conjR : R → R)
    (smulNatR : ℕ → R → R) (ofNatR : ℕ → R) (toC : R → ℂ)
    (htoC_zero : toC zR = 0)
    (htoC_add : ∀ x y, toC (addR x y) = toC x + toC y)
    (htoC_mul : ∀ x y, toC (mulR x y) = toC x * toC y)
    (htoC_conj : ∀ x, toC (conjR x) = star (toC x))
    (htoC_smulNat : ∀ n x, toC (smulNatR n x) = (n : ℂ) * toC x)
    (htoC_ofNat : ∀ n, toC (ofNatR n) = (n : ℂ))
    {H : Subgroup (Equiv.Perm (Fin 7))} {gA gB : Fin 5040}
    (hH_gen : H = Subgroup.closure ({perm7OfFin gA, perm7OfFin gB} : Set (Equiv.Perm (Fin 7))))
    {N k : ℕ} (hN_pos : 0 < N)
    (inH : Fin 5040 → Bool) (hmem : ∀ p : Fin 5040, perm7OfFin p ∈ H ↔ inH p = true)
    (elem : Fin N → Fin 5040) (pos : Fin 5040 → Fin N)
    (helem_in : ∀ a : Fin N, inH (elem a) = true)
    (hpos_elem : ∀ a : Fin N, pos (elem a) = a)
    (helem_pos : ∀ p : Fin 5040, inH p = true → elem (pos p) = p)
    (clN : Fin N → Fin k) (repN : Fin k → Fin N) (witN : Fin N → Fin N)
    (cSizeN : Fin k → ℕ) (pairCnt : Fin k → Fin k → Fin k → ℕ)
    (h_wit : ∀ a : Fin N, p7ConjFin (elem (witN a)) (elem a) = elem (repN (clN a)))
    (h_conjA : ∀ a : Fin N, clN (pos (p7ConjFin gA (elem a))) = clN a)
    (h_conjB : ∀ a : Fin N, clN (pos (p7ConjFin gB (elem a))) = clN a)
    (h_cSize : ∀ m : Fin k, (Finset.univ.filter fun a : Fin N => clN a = m).card = cSizeN m)
    (h_pairCnt : ∀ m c1 c2 : Fin k,
      (Finset.univ.filter fun a : Fin N =>
        clN a = c1 ∧ clN (pos (p7InvMulFin (elem a) (elem (repN m)))) = c2).card = pairCnt m c1 c2)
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
    ∃ i₀ : Fin k, ∀ A : Matrix (Fin 7) (Fin 7) ℂ,
      d_chi_H H ρ.character A =
        d_chi_H H (fun g => toC (tblR i₀ (clN (pos (finOfPerm7 g.1))))) A := by
  let e : Fin N ≃ H :=
    { toFun := fun a => ⟨perm7OfFin (elem a), (hmem (elem a)).mpr (helem_in a)⟩
      invFun := fun g => pos (finOfPerm7 g.1)
      left_inv := fun a => by dsimp; rw [finOfPerm7_perm7OfFin, hpos_elem]
      right_inv := fun g => by
        apply Subtype.ext; dsimp
        have hin : inH (finOfPerm7 g.1) = true := (hmem _).mp (by rw [perm7OfFin_finOfPerm7]; exact g.2)
        rw [helem_pos _ hin, perm7OfFin_finOfPerm7] }
  have hcardH : Fintype.card H = N := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let cl : H → Fin k := fun g => clN (pos (finOfPerm7 g.1))
  let rep : Fin k → H := fun m => e (repN m)
  have hcl_e : ∀ a : Fin N, cl (e a) = clN a := fun a => by
    dsimp [cl, e]; rw [finOfPerm7_perm7OfFin, hpos_elem]
  have hcl_one : cl 1 = clN (pos 0) := by
    dsimp [cl]; change clN (pos (finOfPerm7 1)) = _; rw [finOfPerm7_one]
  have h_conj : ∀ g : H, ∃ x : H, x * g * x⁻¹ = rep (cl g) := by
    intro g
    obtain ⟨a, rfl⟩ := e.surjective g
    refine ⟨e (witN a), ?_⟩
    apply Subtype.ext
    change perm7OfFin (elem (witN a)) * perm7OfFin (elem a) * (perm7OfFin (elem (witN a)))⁻¹ =
      perm7OfFin (elem (repN (cl (e a))))
    rw [hcl_e a]
    apply perm7Equiv.symm.injective
    change finOfPerm7 _ = finOfPerm7 _
    rw [finOfPerm7_conj, finOfPerm7_perm7OfFin, h_wit a]
  have h_cl_conj : ∀ x g : H, cl (x * g * x⁻¹) = cl g := by
    have hact : ∀ (x : Equiv.Perm (Fin 7)) (hx : x ∈ H) (g : H),
        cl ⟨x * g.1 * x⁻¹, H.mul_mem (H.mul_mem hx g.2) (H.inv_mem hx)⟩ = cl g := by
      intro x hx
      rw [hH_gen] at hx
      refine Subgroup.closure_induction
        (p := fun x hx' => ∀ g : H, cl ⟨x * g.1 * x⁻¹, H.mul_mem (H.mul_mem (hH_gen.symm ▸ hx') g.2) (H.inv_mem (hH_gen.symm ▸ hx'))⟩ = cl g)
        (mem := fun y hy g => by
          obtain ⟨a, rfl⟩ := e.surjective g
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl
          · change clN (pos (finOfPerm7 (perm7OfFin gA * perm7OfFin (elem a) * (perm7OfFin gA)⁻¹))) = cl (e a)
            rw [finOfPerm7_conj, h_conjA a, hcl_e a]
          · change clN (pos (finOfPerm7 (perm7OfFin gB * perm7OfFin (elem a) * (perm7OfFin gB)⁻¹))) = cl (e a)
            rw [finOfPerm7_conj, h_conjB a, hcl_e a])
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
          star (tbl i (clN (pos (p7InvMulFin (elem a) (elem (repN m)))))) := by
      refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
      rw [hcl_e a]
      apply congrArg (fun z => star (tbl i (clN a)) * star (tbl i z))
      change _ = clN (pos (finOfPerm7 ((perm7OfFin (elem a))⁻¹ * perm7OfFin (elem (repN m)))))
      rw [finOfPerm7_inv_mul]
    rw [hsum_e]
    have hpair_sum :
        ∑ a : Fin N, star (tbl i (clN a)) *
          star (tbl i (clN (pos (p7InvMulFin (elem a) (elem (repN m)))))) =
        ∑ c1 : Fin k, ∑ c2 : Fin k, (pairCnt m c1 c2 : ℂ) * (star (tbl i c1) * star (tbl i c2)) := by
      let f : Fin N → Fin k × Fin k := fun a =>
        (clN a, clN (pos (p7InvMulFin (elem a) (elem (repN m)))))
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
      have hfilt : (Finset.univ.filter fun a : Fin N => f a = (c1, c2)) =
          Finset.univ.filter fun a : Fin N =>
            clN a = c1 ∧ clN (pos (p7InvMulFin (elem a) (elem (repN m)))) = c2 := by
        ext a; simp [f, Prod.ext_iff]
      rw [hfilt]
      calc ∑ a ∈ Finset.univ.filter (fun a : Fin N =>
              clN a = c1 ∧ clN (pos (p7InvMulFin (elem a) (elem (repN m)))) = c2),
              star (tbl i (clN a)) * star (tbl i (clN (pos (p7InvMulFin (elem a) (elem (repN m))))))
          = ∑ _a ∈ Finset.univ.filter (fun a : Fin N =>
              clN a = c1 ∧ clN (pos (p7InvMulFin (elem a) (elem (repN m)))) = c2),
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

/-! ## 5. Universal `Fin 7` Dominance Combinators -/

lemma d_chi_H_congr_subgroup7 {H₁ H₂ : Subgroup (Equiv.Perm (Fin 7))} (hH : H₁ = H₂)
    {χ₁ : H₁ → ℂ} {χ₂ : H₂ → ℂ}
    (hχ : ∀ g : H₁, χ₁ g = χ₂ ⟨g.1, hH ▸ g.2⟩) (A : Matrix (Fin 7) (Fin 7) ℂ) :
    d_chi_H H₁ χ₁ A = d_chi_H H₂ χ₂ A := by
  subst hH
  classical
  unfold d_chi_H
  rw [hχ 1]
  congr 1
  refine Finset.sum_congr rfl fun g _ => by rw [hχ g]

lemma dominance_of_eq_char_H7 {H : Subgroup (Equiv.Perm (Fin 7))}
    {χ₁ χ₂ : H → ℂ} (hχ : ∀ g : H, χ₁ g = χ₂ g)
    {A : Matrix (Fin 7) (Fin 7) ℂ}
    (hdom : (d_chi_H H χ₁ A).re ≤ A.permanent.re) :
    (d_chi_H H χ₂ A).re ≤ A.permanent.re := by
  have heq : χ₁ = χ₂ := funext hχ
  rwa [← heq]

private lemma posSemidef_transpose7 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    Aᵀ.PosSemidef := by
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

theorem dominance_of_star_char7 {H : Subgroup (Equiv.Perm (Fin 7))}
    (χ : H → ℂ)
    (hdom : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef → (d_chi_H H χ B).re ≤ B.permanent.re)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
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
  exact hdom Aᵀ (posSemidef_transpose7 hA)

theorem dominance_of_conj_char7 {H₁ H₂ : Subgroup (Equiv.Perm (Fin 7))}
    (π : Equiv.Perm (Fin 7)) (hconj : conjSubgroup π H₁ = H₂)
    (χ₁ : H₁ → ℂ) (χ₂ : H₂ → ℂ)
    (hχ : ∀ g : H₁, χ₂ ⟨π * g.1 * π⁻¹, hconj ▸ ⟨g.1, g.2, rfl⟩⟩ = χ₁ g)
    (hdom : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef → (d_chi_H H₁ χ₁ B).re ≤ B.permanent.re)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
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

noncomputable def normChar5040 (H : Subgroup (Equiv.Perm (Fin 7))) (χ : H → ℂ) (k : Fin 5040) : ℂ :=
  open Classical in
  if h : perm7OfFin k ∈ H then (χ 1)⁻¹ * χ ⟨perm7OfFin k, h⟩ else 0

lemma d_chi_H_eq_sum_normChar5040 (H : Subgroup (Equiv.Perm (Fin 7))) (χ : H → ℂ)
    (A : Matrix (Fin 7) (Fin 7) ℂ) :
    d_chi_H H χ A = ∑ k : Fin 5040, normChar5040 H χ k * permProd A (perm7OfFin k) := by
  classical
  unfold d_chi_H normChar5040
  rw [Finset.mul_sum]
  symm
  rw [Fintype.sum_equiv perm7Equiv
    (fun k : Fin 5040 => (if h : perm7OfFin k ∈ H then (χ 1)⁻¹ * χ ⟨perm7OfFin k, h⟩ else 0) * permProd A (perm7OfFin k))
    (fun σ => (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ) (fun _ => rfl)]
  have hs :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 7) => σ ∈ H),
        (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ =
      ∑ σ : H, (if h : σ.1 ∈ H then (χ 1)⁻¹ * χ ⟨σ.1, h⟩ else 0) * permProd A σ.1 :=
    Finset.sum_subtype _ (fun _ => by simp) _
  rw [Finset.sum_filter] at hs
  have hrhs : ∑ σ : Equiv.Perm (Fin 7),
      (if σ ∈ H then (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ else 0) =
      ∑ σ : Equiv.Perm (Fin 7),
        (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ :=
    Finset.sum_congr rfl fun σ _ => by by_cases h : σ ∈ H <;> simp [h]
  rw [hrhs] at hs
  rw [hs]
  refine Finset.sum_congr rfl fun σ _ => by simp only [dif_pos σ.2]; ring

theorem dominance_of_downward_2_7 {H G : Subgroup (Equiv.Perm (Fin 7))}
    (χ : H → ℂ) (φ₁ φ₂ : G → ℂ)
    (h1 : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef → (d_chi_H G φ₁ B).re ≤ B.permanent.re)
    (h2 : ∀ B : Matrix (Fin 7) (Fin 7) ℂ, B.PosSemidef → (d_chi_H G φ₂ B).re ≤ B.permanent.re)
    (hmatch : ∀ k : Fin 5040,
      (2 : ℂ) * normChar5040 H χ k = normChar5040 G φ₁ k + normChar5040 G φ₂ k)
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H χ A).re ≤ A.permanent.re := by
  have heq : (2 : ℂ) * d_chi_H H χ A = d_chi_H G φ₁ A + d_chi_H G φ₂ A := by
    rw [d_chi_H_eq_sum_normChar5040, Finset.mul_sum]
    calc ∑ k : Fin 5040, (2 : ℂ) * (normChar5040 H χ k * permProd A (perm7OfFin k))
        = ∑ k : Fin 5040, ((2 : ℂ) * normChar5040 H χ k) * permProd A (perm7OfFin k) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k : Fin 5040, (normChar5040 G φ₁ k + normChar5040 G φ₂ k) * permProd A (perm7OfFin k) :=
          Finset.sum_congr rfl fun k _ => by rw [hmatch k]
      _ = (∑ k : Fin 5040, normChar5040 G φ₁ k * permProd A (perm7OfFin k)) +
          (∑ k : Fin 5040, normChar5040 G φ₂ k * permProd A (perm7OfFin k)) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
      _ = d_chi_H G φ₁ A + d_chi_H G φ₂ A := by
          rw [← d_chi_H_eq_sum_normChar5040, ← d_chi_H_eq_sum_normChar5040]
  have hre := congrArg Complex.re heq
  have h2re : ((2 : ℂ) * d_chi_H H χ A).re = 2 * (d_chi_H H χ A).re := by
    have : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.re_ofReal_mul]
  rw [h2re, Complex.add_re] at hre
  have hb1 := h1 A hA
  have hb2 := h2 A hA
  linarith

/-! ## 6. Algebraic Character Completeness for `canonC7` and `canonD7` -/

lemma t7_pow_zero_apply (k : ℕ) : (t7 ^ k) 0 = ⟨k % 7, Nat.mod_lt _ (by decide)⟩ := by
  have ht7 : t7 ^ 7 = 1 := by decide
  have hmod : t7 ^ k = t7 ^ (k % 7) := by
    conv_lhs => rw [← Nat.div_add_mod k 7, pow_add, pow_mul, ht7, one_pow, one_mul]
  rw [hmod]
  have hall : ∀ r : Fin 7, (t7 ^ r.1) 0 = r := by decide
  exact hall ⟨k % 7, Nat.mod_lt k (by decide)⟩

lemma mem_canonC7_iff_pow (g : Equiv.Perm (Fin 7)) :
    g ∈ canonC7 ↔ ∃ k : Fin 7, g = t7 ^ k.1 := by
  constructor
  · intro hg
    rw [canonC7] at hg
    refine Subgroup.closure_induction
      (p := fun y _ => ∃ k : Fin 7, y = t7 ^ k.1)
      (mem := fun y hy => by simp only [Set.mem_singleton_iff] at hy; exact ⟨1, by simp [hy]⟩)
      (one := ⟨0, by simp⟩)
      (mul := fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => by
        refine ⟨⟨(a.1 + b.1) % 7, Nat.mod_lt _ (by decide)⟩, ?_⟩
        have ht7 : t7 ^ 7 = 1 := by decide
        rw [ha, hb, ← pow_add]
        conv_lhs => rw [← Nat.div_add_mod (a.1 + b.1) 7, pow_add, pow_mul, ht7, one_pow, one_mul])
      (inv := fun y _ ⟨a, ha⟩ => by
        refine ⟨⟨(7 - a.1) % 7, Nat.mod_lt _ (by decide)⟩, ?_⟩
        rw [ha, inv_eq_iff_mul_eq_one, ← pow_add]
        have ht7 : t7 ^ 7 = 1 := by decide
        have hsum : a.1 + (7 - a.1) % 7 = 7 * ((a.1 + (7 - a.1) % 7) / 7) := by omega
        rw [hsum, pow_mul, ht7, one_pow])
      hg
  · rintro ⟨k, rfl⟩
    exact canonC7.pow_mem (Subgroup.subset_closure (by simp)) k.1

private lemma canonC7_comm (g h : canonC7) : g * h = h * g := by
  apply Subtype.ext
  rcases (mem_canonC7_iff_pow g.1).mp g.2 with ⟨a, ha⟩
  rcases (mem_canonC7_iff_pow h.1).mp h.2 with ⟨b, hb⟩
  change g.1 * h.1 = h.1 * g.1
  rw [ha, hb, ← pow_add, ← pow_add, add_comm]

private lemma real_eq_one_of_pow_seven_eq_one {x : ℝ} (hx : 0 ≤ x) (h7 : x ^ 7 = 1) : x = 1 := by
  have hfac : (x - 1) * (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) = 0 := by
    linear_combination h7
  have hpos : 0 < x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by positivity
  linarith [(mul_eq_zero.mp hfac).resolve_right hpos.ne']

theorem char_complete_canonC7
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC7 V) [Representation.IsIrreducible ρ] :
    ∃ χ : canonC7 →* ℂ, (∀ g : canonC7, star (χ g) = χ g⁻¹) ∧
      ∀ A : Matrix (Fin 7) (Fin 7) ℂ, d_chi_H canonC7 ρ.character A = d_chi_H canonC7 χ A := by
  have hscalar : ∀ g : canonC7, ∃ μ : ℂ, ρ g = μ • LinearMap.id := by
    intro g
    let Tg : Representation.IntertwiningMap ρ ρ :=
      { toLinearMap := ρ g
        isIntertwining' := fun h => by
          ext v
          simp only [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, canonC7_comm h g] }
    have hbij :=
      Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)
    obtain ⟨μ, hμ⟩ := hbij.surjective Tg
    refine ⟨μ, ?_⟩
    have hlin := congr_arg Representation.IntertwiningMap.toLinearMap hμ
    have hone : (1 : Representation.IntertwiningMap ρ ρ).toLinearMap = LinearMap.id := rfl
    simpa [Tg, Representation.IntertwiningMap.algebraMap_apply, hone] using hlin.symm
  choose χ hχ using hscalar
  have hdim_pos : 0 < Module.finrank ℂ V :=
    finrank_pos_of_isIrreducible (ρ := ρ)
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hdim_pos
  obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
  have hχ_one : χ 1 = 1 := by
    have h1 := LinearMap.ext_iff.mp (hχ 1) v0
    rw [map_one] at h1
    change v0 = (χ 1) • v0 at h1
    have : (1 - χ 1) • v0 = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv0)).symm
  have hχ_mul : ∀ g h : canonC7, χ (g * h) = χ g * χ h := by
    intro g h
    have hv : (ρ (g * h)) v0 = (χ (g * h)) • v0 := by rw [hχ (g * h)]; rfl
    have hv2 : (ρ (g * h)) v0 = (χ g * χ h) • v0 := by
      rw [map_mul, Module.End.mul_apply, hχ h, hχ g]
      simp [smul_smul, mul_comm]
    have hsub : (χ (g * h) - χ g * χ h) • v0 = 0 := by rw [sub_smul, ← hv, hv2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv0)
  let χHom : canonC7 →* ℂ :=
    { toFun := χ, map_one' := hχ_one, map_mul' := hχ_mul }
  have hpow7 : ∀ g : canonC7, g ^ 7 = 1 := by
    intro g
    apply Subtype.ext
    rcases (mem_canonC7_iff_pow g.1).mp g.2 with ⟨k, hk⟩
    change g.1 ^ 7 = 1
    have ht7 : t7 ^ 7 = 1 := by decide
    rw [hk, ← pow_mul, mul_comm k.1 7, pow_mul, ht7, one_pow]
  have hstar : ∀ g : canonC7, star (χHom g) = χHom g⁻¹ := by
    intro g
    have h7 : χHom g ^ 7 = 1 := by rw [← map_pow, hpow7 g, map_one]
    have hnorm : ‖χHom g‖ = 1 :=
      real_eq_one_of_pow_seven_eq_one (norm_nonneg _) (by rw [← norm_pow, h7, norm_one])
    have hns : Complex.normSq (χHom g) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    have hmul : χHom g * star (χHom g) = 1 := by
      change χHom g * starRingEnd ℂ (χHom g) = 1
      rw [Complex.mul_conj, hns, Complex.ofReal_one]
    have hinv : χHom g * χHom g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact mul_left_cancel₀ (fun h => by rw [h, zero_mul] at hinv; exact one_ne_zero hinv.symm)
      (hmul.trans hinv.symm)
  let d : ℂ := (Module.finrank ℂ V : ℂ)
  have hd_ne : d ≠ 0 := Nat.cast_ne_zero.mpr hdim_pos.ne'
  have hchar : ∀ g : canonC7, ρ.character g = d * χHom g := by
    intro g
    simp only [Representation.character, hχ g, map_smul, LinearMap.trace_id, smul_eq_mul, d]
    exact mul_comm _ _
  exact ⟨χHom, hstar, fun A => d_chi_H_eq_of_scaled_char canonC7 hd_ne hchar A⟩

private lemma t7_mem_canonD7 : t7 ∈ canonD7 := Subgroup.subset_closure (by simp)
private lemma m_neg7_mem_canonD7 : m_neg7 ∈ canonD7 := Subgroup.subset_closure (by simp)
lemma canonC7_le_canonD7 : canonC7 ≤ canonD7 := by
  rw [canonC7, Subgroup.closure_le]
  intro x hx; simp only [Set.mem_singleton_iff] at hx; rw [hx]; exact t7_mem_canonD7

lemma mem_canonD7_cases (g : Equiv.Perm (Fin 7)) (hg : g ∈ canonD7) :
    (∃ k : Fin 7, g = t7 ^ k.1) ∨ (∃ k : Fin 7, g = t7 ^ k.1 * m_neg7) := by
  have ht7 : t7 ^ 7 = 1 := by decide
  have hm2 : m_neg7 * m_neg7 = 1 := by decide
  have hm_t : ∀ a : ℕ, m_neg7 * t7 ^ a = t7 ^ (7 - a % 7) * m_neg7 := by
    intro a
    have h1 : m_neg7 * t7 = t7 ^ 6 * m_neg7 := by decide
    have hm_pow : ∀ b : ℕ, m_neg7 * t7 ^ b = t7 ^ (6 * b) * m_neg7 := fun b => by
      induction b with
      | zero => simp
      | succ b ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h1, ← mul_assoc, ← pow_add,
          show 6 * b + 6 = 6 * (b + 1) by ring]
    have hmod : t7 ^ a = t7 ^ (a % 7) := by
      conv_lhs => rw [← Nat.div_add_mod a 7, pow_add, pow_mul, ht7, one_pow, one_mul]
    rw [hmod, hm_pow]
    congr 1
    have h7b : 6 * (a % 7) + (a % 7) = 7 * (a % 7) := by ring
    have heq : t7 ^ (6 * (a % 7)) * t7 ^ (a % 7) = t7 ^ (7 - a % 7) * t7 ^ (a % 7) := by
      rw [← pow_add, ← pow_add, h7b, show 7 - a % 7 + a % 7 = 7 from by omega, pow_mul, ht7, one_pow]
    exact mul_right_cancel heq
  rw [canonD7] at hg
  refine Subgroup.closure_induction
    (p := fun y _ => (∃ k : Fin 7, y = t7 ^ k.1) ∨ (∃ k : Fin 7, y = t7 ^ k.1 * m_neg7))
    (mem := fun y hy => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact Or.inl ⟨1, by simp⟩
      · exact Or.inr ⟨0, by simp⟩)
    (one := Or.inl ⟨0, by simp⟩)
    (mul := fun x y _ _ ihx ihy => by
      rcases ihx with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases ihy with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · refine Or.inl ⟨⟨(a.1 + b.1) % 7, Nat.mod_lt _ (by decide)⟩, ?_⟩
        rw [← pow_add]; dsimp only
        conv_lhs => rw [← Nat.div_add_mod (a.1 + b.1) 7, pow_add, pow_mul, ht7, one_pow, one_mul]
      · refine Or.inr ⟨⟨(a.1 + b.1) % 7, Nat.mod_lt _ (by decide)⟩, ?_⟩
        rw [← mul_assoc, ← pow_add]; dsimp only
        conv_lhs => rw [← Nat.div_add_mod (a.1 + b.1) 7, pow_add, pow_mul, ht7, one_pow, one_mul]
      · rw [mul_assoc, hm_t b.1, ← mul_assoc, ← pow_add]
        refine Or.inr ⟨⟨(a.1 + (7 - b.1 % 7)) % 7, Nat.mod_lt _ (by decide)⟩, ?_⟩
        dsimp only
        conv_lhs => rw [← Nat.div_add_mod (a.1 + (7 - b.1 % 7)) 7, pow_add, pow_mul, ht7, one_pow, one_mul]
      · rw [mul_assoc, ← mul_assoc m_neg7 (t7 ^ b.1) m_neg7, hm_t b.1, mul_assoc (t7 ^ (7 - b.1 % 7)),
          hm2, mul_one, ← pow_add]
        refine Or.inl ⟨⟨(a.1 + (7 - b.1 % 7)) % 7, Nat.mod_lt _ (by decide)⟩, ?_⟩
        dsimp only
        conv_lhs => rw [← Nat.div_add_mod (a.1 + (7 - b.1 % 7)) 7, pow_add, pow_mul, ht7, one_pow, one_mul])
    (inv := fun x _ ihx => by
      rcases ihx with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · refine Or.inl ⟨⟨(7 - a.1) % 7, Nat.mod_lt _ (by decide)⟩, ?_⟩
        rw [inv_eq_iff_mul_eq_one, ← pow_add]
        have hsum : a.1 + (7 - a.1) % 7 = 7 * ((a.1 + (7 - a.1) % 7) / 7) := by omega
        rw [hsum, pow_mul, ht7, one_pow]
      · refine Or.inr ⟨a, ?_⟩
        rw [inv_eq_iff_mul_eq_one, mul_assoc, ← mul_assoc m_neg7, hm_t a.1, mul_assoc, hm2, mul_one,
          ← pow_add, show a.1 % 7 = a.1 from Nat.mod_eq_of_lt a.2, show a.1 + (7 - a.1) = 7 by omega, ht7])
    hg

open scoped Classical in
theorem char_complete_canonD7
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonD7 V) [Representation.IsIrreducible ρ] :
    (∀ A : Matrix (Fin 7) (Fin 7) ℂ,
      d_chi_H canonD7 ρ.character A = d_chi_H canonD7 (fun _ => (1 : ℂ)) A) ∨
    (∀ A : Matrix (Fin 7) (Fin 7) ℂ,
      d_chi_H canonD7 ρ.character A =
        d_chi_H canonD7 (fun g => (Equiv.Perm.sign g.1 : ℂ)) A) ∨
    (∃ ψ : canonC7 →* ℂ, (∀ g : canonC7, star (ψ g) = ψ g⁻¹) ∧
      ∀ A : Matrix (Fin 7) (Fin 7) ℂ,
        d_chi_H canonD7 ρ.character A =
          (1 / 2 : ℂ) * (d_chi_H canonC7 ψ A + d_chi_H canonC7 (fun g => star (ψ g)) A)) := by
  let tD : canonD7 := ⟨t7, t7_mem_canonD7⟩
  let mD : canonD7 := ⟨m_neg7, m_neg7_mem_canonD7⟩
  have hmD_sq : mD * mD = 1 := Subtype.ext (by decide : m_neg7 * m_neg7 = 1)
  have htD_pow7 : tD ^ 7 = 1 := Subtype.ext (by decide : t7 ^ 7 = 1)
  let T : V →ₗ[ℂ] V := ρ tD
  let S : V →ₗ[ℂ] V := ρ mD
  have hS_sq : S ∘ₗ S = LinearMap.id := by
    ext x
    change S (S x) = x
    rw [← Module.End.mul_apply, ← map_mul, hmD_sq, map_one]; rfl
  have hTS : T ∘ₗ S = S ∘ₗ (ρ tD⁻¹) := by
    ext x
    change T (S x) = S ((ρ tD⁻¹) x)
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    have hconj' : tD * mD = mD * tD⁻¹ := Subtype.ext (by decide : t7 * m_neg7 = m_neg7 * t7⁻¹)
    rw [hconj']
  have hdim_pos : 0 < Module.finrank ℂ V :=
    finrank_pos_of_isIrreducible (ρ := ρ)
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hdim_pos
  obtain ⟨μ, hμ_ev⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v, hv_ev⟩ := hμ_ev.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv_ev.right
  have hTv : T v = μ • v := hv_ev.apply_eq_smul
  have hTinv_v : (ρ tD⁻¹) v = μ⁻¹ • v := by
    have h2 : (ρ tD⁻¹) (T v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [hTv, map_smul] at h2
    have hμ0 : μ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hTv
      have h2' : (ρ tD⁻¹) (T v) = v := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [hTv, map_zero] at h2'
      exact hv_ne h2'.symm
    have := congrArg (μ⁻¹ • ·) h2
    simpa [smul_smul, inv_mul_cancel₀ hμ0] using this
  have hμ7 : μ ^ 7 = 1 := by
    have hT7 : (T ^ 7) v = v := by
      have : T ^ 7 = ρ (tD ^ 7) := (map_pow ρ tD 7).symm
      rw [this, htD_pow7, map_one]; rfl
    have hpow : ∀ n : ℕ, (T ^ n) v = (μ ^ n) • v := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hTv, smul_smul, mul_comm (μ ^ n) μ, ← pow_succ']
    rw [hpow 7] at hT7
    have hsub : (μ ^ 7 - 1) • v = 0 := by rw [sub_smul, one_smul, hT7, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
  have hμ_star : star μ = μ⁻¹ := by
    have hnorm : ‖μ‖ = 1 :=
      real_eq_one_of_pow_seven_eq_one (norm_nonneg _) (by rw [← norm_pow, hμ7, norm_one])
    have hns : Complex.normSq μ = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    have hmul : μ * star μ = 1 := by
      change μ * starRingEnd ℂ μ = 1
      rw [Complex.mul_conj, hns, Complex.ofReal_one]
    have hinv : μ * μ⁻¹ = 1 := mul_inv_cancel₀ (fun h0 => by rw [h0, zero_pow (by decide)] at hμ7; exact one_ne_zero hμ7.symm)
    exact mul_left_cancel₀ (fun h0 => by rw [h0, zero_mul] at hinv; exact one_ne_zero hinv.symm) (hmul.trans hinv.symm)
  have hTSv : T (S v) = μ⁻¹ • (S v) := by
    have := congrArg (fun f : V →ₗ[ℂ] V => f v) hTS
    dsimp [LinearMap.comp_apply] at this
    rw [this, hTinv_v, map_smul]
  have hSSv : S (S v) = v := by
    have := congrArg (fun f : V →ₗ[ℂ] V => f v) hS_sq
    simpa [LinearMap.comp_apply] using this
  let W : Submodule ℂ V := Submodule.span ℂ {v, S v}
  have hW_mem : ∀ g : canonD7, ∀ w ∈ W, ρ g w ∈ W := by
    have hgen : ∀ (x : Equiv.Perm (Fin 7)) (hx : x ∈ canonD7), ∀ w ∈ W, ρ ⟨x, hx⟩ w ∈ W := by
      intro x hx
      rw [canonD7] at hx
      refine Subgroup.closure_induction
        (p := fun y hy => ∀ w ∈ W, ρ ⟨y, hy⟩ w ∈ W)
        (mem := fun y hy w hw => by
          rw [Submodule.mem_span_pair] at hw
          rcases hw with ⟨a, b, rfl⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl
          · have : ρ ⟨t7, t7_mem_canonD7⟩ (a • v + b • S v) = (a * μ) • v + (b * μ⁻¹) • S v := by
              change T (a • v + b • S v) = _
              rw [map_add, map_smul, map_smul, hTv, hTSv, smul_smul, smul_smul]
            rw [this]; exact Submodule.mem_span_pair.mpr ⟨a * μ, b * μ⁻¹, rfl⟩
          · have : ρ ⟨m_neg7, m_neg7_mem_canonD7⟩ (a • v + b • S v) = b • v + a • S v := by
              change S (a • v + b • S v) = _
              rw [map_add, map_smul, map_smul, hSSv, add_comm]
            rw [this]; exact Submodule.mem_span_pair.mpr ⟨b, a, rfl⟩)
        (one := fun w hw => by rw [show (⟨1, canonD7.one_mem⟩ : canonD7) = 1 from rfl, map_one]; exact hw)
        (mul := fun x y hx hy ihx ihy w hw => by
          have : (⟨x * y, canonD7.mul_mem hx hy⟩ : canonD7) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
          rw [this, map_mul, Module.End.mul_apply]; exact ihx _ (ihy w hw))
        (inv := fun x hx ihx w hw => by
          have hord : ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
            refine ⟨orderOf (⟨x, hx⟩ : canonD7), orderOf_pos _,
              congrArg Subtype.val (pow_orderOf_eq_one (⟨x, hx⟩ : canonD7))⟩
          rcases hord with ⟨n, hn, hxn⟩
          have hpow_in : ∀ m : ℕ, (ρ ⟨x ^ m, canonD7.pow_mem hx m⟩) w ∈ W := fun m => by
            induction m with
            | zero => rw [show (⟨x ^ 0, canonD7.pow_mem hx 0⟩ : canonD7) = 1 from Subtype.ext (pow_zero x), map_one]; exact hw
            | succ m ihm =>
              have heq : (⟨x ^ (m + 1), canonD7.pow_mem hx (m + 1)⟩ : canonD7) =
                  ⟨x, hx⟩ * ⟨x ^ m, canonD7.pow_mem hx m⟩ := Subtype.ext (pow_succ' x m)
              rw [heq, map_mul, Module.End.mul_apply]; exact ihx _ ihm
          have hinv_eq : x⁻¹ = x ^ (n - 1) := by
            rw [inv_eq_iff_mul_eq_one, ← pow_succ', show n - 1 + 1 = n by omega, hxn]
          have : (⟨x⁻¹, canonD7.inv_mem hx⟩ : canonD7) = ⟨x ^ (n - 1), canonD7.pow_mem hx (n - 1)⟩ :=
            Subtype.ext hinv_eq
          rw [this]; exact hpow_in (n - 1))
        hx
    intro g w hw; exact hgen g.1 g.2 w hw
  have hW_top : W = ⊤ := by
    let Winv : Representation.invtSubmodule ρ := ⟨W, (Representation.mem_invtSubmodule ρ).mpr hW_mem⟩
    have hsimp : IsSimpleModule (MonoidAlgebra ℂ canonD7) ρ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp inferInstance
    rcases IsSimpleOrder.eq_bot_or_eq_top (Representation.mapSubmodule ρ Winv) with hbot | htop
    · exfalso
      have hv_in : v ∈ W := Submodule.subset_span (by simp)
      have hWinv_bot : Winv = ⊥ := (Representation.mapSubmodule ρ).injective (hbot.trans (map_bot _).symm)
      have hv_bot : v ∈ (⊥ : Submodule ℂ V) := by
        have hW_bot : W = ⊥ := congrArg (fun p : Representation.invtSubmodule ρ => (p : Submodule ℂ V)) hWinv_bot
        rwa [← hW_bot]
      exact hv_ne ((Submodule.mem_bot ℂ).mp hv_bot)
    · have hWinv_top : Winv = ⊤ := (Representation.mapSubmodule ρ).injective (htop.trans (map_top _).symm)
      exact congrArg (fun p : Representation.invtSubmodule ρ => (p : Submodule ℂ V)) hWinv_top
  by_cases hμ1 : μ = 1
  · have hT_id : T = LinearMap.id := by
      ext x
      have hxW : x ∈ W := by rw [hW_top]; trivial
      rw [Submodule.mem_span_pair] at hxW
      rcases hxW with ⟨a, b, rfl⟩
      rw [map_add, map_smul, map_smul, hTv, hTSv, hμ1, inv_one, one_smul, one_smul, LinearMap.id_apply]
    have hS_comm : ∀ g : canonD7, ρ g ∘ₗ S = S ∘ₗ ρ g := by
      intro g
      rcases mem_canonD7_cases g.1 g.2 with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hg_pow : g = tD ^ k.1 := Subtype.ext hk
        have hρ_id : ρ g = LinearMap.id := by
          rw [hg_pow, map_pow]; change T ^ k.1 = 1
          rw [hT_id, show (LinearMap.id : V →ₗ[ℂ] V) = 1 from rfl, one_pow]
        rw [hρ_id, LinearMap.id_comp, LinearMap.comp_id]
      · have hg_pow : g = tD ^ k.1 * mD := Subtype.ext hk
        have hρ_S : ρ g = S := by
          rw [hg_pow, map_mul, map_pow]; change T ^ k.1 * S = S
          rw [hT_id, show (LinearMap.id : V →ₗ[ℂ] V) = 1 from rfl, one_pow, one_mul]
        rw [hρ_S]
    let TS_int : Representation.IntertwiningMap ρ ρ :=
      { toLinearMap := S, isIntertwining' := fun g => (hS_comm g).symm }
    have hbij :=
      Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)
    obtain ⟨ε, hε⟩ := hbij.surjective TS_int
    have hS_eq : S = ε • LinearMap.id := by
      have hlin := congr_arg Representation.IntertwiningMap.toLinearMap hε
      have hone : (1 : Representation.IntertwiningMap ρ ρ).toLinearMap = LinearMap.id := rfl
      simpa [TS_int, Representation.IntertwiningMap.algebraMap_apply, hone] using hlin.symm
    have hε_sq : ε = 1 ∨ ε = -1 := by
      have hv1 := congrArg (fun f : V →ₗ[ℂ] V => f v) hS_sq
      have hv2 : (S ∘ₗ S) v = (ε * ε) • v := by simp [hS_eq, smul_smul]
      rw [hv2, LinearMap.id_apply] at hv1
      have hsub : (ε * ε - 1) • v = 0 := by rw [sub_smul, one_smul, hv1, sub_self]
      have h0 := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
      have hfac : (ε - 1) * (ε + 1) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    let d : ℂ := (Module.finrank ℂ V : ℂ)
    have hd_ne : d ≠ 0 := Nat.cast_ne_zero.mpr hdim_pos.ne'
    have hρ_g : ∀ g : canonD7, ρ g = (if Equiv.Perm.sign g.1 = 1 then (1 : ℂ) else ε) • LinearMap.id := by
      intro g
      rcases mem_canonD7_cases g.1 g.2 with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hg_pow : g = tD ^ k.1 := Subtype.ext hk
        have hsgn : Equiv.Perm.sign g.1 = 1 := by
          have ht7_sgn : Equiv.Perm.sign t7 = 1 := by decide
          rw [hk, map_pow, ht7_sgn, one_pow]
        rw [if_pos hsgn, one_smul, hg_pow, map_pow]; change T ^ k.1 = 1
        rw [hT_id, show (LinearMap.id : V →ₗ[ℂ] V) = 1 from rfl, one_pow]
      · have hg_pow : g = tD ^ k.1 * mD := Subtype.ext hk
        have hsgn : Equiv.Perm.sign g.1 ≠ 1 := by
          have ht7_sgn : Equiv.Perm.sign t7 = 1 := by decide
          have hm_sgn : Equiv.Perm.sign m_neg7 = -1 := by decide
          rw [hk, map_mul, map_pow, ht7_sgn, one_pow, one_mul, hm_sgn]; decide
        rw [if_neg hsgn, hg_pow, map_mul, map_pow]; change T ^ k.1 * S = _
        rw [hT_id, show (LinearMap.id : V →ₗ[ℂ] V) = 1 from rfl, one_pow, one_mul, hS_eq]; rfl
    rcases hε_sq with rfl | rfl
    · left; intro A
      refine d_chi_H_eq_of_scaled_char canonD7 hd_ne (fun g => ?_) A
      simp only [Representation.character, hρ_g g, ite_self, map_smul, LinearMap.trace_id,
        smul_eq_mul, one_mul, mul_one, d]
    · right; left; intro A
      refine d_chi_H_eq_of_scaled_char canonD7 hd_ne (fun g => ?_) A
      have hsg : (if Equiv.Perm.sign g.1 = 1 then (1 : ℂ) else -1) = (Equiv.Perm.sign g.1 : ℂ) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign g.1) with h | h <;> simp [h]
      simp only [Representation.character, hρ_g g, hsg, map_smul, LinearMap.trace_id,
        smul_eq_mul, d]
      exact mul_comm _ _
  · right; right
    have hμ_ne_inv : μ ≠ μ⁻¹ := by
      intro h
      have hμ0 : μ ≠ 0 := fun h0 => by rw [h0, zero_pow (by decide)] at hμ7; exact one_ne_zero hμ7.symm
      have h2 : μ ^ 2 = 1 := by calc
        μ ^ 2 = μ * μ := pow_two μ
        _ = μ * μ⁻¹ := by rw [← h]
        _ = 1 := mul_inv_cancel₀ hμ0
      have h1 : μ = (μ ^ 2) ^ 3 * μ := by rw [h2, one_pow, one_mul]
      rw [← pow_mul, ← pow_succ, show 2 * 3 + 1 = 7 by rfl, hμ7] at h1
      exact hμ1 h1
    have hli : LinearIndependent ℂ ![v, S v] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc0 : c 0 • v + c 1 • S v = 0 := by simpa [Fin.sum_univ_two] using hc
      have hcT := congrArg T hc0
      rw [map_add, map_smul, map_smul, hTv, hTSv, map_zero, smul_smul, smul_smul] at hcT
      have hsub : ((c 0 * μ) • v + (c 1 * μ⁻¹) • S v) - μ⁻¹ • (c 0 • v + c 1 • S v) = 0 := by
        rw [hcT, hc0, smul_zero, sub_zero]
      have hcomb : (c 0 * (μ - μ⁻¹)) • v = 0 := by
        calc (c 0 * (μ - μ⁻¹)) • v
            = (c 0 * μ) • v - (μ⁻¹ * c 0) • v := by
              rw [mul_sub, sub_smul, ← smul_smul, ← smul_smul, smul_smul, smul_smul, mul_comm μ⁻¹ (c 0)]
          _ = ((c 0 * μ) • v + (c 1 * μ⁻¹) • S v) - μ⁻¹ • (c 0 • v + c 1 • S v) := by
              rw [smul_add, smul_smul, smul_smul, mul_comm μ⁻¹ (c 1)]; abel
          _ = 0 := hsub
      have h0_eq : c 0 = 0 := by
        have hm0 : c 0 * (μ - μ⁻¹) = 0 := (smul_eq_zero.mp hcomb).resolve_right hv_ne
        exact (mul_eq_zero.mp hm0).resolve_right (sub_ne_zero.mpr hμ_ne_inv)
      have h1_eq : c 1 = 0 := by
        rw [h0_eq, zero_smul, zero_add] at hc0
        have hSv_ne : S v ≠ 0 := fun h => hv_ne (by rw [← hSSv, h, map_zero])
        exact (smul_eq_zero.mp hc0).resolve_right hSv_ne
      intro i; fin_cases i <;> [exact h0_eq; exact h1_eq]
    have hspan : ⊤ ≤ Submodule.span ℂ (Set.range ![v, S v]) := by
      have hr : Set.range ![v, S v] = {v, S v} := by
        ext x
        simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        tauto
      rw [hr]; exact hW_top.ge
    let B : Module.Basis (Fin 2) ℂ V := Module.Basis.mk hli hspan
    have hB0 : B 0 = v := by simp [B]
    have hB1 : B 1 = S v := by simp [B]
    have hpow_T : ∀ (m : ℕ) (u : V) (l : ℂ), T u = l • u → (T ^ m) u = (l ^ m) • u := by
      intro m u l hu
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hu, smul_smul, ← pow_succ]
    have hT_pow_char : ∀ k : ℕ, ρ.character ⟨t7 ^ k, canonD7.pow_mem t7_mem_canonD7 k⟩ = μ ^ k + (μ⁻¹) ^ k := by
      intro k
      have hk_pow : (⟨t7 ^ k, canonD7.pow_mem t7_mem_canonD7 k⟩ : canonD7) = tD ^ k := Subtype.ext rfl
      rw [hk_pow, Representation.character, LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace_fin_two]
      have h00 : LinearMap.toMatrix B B (ρ (tD ^ k)) 0 0 = μ ^ k := by
        rw [LinearMap.toMatrix_apply, map_pow]; change B.repr ((T ^ k) (B 0)) 0 = _
        rw [hB0, hpow_T k v μ hTv, map_smul, ← hB0, Finsupp.coe_smul, Pi.smul_apply,
          B.repr_self_apply, if_pos rfl, smul_eq_mul, mul_one]
      have h11 : LinearMap.toMatrix B B (ρ (tD ^ k)) 1 1 = (μ⁻¹) ^ k := by
        rw [LinearMap.toMatrix_apply, map_pow]; change B.repr ((T ^ k) (B 1)) 1 = _
        rw [hB1, hpow_T k (S v) μ⁻¹ hTSv, map_smul, ← hB1, Finsupp.coe_smul, Pi.smul_apply,
          B.repr_self_apply, if_pos rfl, smul_eq_mul, mul_one]
      rw [h00, h11]
    have hTm_char : ∀ k : ℕ,
        ρ.character ⟨t7 ^ k * m_neg7, canonD7.mul_mem (canonD7.pow_mem t7_mem_canonD7 k) m_neg7_mem_canonD7⟩ = 0 := by
      intro k
      have hk_pow : (⟨t7 ^ k * m_neg7, canonD7.mul_mem (canonD7.pow_mem t7_mem_canonD7 k) m_neg7_mem_canonD7⟩ : canonD7) =
          tD ^ k * mD := Subtype.ext rfl
      rw [hk_pow, Representation.character, LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace_fin_two]
      have h00 : LinearMap.toMatrix B B (ρ (tD ^ k * mD)) 0 0 = 0 := by
        rw [LinearMap.toMatrix_apply, map_mul, map_pow]; change B.repr ((T ^ k) (S (B 0))) 0 = 0
        rw [hB0, hpow_T k (S v) μ⁻¹ hTSv, map_smul, ← hB1, Finsupp.coe_smul, Pi.smul_apply,
          B.repr_self_apply, smul_eq_mul]
        simp
      have h11 : LinearMap.toMatrix B B (ρ (tD ^ k * mD)) 1 1 = 0 := by
        rw [LinearMap.toMatrix_apply, map_mul, map_pow]; change B.repr ((T ^ k) (S (B 1))) 1 = 0
        rw [hB1, hSSv, hpow_T k v μ hTv, map_smul, ← hB0, Finsupp.coe_smul, Pi.smul_apply,
          B.repr_self_apply, smul_eq_mul]
        simp
      rw [h00, h11, add_zero]
    let ψ : canonC7 →* ℂ :=
      { toFun := fun g => μ ^ (g.1 0).1
        map_one' := by simp
        map_mul' := fun a b => by
          rcases (mem_canonC7_iff_pow a.1).mp a.2 with ⟨ka, hka⟩
          rcases (mem_canonC7_iff_pow b.1).mp b.2 with ⟨kb, hkb⟩
          have hab : (a * b).1 = t7 ^ (ka.1 + kb.1) := by
            change a.1 * b.1 = _; rw [hka, hkb, ← pow_add]
          rw [hab, t7_pow_zero_apply, show (a.1 0).1 = ka.1 from by rw [hka, t7_pow_zero_apply]; exact Nat.mod_eq_of_lt ka.2,
              show (b.1 0).1 = kb.1 from by rw [hkb, t7_pow_zero_apply]; exact Nat.mod_eq_of_lt kb.2]
          dsimp only
          conv_rhs => rw [← pow_add, ← Nat.div_add_mod (ka.1 + kb.1) 7, pow_add, pow_mul, hμ7, one_pow, one_mul] }
    have hψ_star : ∀ g : canonC7, star (ψ g) = ψ g⁻¹ := by
      intro g
      have hg7 : g ^ 7 = 1 := by
        apply Subtype.ext; rcases (mem_canonC7_iff_pow g.1).mp g.2 with ⟨k, hk⟩
        change g.1 ^ 7 = 1
        have ht7 : t7 ^ 7 = 1 := by decide
        rw [hk, ← pow_mul, mul_comm k.1 7, pow_mul, ht7, one_pow]
      have h7 : ψ g ^ 7 = 1 := by rw [← map_pow, hg7, map_one]
      have hnorm : ‖ψ g‖ = 1 :=
        real_eq_one_of_pow_seven_eq_one (norm_nonneg _) (by rw [← norm_pow, h7, norm_one])
      have hns : Complex.normSq (ψ g) = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
      have hmul : ψ g * star (ψ g) = 1 := by
        change ψ g * starRingEnd ℂ (ψ g) = 1
        rw [Complex.mul_conj, hns, Complex.ofReal_one]
      have hinv : ψ g * ψ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      exact mul_left_cancel₀ (fun h => by rw [h, zero_mul] at hinv; exact one_ne_zero hinv.symm) (hmul.trans hinv.symm)
    refine ⟨ψ, hψ_star, fun A => ?_⟩
    have h1_eq : ρ.character 1 = 2 := by
      rw [show (1 : canonD7) = ⟨t7 ^ 0, canonD7.pow_mem t7_mem_canonD7 0⟩ from Subtype.ext (pow_zero t7).symm,
        hT_pow_char 0]
      norm_num
    have hsum_split :
        ∑ g : canonD7, ρ.character g * permProd A g.1 =
          ∑ g : canonC7, (ψ g + star (ψ g)) * permProd A g.1 := by
      have heq_f : ∀ g : canonD7,
          ρ.character g * permProd A g.1 =
            if h : g.1 ∈ canonC7 then
              (ψ ⟨g.1, h⟩ + star (ψ ⟨g.1, h⟩)) * permProd A g.1
            else 0 := by
        intro g
        rcases mem_canonD7_cases g.1 g.2 with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hc : g.1 ∈ canonC7 := (mem_canonC7_iff_pow g.1).mpr ⟨k, hk⟩
          rw [dif_pos hc]
          have hch : ρ.character g = ψ ⟨g.1, hc⟩ + star (ψ ⟨g.1, hc⟩) := by
            have hg_eq : g = ⟨t7 ^ k.1, canonD7.pow_mem t7_mem_canonD7 k.1⟩ := Subtype.ext hk
            conv_lhs => rw [hg_eq, hT_pow_char k.1]
            have hψk : ψ ⟨g.1, hc⟩ = μ ^ k.1 := by
              dsimp [ψ]; rw [hk, t7_pow_zero_apply]; dsimp only; rw [Nat.mod_eq_of_lt k.2]
            rw [hψk, ← hμ_star, ← star_pow]
          rw [hch]
        · have hnc : g.1 ∉ canonC7 := by
            intro hc
            rcases (mem_canonC7_iff_pow g.1).mp hc with ⟨k', hk'⟩
            have h0 := congr_arg (fun σ : Equiv.Perm (Fin 7) => σ 0) (hk.symm.trans hk')
            have hm0 : m_neg7 0 = 0 := by decide
            rw [Equiv.Perm.mul_apply, hm0, t7_pow_zero_apply, t7_pow_zero_apply] at h0
            have hkk' : k = k' := Fin.ext (by
              have hval := congr_arg Fin.val h0
              dsimp at hval
              rwa [Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt k'.2] at hval)
            subst hkk'
            have hm_eq : m_neg7 = 1 :=
              mul_left_cancel (a := t7 ^ k.1) (by simpa using (hk.symm.trans hk').symm)
            exact absurd hm_eq (by decide)
          rw [dif_neg hnc]
          have hg_eq : g = ⟨t7 ^ k.1 * m_neg7, canonD7.mul_mem (canonD7.pow_mem t7_mem_canonD7 k.1) m_neg7_mem_canonD7⟩ :=
            Subtype.ext hk
          rw [hg_eq, hTm_char k.1, zero_mul]
      simp_rw [heq_f]
      have hite :
          (∑ g : canonD7, if h : g.1 ∈ canonC7 then (ψ ⟨g.1, h⟩ + star (ψ ⟨g.1, h⟩)) * permProd A g.1 else 0) =
            ∑ g ∈ Finset.univ.filter (fun g : canonD7 => g.1 ∈ canonC7),
              if h : g.1 ∈ canonC7 then (ψ ⟨g.1, h⟩ + star (ψ ⟨g.1, h⟩)) * permProd A g.1 else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun g _ => ?_
        split_ifs <;> rfl
      rw [hite]
      let i : (g : canonC7) → canonD7 := fun g => ⟨g.1, canonC7_le_canonD7 g.2⟩
      refine (Finset.sum_bij (fun g _ => i g) ?_ ?_ ?_ ?_).symm
      · intro g _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩
      · intro a _ b _ hab; exact Subtype.ext (congrArg (fun x : canonD7 => x.1) hab)
      · intro g hg
        have hc : g.1 ∈ canonC7 := (Finset.mem_filter.mp hg).2
        exact ⟨⟨g.1, hc⟩, Finset.mem_univ _, Subtype.ext rfl⟩
      · intro g _; simp [i, g.2]
    unfold d_chi_H
    rw [h1_eq, hsum_split]
    have hψ1 : ψ 1 = 1 := map_one ψ
    simp only [hψ1, star_one, inv_one, one_mul, add_mul, Finset.sum_add_distrib]
    ring

end LiebOrder7
