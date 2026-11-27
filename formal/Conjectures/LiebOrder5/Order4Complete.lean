import Conjectures.LiebOrder5.A4Order4
import Conjectures.LiebOrder5.CertsS4
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.IndexNormal

/-!
# Complete Order-3 & Order-4 Subgroup Permanental Dominance

This file proves Lieb's General Subgroup Permanental Dominance Conjecture unconditionally for
ALL subgroups `H ≤ S_3` (`order3_all_subgroups`) and ALL subgroups `H ≤ S_4` (`order4_all_subgroups`),
plus reusable functorial representation builders (`rep1D`, `twistSign`, `stdRep`) used in order 5.

Zero `sorry`, zero `native_decide`, zero external axioms.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators Classical Pointwise
open Matrix Equiv Finset

namespace LiebOrder5

lemma dominance_of_eq {n : Type*} [Fintype n] [DecidableEq n]
    {H K : Subgroup (Equiv.Perm n)} (h : H = K)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix n n ℂ}
    (hK : ∀ (ρK : Representation ℂ K V) [Representation.IsIrreducible ρK],
      (d_chi_H K ρK.character A).re ≤ A.permanent.re) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  subst h; exact hK ρ

lemma fintype_sum_congr_inst {α β : Type*} [AddCommMonoid β] {i1 i2 : Fintype α}
    {f g : α → β} (h : ∀ x, f x = g x) :
    @Finset.sum α β _ (@Finset.univ α i1) f = @Finset.sum α β _ (@Finset.univ α i2) g := by
  rw [Subsingleton.elim i1 i2]
  exact Finset.sum_congr rfl fun x _ => h x

lemma omegaA4_cyclotomic : omegaA4 ^ 2 + omegaA4 + 1 = 0 := by
  rw [omegaA4_sq]; ring

lemma omegaA4_cube : omegaA4 ^ 3 = 1 := by
  calc omegaA4 ^ 3 = omegaA4 * omegaA4 ^ 2 := by ring
    _ = omegaA4 * (-1 - omegaA4) := by rw [omegaA4_sq]
    _ = -(omegaA4 ^ 2 + omegaA4) := by ring
    _ = 1 := by rw [omegaA4_sq]; ring

private noncomputable def zOmToC (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * omegaA4
private def zOmMul (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1 - p.2 * q.2)
private def zOmSumList : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | p :: ps => let s := zOmSumList ps; (p.1 + s.1, p.2 + s.2)

private lemma zOmToC_mul (p q : ℤ × ℤ) : zOmToC (zOmMul p q) = zOmToC p * zOmToC q := by
  dsimp [zOmToC, zOmMul]; push_cast
  linear_combination -(p.2 : ℂ) * (q.2 : ℂ) * omegaA4_sq

private lemma zOmToC_sumList (l : List (ℤ × ℤ)) :
    zOmToC (zOmSumList l) = (l.map zOmToC).sum := by
  induction l with
  | nil => simp [zOmSumList, zOmToC]
  | cons p ps ih =>
    simp only [zOmSumList, List.map_cons, List.sum_cons, ← ih, zOmToC, Int.cast_add]
    ring

/-! ## 1. Reusable Functorial Representations (`rep1D`, `twistSign`, `stdRep`) -/

/-- Construct a 1-dimensional complex representation from any `MonoidHom` `φ : G →* ℂ`. -/
def rep1D {G : Type*} [Group G] (φ : G →* ℂ) : Representation ℂ G (Fin 1 → ℂ) where
  toFun g := φ g • LinearMap.id
  map_one' := by apply LinearMap.ext; intro v; simp
  map_mul' g h := by
    apply LinearMap.ext; intro v
    change φ (g * h) • v = φ g • (φ h • v)
    rw [map_mul, mul_smul]

lemma rep1D_character {G : Type*} [Group G] (φ : G →* ℂ) (g : G) :
    (rep1D φ).character g = φ g := by
  simp [Representation.character, rep1D, LinearMap.trace_id]

/-- Twist any representation of a subgroup `H ≤ S_n` by the 1D sign character. -/
def twistSign {n : Type*} [Fintype n] [DecidableEq n] {H : Subgroup (Equiv.Perm n)} {d : ℕ}
    (ρ : Representation ℂ H (Fin d → ℂ)) : Representation ℂ H (Fin d → ℂ) where
  toFun g := ((Equiv.Perm.sign g.1 : ℤ) : ℂ) • ρ g
  map_one' := by apply LinearMap.ext; intro v; simp
  map_mul' g h := by
    apply LinearMap.ext; intro v
    change ((Equiv.Perm.sign (g * h).1 : ℤ) : ℂ) • ρ (g * h) v =
      ((Equiv.Perm.sign g.1 : ℤ) : ℂ) • ρ g (((Equiv.Perm.sign h.1 : ℤ) : ℂ) • ρ h v)
    rw [Subgroup.coe_mul, map_mul, Units.val_mul, Int.cast_mul, map_mul, Module.End.mul_apply,
      map_smul, mul_smul]

lemma twistSign_character {n : Type*} [Fintype n] [DecidableEq n] {H : Subgroup (Equiv.Perm n)}
    {d : ℕ} (ρ : Representation ℂ H (Fin d → ℂ)) (g : H) :
    (twistSign ρ).character g = ((Equiv.Perm.sign g.1 : ℤ) : ℂ) * ρ.character g := by
  simp [Representation.character, twistSign, map_smul, smul_eq_mul]

/-- Embed `Fin n → ℂ` into zero-sum vectors in `Fin (n + 1) → ℂ` via `x_n = -∑_{k < n} x_k`. -/
private def embedZeroSum (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun v i := if h : i.1 < n then v ⟨i.1, h⟩ else -∑ k : Fin n, v k
  map_add' u v := by
    ext i
    by_cases h : i.1 < n <;> simp [h, Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    ext i
    by_cases h : i.1 < n <;> simp [h, Finset.mul_sum]

/-- Project `Fin (n + 1) → ℂ` onto its first `n` coordinates. -/
private def projZeroSum (n : ℕ) : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun x k := x k.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Permutation action on `Fin (n + 1) → ℂ`: `(σ · x) i = x (σ⁻¹ i)`. -/
private def permActLin (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun x i := x (σ⁻¹ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma sum_embedZeroSum (n : ℕ) (v : Fin n → ℂ) :
    ∑ i : Fin (n + 1), embedZeroSum n v i = 0 := by
  rw [Fin.sum_univ_castSucc]
  have hcast : ∑ i : Fin n, embedZeroSum n v i.castSucc = ∑ i : Fin n, v i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [embedZeroSum, i.2]
  have hlast : embedZeroSum n v (Fin.last n) = -∑ k : Fin n, v k := by
    simp [embedZeroSum]
  rw [hcast, hlast, add_neg_cancel]

private lemma embedZeroSum_projZeroSum {n : ℕ} {x : Fin (n + 1) → ℂ}
    (hx : ∑ i : Fin (n + 1), x i = 0) :
    embedZeroSum n (projZeroSum n x) = x := by
  ext i
  by_cases h : i.1 < n
  · simp [embedZeroSum, projZeroSum, h]
  · have hi : i = Fin.last n := by
      ext; have := i.2; simp only [Fin.val_last]; omega
    subst hi
    simp only [embedZeroSum, projZeroSum, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_last,
      lt_self_iff_false, ↓reduceDIte]
    rw [Fin.sum_univ_castSucc] at hx
    exact (eq_neg_of_add_eq_zero_right hx).symm

/-- The canonical `n`-dimensional standard representation of `S_{n+1}` on zero-sum vectors. -/
def stdRep (n : ℕ) : Representation ℂ (Equiv.Perm (Fin (n + 1))) (Fin n → ℂ) where
  toFun σ := (projZeroSum n).comp ((permActLin n σ).comp (embedZeroSum n))
  map_one' := by
    apply LinearMap.ext; intro v; ext k
    simp [projZeroSum, permActLin, embedZeroSum, k.2]
  map_mul' σ τ := by
    apply LinearMap.ext; intro v; ext k
    have hsum : ∑ i : Fin (n + 1), permActLin n τ (embedZeroSum n v) i = 0 := by
      dsimp [permActLin]
      rw [Fintype.sum_equiv τ.symm _ (fun i => embedZeroSum n v i) (fun _ => rfl)]
      exact sum_embedZeroSum n v
    have hinv := embedZeroSum_projZeroSum hsum
    change projZeroSum n (permActLin n (σ * τ) (embedZeroSum n v)) k =
      projZeroSum n (permActLin n σ (embedZeroSum n (projZeroSum n (permActLin n τ (embedZeroSum n v))))) k
    rw [hinv]
    simp [projZeroSum, permActLin, Equiv.Perm.mul_apply]

lemma stdRep_character (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    (stdRep n).character σ =
      ((Finset.univ.filter fun i : Fin (n + 1) => σ i = i).card : ℂ) - 1 := by
  have htr : (stdRep n).character σ = ∑ k : Fin n, (stdRep n σ) (Pi.single k 1) k := by
    change LinearMap.trace ℂ (Fin n → ℂ) (stdRep n σ) = _
    have hlin : Matrix.toLin' (LinearMap.toMatrix' (stdRep n σ)) = stdRep n σ :=
      (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).apply_symm_apply (stdRep n σ)
    rw [← hlin, Matrix.trace_toLin'_eq]
    simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix'_apply]
  rw [htr]
  have hdiag : ∀ k : Fin n,
      (stdRep n σ) (Pi.single k 1) k =
        if σ⁻¹ k.castSucc = Fin.last n then (-1 : ℂ)
        else if σ k.castSucc = k.castSucc then 1 else 0 := by
    intro k
    change (if h : (σ⁻¹ k.castSucc).1 < n then
        (Pi.single k (1 : ℂ) : Fin n → ℂ) ⟨(σ⁻¹ k.castSucc).1, h⟩
      else -∑ r : Fin n, Pi.single k (1 : ℂ) r) = _
    by_cases hlast : σ⁻¹ k.castSucc = Fin.last n
    · simp [hlast]
    · have hlt : (σ⁻¹ k.castSucc).1 < n := by
        have hle := (σ⁻¹ k.castSucc).2
        have hne : (σ⁻¹ k.castSucc).1 ≠ n := fun h => hlast (Fin.ext h)
        omega
      rw [dif_pos hlt, if_neg hlast]
      have hiff : (⟨(σ⁻¹ k.castSucc).1, hlt⟩ : Fin n) = k ↔ σ k.castSucc = k.castSucc := by
        constructor
        · intro h
          have h1 : σ⁻¹ k.castSucc = k.castSucc := Fin.ext (congr_arg (Fin.val : Fin n → ℕ) h)
          exact ((Equiv.symm_apply_eq σ).mp h1).symm
        · intro h
          have h1 : σ⁻¹ k.castSucc = k.castSucc := (Equiv.symm_apply_eq σ).mpr h.symm
          exact Fin.ext (congr_arg (Fin.val : Fin (n + 1) → ℕ) h1)
      by_cases hk : σ k.castSucc = k.castSucc
      · rw [if_pos hk, hiff.mpr hk, Pi.single_eq_same]
      · rw [if_neg hk, Pi.single_eq_of_ne (mt hiff.mp hk)]
  simp_rw [hdiag]
  by_cases hfix_last : σ (Fin.last n) = Fin.last n
  · have hno : ∀ k : Fin n, σ⁻¹ k.castSucc ≠ Fin.last n := by
      intro k h
      have := (Equiv.symm_apply_eq σ).mp h
      rw [hfix_last] at this
      exact (Fin.castSucc_lt_last k).ne this
    simp_rw [if_neg (hno _)]
    have hcard :
        (Finset.univ.filter fun i : Fin (n + 1) => σ i = i).card =
          (Finset.univ.filter fun k : Fin n => σ k.castSucc = k.castSucc).card + 1 := by
      have h1 : Finset.univ.filter (fun i : Fin (n + 1) => σ i = i) =
          insert (Fin.last n) ((Finset.univ.filter fun k : Fin n => σ k.castSucc = k.castSucc).map
            Fin.castSuccEmb) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hi
          by_cases h : i = Fin.last n
          · exact Or.inl h
          · right
            refine ⟨i.castPred h, ?_, Fin.castSucc_castPred i h⟩
            rwa [Fin.castSucc_castPred]
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · exact hfix_last
          · exact hk
      have hnotmem : Fin.last n ∉
          (Finset.univ.filter fun k : Fin n => σ k.castSucc = k.castSucc).map Fin.castSuccEmb := by
        simp
      rw [h1, Finset.card_insert_of_notMem hnotmem, Finset.card_map]
    rw [hcard, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    simp [Finset.sum_boole]
  · let k0 : Fin n := (σ (Fin.last n)).castPred hfix_last
    have hk0 : k0.castSucc = σ (Fin.last n) := Fin.castSucc_castPred _ hfix_last
    have hiff_k0 : ∀ k : Fin n, σ⁻¹ k.castSucc = Fin.last n ↔ k = k0 := by
      intro k
      constructor
      · intro h
        have := (Equiv.symm_apply_eq σ).mp h
        exact Fin.castSucc_injective n (this.trans hk0.symm)
      · rintro rfl
        exact (Equiv.symm_apply_eq σ).mpr hk0
    have hk0_not_fix : σ k0.castSucc ≠ k0.castSucc := by
      intro h
      have := σ.injective (h.trans hk0)
      exact (Fin.castSucc_lt_last k0).ne this
    have hsum_split :
        ∑ k : Fin n, (if σ⁻¹ k.castSucc = Fin.last n then (-1 : ℂ)
            else if σ k.castSucc = k.castSucc then 1 else 0) =
          ((Finset.univ.filter fun k : Fin n => σ k.castSucc = k.castSucc).card : ℂ) - 1 := by
      have hterm : ∀ k : Fin n,
          (if σ⁻¹ k.castSucc = Fin.last n then (-1 : ℂ)
            else if σ k.castSucc = k.castSucc then 1 else 0) =
          (if σ k.castSucc = k.castSucc then (1 : ℂ) else 0) -
            (if k = k0 then (1 : ℂ) else 0) := by
        intro k
        by_cases hk : k = k0
        · subst hk
          rw [if_pos ((hiff_k0 k0).mpr rfl), if_neg hk0_not_fix, if_pos rfl]
          ring
        · rw [if_neg (mt (hiff_k0 k).mp hk), if_neg hk, sub_zero]
      simp_rw [hterm, Finset.sum_sub_distrib]
      rw [Finset.sum_ite_eq' Finset.univ k0 (fun _ => (1 : ℂ))]
      simp [Finset.sum_boole]
    rw [hsum_split]
    congr 1
    norm_cast
    refine Finset.card_bij (fun k _ => k.castSucc) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    · intro a _ b _ hab
      exact Fin.castSucc_injective n hab
    · intro i hi
      have hfix_i : σ i = i := (Finset.mem_filter.mp hi).2
      have hne : i ≠ Fin.last n := fun h => hfix_last (h ▸ hfix_i)
      refine ⟨i.castPred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.castSucc_castPred i hne⟩
      rwa [Fin.castSucc_castPred]

/-! ## 2. Complete Self-Contained Order-3 Subgroup Dominance (`order3_all_subgroups`) -/

private lemma perm3_fixes_zero_dec : ∀ τ : Equiv.Perm (Fin 3),
    τ 0 = 0 → τ = 1 ∨ τ = Equiv.swap (1 : Fin 3) 2 := by decide

private lemma perm2_univ_dec :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide

private lemma perm2_one_ne_swap : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide

private lemma perm3_card_dec : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide

private lemma perm3_involution_has_fix : ∀ σ : Equiv.Perm (Fin 3),
    σ * σ = 1 → ∃ i : Fin 3, σ i = i := by decide

/-- Exact evaluation of `d_chi_H` when `H = ⊥`. -/
lemma d_chi_H_bot {n : Type*} [Fintype n] [DecidableEq n]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (⊥ : Subgroup (Equiv.Perm n)) V) [Representation.IsIrreducible ρ]
    (A : Matrix n n ℂ) :
    d_chi_H (⊥ : Subgroup (Equiv.Perm n)) ρ.character A = ∏ i : n, A i i := by
  have hdim_ne : ρ.character 1 ≠ 0 := by
    rw [Representation.char_one]
    exact Nat.cast_ne_zero.mpr (finrank_pos_of_isIrreducible ρ).ne'
  unfold d_chi_H
  have h1 : (1 : (⊥ : Subgroup (Equiv.Perm n))).1 = (1 : Equiv.Perm n) := rfl
  rw [fintype_sum_congr_inst (i2 := inferInstance) (fun _ => rfl),
    Finset.sum_eq_single (1 : (⊥ : Subgroup (Equiv.Perm n)))]
  · simp only [h1, permProd, Equiv.Perm.coe_one, id_eq]
    rw [← mul_assoc, inv_mul_cancel₀ hdim_ne, one_mul]
  · intro b _ hb
    exact absurd (Subtype.ext (Subgroup.mem_bot.mp b.2)) hb
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Every subgroup `H ≤ S_3` fixing `0` satisfies permanental dominance. -/
private theorem order3_dominance_of_fixes_zero
    (H : Subgroup (Equiv.Perm (Fin 3))) (hfix : ∀ σ ∈ H, σ 0 = 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  have hsub : ∀ σ ∈ H, σ = 1 ∨ σ = Equiv.swap (1 : Fin 3) 2 := fun σ hσ =>
    perm3_fixes_zero_dec σ (hfix σ hσ)
  by_cases hsw : Equiv.swap (1 : Fin 3) 2 ∈ H
  · let z : H := ⟨Equiv.swap (1 : Fin 3) 2, hsw⟩
    have hz_center : z ∈ Submonoid.center H := by
      rw [Submonoid.mem_center_iff]
      intro g
      apply Subtype.ext
      rcases hsub g.1 g.2 with h | h <;> simp [z, h]
    have hz2 : z * z = 1 := Subtype.ext (Equiv.swap_mul_self _ _)
    obtain ⟨c, hc_pm, hc_char, _⟩ := central_involution_character ρ hz_center hz2
    have hdim_ne : ρ.character 1 ≠ 0 := by
      rw [Representation.char_one]
      exact Nat.cast_ne_zero.mpr (finrank_pos_of_isIrreducible ρ).ne'
    have huniv : (Finset.univ : Finset H) = {1, z} := by
      ext g
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
        Subtype.ext_iff]
      exact hsub g.1 g.2
    have hne : (1 : H) ≠ z := fun h => by
      have h1 : (1 : Equiv.Perm (Fin 3)) 1 = Equiv.swap (1 : Fin 3) 2 1 :=
        congr_fun (congr_arg DFunLike.coe (congr_arg Subtype.val h)) 1
      simp at h1
    have hfact : d_chi_H H ρ.character A =
        A 0 0 * (if c = 1 then (A.submatrix Fin.succ Fin.succ).permanent
                 else (A.submatrix Fin.succ Fin.succ).det) := by
      unfold d_chi_H
      rw [huniv, Finset.sum_pair hne]
      have hzch : ρ.character z = c * ρ.character 1 := by
        simpa using hc_char 1
      rw [hzch]
      have hp1 : permProd A (1 : Equiv.Perm (Fin 3)) = A 0 0 * (A 1 1 * A 2 2) := by
        simp [permProd, Fin.prod_univ_three]; ring
      have hpz : permProd A z.1 = A 0 0 * (A 1 2 * A 2 1) := by
        have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
        simp [z, permProd, Fin.prod_univ_three, h0]; ring
      have h1val : ((1 : H) : Equiv.Perm (Fin 3)) = 1 := rfl
      rw [h1val, hp1, hpz]
      have hA2p : (A.submatrix Fin.succ Fin.succ).permanent = A 1 1 * A 2 2 + A 1 2 * A 2 1 := by
        rw [permanent_eq_sum_permProd, perm2_univ_dec, Finset.sum_pair perm2_one_ne_swap]
        simp [permProd, Fin.prod_univ_two]
      have hA2d : (A.submatrix Fin.succ Fin.succ).det = A 1 1 * A 2 2 - A 1 2 * A 2 1 := by
        rw [Matrix.det_fin_two]; simp
      rcases hc_pm with rfl | rfl
      · simp only [↓reduceIte, hA2p, one_mul]
        have hfac : ρ.character 1 * (A 0 0 * (A 1 1 * A 2 2)) + ρ.character 1 * (A 0 0 * (A 1 2 * A 2 1)) =
            ρ.character 1 * (A 0 0 * (A 1 1 * A 2 2 + A 1 2 * A 2 1)) := by ring
        rw [hfac, ← mul_assoc, inv_mul_cancel₀ hdim_ne, one_mul]
      · simp only [show (-1 : ℂ) ≠ 1 by norm_num, ↓reduceIte, hA2d]
        have hfac : ρ.character 1 * (A 0 0 * (A 1 1 * A 2 2)) + -1 * ρ.character 1 * (A 0 0 * (A 1 2 * A 2 1)) =
            ρ.character 1 * (A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1)) := by ring
        rw [hfac, ← mul_assoc, inv_mul_cancel₀ hdim_ne, one_mul]
    let B := A.submatrix Fin.succ Fin.succ
    have hB : B.PosSemidef := hA.submatrix Fin.succ
    have hB_det := order2_det_nonneg_and_le_perm hB
    have h0_nn := psd_diag_re_nonneg hA 0
    have h0_im := psd_diag_im_eq_zero hA 0
    have hBp_im := permanent_im_eq_zero hB.isHermitian
    have hblk := lieb_block_1_2 hA
    rw [hfact]
    split_ifs
    · exact hblk
    · have h1 : (A 0 0 * B.det).re = (A 0 0).re * B.det.re := by
        simp [Complex.mul_re, h0_im, hB_det.2.2]
      have h2 : (A 0 0 * B.permanent).re = (A 0 0).re * B.permanent.re := by
        simp [Complex.mul_re, h0_im, hBp_im]
      rw [h1]
      exact le_trans (mul_le_mul_of_nonneg_left hB_det.2.1 h0_nn) (by rwa [← h2])
  · have hbot : H = ⊥ := by
      ext σ
      simp only [Subgroup.mem_bot]
      constructor
      · intro hσ
        rcases hsub σ hσ with rfl | rfl
        · rfl
        · exact (hsw hσ).elim
      · rintro rfl; exact H.one_mem
    subst hbot
    rw [d_chi_H_bot]
    simpa [Fin.prod_univ_three] using order3_diag_le_permanent hA

/-- `C_3 = A_3` complete dominance via 3 explicit 1D characters. -/
private theorem order3_C3_dominance
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin 3)) V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (d_chi_H (alternatingGroup (Fin 3)) ρ.character A).re ≤ A.permanent.re := by
  let c0 : alternatingGroup (Fin 3) := 1
  let p1 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
  let c1 : alternatingGroup (Fin 3) := ⟨p1, (by decide : Equiv.Perm.sign p1 = 1)⟩
  let p2 : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
  let c2 : alternatingGroup (Fin 3) := ⟨p2, (by decide : Equiv.Perm.sign p2 = 1)⟩
  let idx : alternatingGroup (Fin 3) → Fin 3 := fun g =>
    if g = c0 then 0 else if g = c1 then 1 else 2
  let rep : Fin 3 → alternatingGroup (Fin 3)
    | 0 => c0
    | 1 => c1
    | 2 => c2
  have hrep : ∀ g : alternatingGroup (Fin 3), rep (idx g) = g := by
    intro ⟨σ, hσ⟩
    have hdec : ∀ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign τ = 1 →
        τ = c0.1 ∨ τ = c1.1 ∨ τ = c2.1 := by decide
    have h0 : rep (idx c0) = c0 := by decide
    have h1 : rep (idx c1) = c1 := by decide
    have h2 : rep (idx c2) = c2 := by decide
    rcases hdec σ hσ with h | h | h
    · have : (⟨σ, hσ⟩ : alternatingGroup (Fin 3)) = c0 := Subtype.ext h
      rw [this]; exact h0
    · have : (⟨σ, hσ⟩ : alternatingGroup (Fin 3)) = c1 := Subtype.ext h
      rw [this]; exact h1
    · have : (⟨σ, hσ⟩ : alternatingGroup (Fin 3)) = c2 := Subtype.ext h
      rw [this]; exact h2
  have hconj : ∀ g : alternatingGroup (Fin 3), ∃ x, x * g * x⁻¹ = rep (idx g) :=
    fun g => ⟨1, by simp [hrep g]⟩
  have hcard : Fintype.card (alternatingGroup (Fin 3)) = 3 := by
    have h1 : Fintype.card (alternatingGroup (Fin 3)) = Nat.factorial 3 / 2 := by
      have := card_alternatingGroup (α := Fin 3)
      simpa using this
    norm_num at h1; exact h1
  have hpow3 : ∀ n : ℕ, omegaA4 ^ n = omegaA4 ^ (n % 3) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, omegaA4_cube, one_pow, one_mul]
  let pow3 : Fin 3 → (alternatingGroup (Fin 3) →* ℂ) := fun j =>
    { toFun := fun g => omegaA4 ^ (j.1 * (idx g).1)
      map_one' := by
        have : idx 1 = 0 := by decide
        simp [this]
      map_mul' := fun g h => by
        have hidx_mul : ∀ a b : Fin 3, (idx (rep a * rep b)).1 = (a.1 + b.1) % 3 := by decide
        have hm := hidx_mul (idx g) (idx h)
        rw [hrep g, hrep h] at hm
        rw [hm, ← pow_add, ← mul_add]
        have hmod : (j.1 * ((idx g).1 + (idx h).1)) % 3 =
            (j.1 * (((idx g).1 + (idx h).1) % 3)) % 3 := by simp [Nat.mul_mod]
        rw [hpow3 (j.1 * (((idx g).1 + (idx h).1) % 3)), ← hmod, ← hpow3] }
  have hidx_rep : ∀ k : Fin 3, idx (rep k) = k := by decide
  let eC3 : Fin 3 ≃ alternatingGroup (Fin 3) := ⟨rep, idx, hidx_rep, hrep⟩
  let ρs : (j : Fin 3) → Representation ℂ (alternatingGroup (Fin 3)) (Fin 1 → ℂ) :=
    fun j => rep1D (pow3 j)
  let chC3 : Fin 3 → Fin 3 → ℤ × ℤ := fun j k =>
    match (j.1 * k.1) % 3 with | 0 => (1, 0) | 1 => (0, 1) | _ => (-1, -1)
  have hchC3_eq : ∀ (j k : Fin 3), (ρs j).character (rep k) = zOmToC (chC3 j k) := by
    intro j k
    simp only [ρs, rep1D_character, pow3, MonoidHom.coe_mk, OneHom.coe_mk, hidx_rep, chC3]
    rw [hpow3]
    have hlt : (j.1 * k.1) % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases (j.1 * k.1) % 3
    · simp [zOmToC]
    · simp [zOmToC]
    · simp [zOmToC, omegaA4_sq]; ring
  have hortho_z : ∀ i j : Fin 3,
      zOmSumList ((List.finRange 3).map fun k => zOmMul (chC3 i k) (chC3 j (idx (rep k)⁻¹))) =
        if i = j then (3, 0) else (0, 0) := by decide
  have hortho : ∀ i j : Fin 3,
      ((Fintype.card (alternatingGroup (Fin 3)) : ℂ)⁻¹) *
        ∑ g : alternatingGroup (Fin 3), (ρs i).character g * (ρs j).character g⁻¹ =
        if i = j then 1 else 0 := by
    intro i j
    rw [hcard, ← Fintype.sum_equiv eC3 _ _ (fun _ => rfl)]
    have hsum : ∑ k : Fin 3, (ρs i).character (rep k) * (ρs j).character (rep k)⁻¹ =
        zOmToC (zOmSumList ((List.finRange 3).map fun k =>
          zOmMul (chC3 i k) (chC3 j (idx (rep k)⁻¹)))) := by
      rw [zOmToC_sumList, List.map_map, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Function.comp_apply, zOmToC_mul, ← hchC3_eq i k, ← hchC3_eq j, hrep]
    change (3 : ℂ)⁻¹ * ∑ k : Fin 3, (ρs i).character (rep k) * (ρs j).character (rep k)⁻¹ = _
    rw [hsum, hortho_z i j]
    split_ifs <;> simp [zOmToC]
  obtain ⟨j₀, hj₀⟩ := irrep_character_mem_of_orthonormal_reps idx rep hconj (fun _ => 1) ρs hortho ρ
  rw [hj₀]
  have hd_expand : d_chi_H (alternatingGroup (Fin 3)) (ρs j₀).character A =
      A 0 0 * A 1 1 * A 2 2 +
        omegaA4 ^ j₀.1 * (A 0 1 * A 1 2 * A 2 0) +
        omegaA4 ^ (2 * j₀.1) * (A 0 2 * A 2 1 * A 1 0) := by
    unfold d_chi_H
    rw [fintype_sum_congr_inst (i2 := inferInstance) (fun _ => rfl),
      ← Fintype.sum_equiv eC3 _ _ (fun _ => rfl), Fin.sum_univ_three]
    simp only [ρs, rep1D_character, pow3, MonoidHom.coe_mk, OneHom.coe_mk, eC3, Equiv.coe_fn_mk,
      rep, show idx 1 = 0 by decide, show idx c0 = 0 by decide, show idx c1 = 1 by decide,
      show idx c2 = 2 by decide, Fin.val_zero, Fin.val_one, Fin.val_two,
      mul_zero, pow_zero, inv_one, one_mul, mul_one, mul_comm j₀.1 2]
    have hp0 : permProd A c0.1 = A 0 0 * A 1 1 * A 2 2 := by simp [c0, permProd, Fin.prod_univ_three]
    have hp1 : permProd A c1.1 = A 0 1 * A 1 2 * A 2 0 := by simp [c1, p1, permProd, Fin.prod_univ_three]
    have hp2 : permProd A c2.1 = A 0 2 * A 2 1 * A 1 0 := by
      simp [c2, p2, permProd, Fin.prod_univ_three]; ring
    rw [hp0, hp1, hp2]
  rw [hd_expand]
  fin_cases j₀
  · simpa using order3_c3_triv_dominance hA
  · have h := order3_c3_cubic_dominance hA (-1) (by norm_num)
    dsimp only at h
    have hw1 : (⟨-1 / 2, -1 * Real.sqrt 3 / 2⟩ : ℂ) = omegaA4 := by
      apply Complex.ext <;> simp [omegaA4]
    have hw2 : star omegaA4 = omegaA4 ^ 2 := by
      rw [omegaA4_sq]; apply Complex.ext
      · simp [omegaA4]; norm_num
      · simp [omegaA4]
    rw [hw1, hw2] at h
    simpa using h
  · have h := order3_c3_cubic_dominance hA 1 (by norm_num)
    dsimp only at h
    have hw1 : (⟨-1 / 2, 1 * Real.sqrt 3 / 2⟩ : ℂ) = omegaA4 ^ 2 := by
      rw [omegaA4_sq]; apply Complex.ext <;> simp [omegaA4] <;> ring
    have hw2 : star (omegaA4 ^ 2) = omegaA4 ^ 4 := by
      rw [omegaA4_sq]
      have h4 : omegaA4 ^ 4 = omegaA4 := by
        calc omegaA4 ^ 4 = omegaA4 * omegaA4 ^ 3 := by ring
          _ = omegaA4 := by rw [omegaA4_cube, mul_one]
      rw [h4]; apply Complex.ext
      · simp [omegaA4]; norm_num
      · simp [omegaA4]
    rw [hw1, hw2] at h
    simpa using h

/-- `S_3 = ⊤` complete dominance via 3 explicit representations (`triv, sgn, stdRep 2`). -/
theorem order3_S3_dominance
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) ρ.character A).re ≤ A.permanent.re := by
  let cl : (⊤ : Subgroup (Equiv.Perm (Fin 3))) → Fin 3 := fun g =>
    if g.1 = 1 then 0 else if Equiv.Perm.sign g.1 = -1 then 1 else 2
  let rep : Fin 3 → (⊤ : Subgroup (Equiv.Perm (Fin 3)))
    | 0 => ⟨1, trivial⟩
    | 1 => ⟨Equiv.swap 0 1, trivial⟩
    | 2 => ⟨⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩, trivial⟩
  have hconj : ∀ g : (⊤ : Subgroup (Equiv.Perm (Fin 3))), ∃ x, x * g * x⁻¹ = rep (cl g) := by
    intro ⟨σ, _⟩
    have hdec : ∀ τ : Equiv.Perm (Fin 3), ∃ x : Equiv.Perm (Fin 3),
        x * τ * x⁻¹ = (rep (cl ⟨τ, trivial⟩)).1 := by decide
    rcases hdec σ with ⟨x, hx⟩
    exact ⟨⟨x, trivial⟩, Subtype.ext hx⟩
  let dims : Fin 3 → ℕ | 0 => 1 | 1 => 1 | 2 => 2
  let trivHom : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* ℂ := 1
  let sgnHom : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* ℂ :=
    { toFun := fun g => ((Equiv.Perm.sign g.1 : ℤ) : ℂ)
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul] }
  let ρs : (i : Fin 3) → Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) (Fin (dims i) → ℂ)
    | 0 => rep1D trivHom
    | 1 => rep1D sgnHom
    | 2 => (stdRep 2).comp Subgroup.topEquiv.toMonoidHom
  have hchar2 : ∀ g : (⊤ : Subgroup (Equiv.Perm (Fin 3))),
      (ρs 2).character g = ((Finset.univ.filter fun i : Fin 3 => g.1 i = i).card : ℂ) - 1 :=
    fun g => stdRep_character 2 g.1
  let f3 : Fin 6 → (⊤ : Subgroup (Equiv.Perm (Fin 3)))
    | ⟨0, _⟩ => ⟨⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩, trivial⟩
    | ⟨1, _⟩ => ⟨⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩, trivial⟩
    | ⟨2, _⟩ => ⟨⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩, trivial⟩
    | ⟨3, _⟩ => ⟨⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩, trivial⟩
    | ⟨4, _⟩ => ⟨⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, trivial⟩
    | ⟨5, _⟩ => ⟨⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩, trivial⟩
  let idx3 (g : (⊤ : Subgroup (Equiv.Perm (Fin 3)))) : Fin 6 :=
    if g.1 0 = 0 then (if g.1 1 = 1 then 0 else 1)
    else if g.1 0 = 1 then (if g.1 1 = 0 then 2 else 3)
    else (if g.1 1 = 0 then 4 else 5)
  have hf3_right : ∀ g : (⊤ : Subgroup (Equiv.Perm (Fin 3))), f3 (idx3 g) = g := fun ⟨σ, _⟩ => by
    have hdec : ∀ τ : Equiv.Perm (Fin 3), (f3 (idx3 ⟨τ, trivial⟩)).1 = τ := by decide
    exact Subtype.ext (hdec σ)
  let e3 : Fin 6 ≃ (⊤ : Subgroup (Equiv.Perm (Fin 3))) := ⟨f3, idx3, by decide, hf3_right⟩
  have hcard : Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) = 6 := by
    rw [← Fintype.card_congr e3]; simp
  have hch0 : ∀ g, (ρs 0).character g = 1 := fun g => by
    change (rep1D trivHom).character g = 1; rw [rep1D_character]; rfl
  have hch1 : ∀ g, (ρs 1).character g = ((Equiv.Perm.sign g.1 : ℤ) : ℂ) := fun g => by
    change (rep1D sgnHom).character g = _; rw [rep1D_character]; rfl
  let ch3 : Fin 3 → Fin 6 → ℤ
    | 0, _ => 1
    | 1, k => (Equiv.Perm.sign (f3 k).1 : ℤ)
    | 2, k => ((Finset.univ.filter fun m : Fin 3 => (f3 k).1 m = m).card : ℤ) - 1
  have hch3_eq : ∀ (i : Fin 3) (k : Fin 6), (ρs i).character (f3 k) = (ch3 i k : ℂ) := by
    intro i k; fin_cases i
    · simp [hch0, ch3]
    · simp [hch1, ch3]
    · simp [hchar2, ch3]
  have hortho_int : ∀ i j : Fin 3,
      ∑ k : Fin 6, ch3 i k * ch3 j (idx3 (f3 k)⁻¹) = if i = j then 6 else 0 := by decide
  have hortho : ∀ i j : Fin 3,
      ((Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) : ℂ)⁻¹) *
        ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 3))), (ρs i).character g * (ρs j).character g⁻¹ =
        if i = j then 1 else 0 := by
    intro i j
    rw [hcard, ← Fintype.sum_equiv e3 _ _ (fun _ => rfl)]
    have hsum : ∑ k : Fin 6, (ρs i).character (f3 k) * (ρs j).character (f3 k)⁻¹ =
        ((∑ k : Fin 6, ch3 i k * ch3 j (idx3 (f3 k)⁻¹) : ℤ) : ℂ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : (ρs j).character (f3 k)⁻¹ = (ch3 j (idx3 (f3 k)⁻¹) : ℂ) := by
        conv_lhs => rw [← hf3_right (f3 k)⁻¹]
        exact hch3_eq j (idx3 (f3 k)⁻¹)
      rw [hch3_eq i k, h2, Int.cast_mul]
    change (6 : ℂ)⁻¹ * ∑ k : Fin 6, (ρs i).character (f3 k) * (ρs j).character (f3 k)⁻¹ = _
    rw [hsum, hortho_int i j]
    split_ifs <;> norm_num
  obtain ⟨i₀, hi₀⟩ := irrep_character_mem_of_orthonormal_reps cl rep hconj dims ρs hortho ρ
  rw [hi₀]
  fin_cases i₀
  · have heq : d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) (ρs 0).character A = A.permanent := by
      unfold d_chi_H
      simp only [hch0, inv_one, one_mul]
      rw [permanent_eq_sum_permProd]
      exact Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ (fun _ => rfl)
    rw [heq]
  · have heq : d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) (ρs 1).character A = A.det := by
      unfold d_chi_H
      rw [← Matrix.det_transpose, Matrix.det_apply']
      simp only [hch1, Subgroup.coe_one, map_one, Units.val_one, Int.cast_one, inv_one, one_mul]
      refine Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun g => ?_
      simp [permProd, Matrix.transpose_apply]
    rw [heq]
    exact order3_det_le_permanent hA
  · have heq : d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 3))) (ρs 2).character A =
        A 0 0 * A 1 1 * A 2 2 -
          (1 / 2 : ℂ) * (A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 2 1 * A 1 0) := by
      unfold d_chi_H
      have h1 : (ρs 2).character 1 = 2 := by
        rw [show (1 : (⊤ : Subgroup (Equiv.Perm (Fin 3)))) = f3 0 by decide, hch3_eq 2 0]
        have : ch3 2 0 = 2 := by decide
        rw [this]; norm_num
      have hvals : ∀ k : Fin 6, ch3 2 k = (![2, 0, 0, -1, -1, 0] : Fin 6 → ℤ) k := by decide
      rw [h1, ← Fintype.sum_equiv e3 _ _ (fun _ => rfl), Fin.sum_univ_six]
      simp only [e3, Equiv.coe_fn_mk, hch3_eq 2, hvals]
      simp [f3, permProd, Fin.prod_univ_three]
      ring
    rw [heq]
    exact order3_s3_std2_dominance hA

/-- **Complete Order-3 Subgroup Permanental Dominance:**
For EVERY subgroup `H ≤ S_3`, EVERY finite-dimensional irreducible complex representation `ρ`
of `H`, and EVERY `3 × 3` Hermitian PSD matrix `A`, `(d_chi_H H ρ.character A).re ≤ A.permanent.re`. -/
theorem order3_all_subgroups
    (H : Subgroup (Equiv.Perm (Fin 3)))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  by_cases hfix : ∃ i : Fin 3, ∀ σ ∈ H, σ i = i
  · rcases hfix with ⟨i, hi⟩
    let π : Equiv.Perm (Fin 3) := Equiv.swap 0 i
    refine dominance_of_conjSubgroup π H ?_ ρ hA
    intro ρ' _ B hB
    refine order3_dominance_of_fixes_zero (conjSubgroup π H) ?_ ρ' hB
    intro τ hτ
    rcases hτ with ⟨σ, hσ, rfl⟩
    simp [π, hi σ hσ]
  · push Not at hfix
    have hdvd : Fintype.card H ∣ 6 := by
      have h := Subgroup.card_subgroup_dvd_card H
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, perm3_card_dec] at h
      exact h
    have hpos : 0 < Fintype.card H := Fintype.card_pos
    have hne1 : Fintype.card H ≠ 1 := by
      intro h1
      have hbot : H = ⊥ := Subgroup.card_eq_one.mp (by rwa [Nat.card_eq_fintype_card])
      rcases hfix 0 with ⟨σ, hσ, hne⟩
      rw [hbot, Subgroup.mem_bot] at hσ
      exact hne (by simp [hσ])
    have hne2 : Fintype.card H ≠ 2 := by
      intro h2
      have hsq1 : ∀ σ : H, σ * σ = 1 := by
        intro σ
        have hpow : σ ^ Fintype.card H = 1 := pow_card_eq_one
        rw [h2, sq] at hpow; exact hpow
      have hex : ∃ σ : H, σ ≠ 1 := by
        by_contra hall; push Not at hall
        have : Fintype.card H ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [hall a, hall b]
        omega
      rcases hex with ⟨τ, hτne⟩
      have hτ2 : τ.1 * τ.1 = 1 := congr_arg Subtype.val (hsq1 τ)
      have hfixτ : ∃ i : Fin 3, τ.1 i = i := perm3_involution_has_fix τ.1 hτ2
      rcases hfixτ with ⟨i, hi⟩
      have hall2 : ∀ g : H, g = 1 ∨ g = τ := by
        intro g
        by_contra hneither
        push Not at hneither
        have h3 : ({1, τ, g} : Finset H).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hτne.symm, hneither.1.symm]),
            Finset.card_pair hneither.2.symm]
        have hle : ({1, τ, g} : Finset H).card ≤ Fintype.card H := Finset.card_le_univ _
        omega
      rcases hfix i with ⟨σ, hσ, hne⟩
      rcases hall2 ⟨σ, hσ⟩ with h | h
      · have h1 : σ = 1 := congr_arg Subtype.val h
        exact hne (by simp [h1])
      · have h2' : σ = τ.1 := congr_arg Subtype.val h
        exact hne (by rw [h2']; exact hi)
    have h3or6 : Fintype.card H = 3 ∨ Fintype.card H = 6 := by
      have hle : Fintype.card H ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
      interval_cases h : Fintype.card H <;> simp_all
    rcases h3or6 with h3 | h6
    · have hleA3 : H ≤ alternatingGroup (Fin 3) := by
        intro σ hσ
        have hpow : (⟨σ, hσ⟩ : H) ^ 3 = 1 :=
          (congrArg ((⟨σ, hσ⟩ : H) ^ ·) h3.symm).trans pow_card_eq_one
        have hσ3 : σ ^ 3 = 1 := congr_arg Subtype.val hpow
        have hs : Equiv.Perm.sign σ ^ 3 = 1 := by rw [← map_pow, hσ3, map_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
        · exact h1
        · rw [hm1] at hs; exact absurd hs (by decide)
      have hcardA3 : Fintype.card (alternatingGroup (Fin 3)) = 3 := by
        have := card_alternatingGroup (α := Fin 3); norm_num at this; exact this
      have heqA3 : H = alternatingGroup (Fin 3) := by
        apply Subgroup.eq_of_le_of_card_ge hleA3
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h3, hcardA3]
      subst heqA3
      exact order3_C3_dominance ρ hA
    · have htop : H = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [Nat.card_eq_fintype_card, h6, Nat.card_eq_fintype_card, perm3_card_dec]
      subst htop
      exact order3_S3_dominance ρ hA

/-! ## 3. Universal Order-4 Certificate Bridge & Canonical Subgroups (`S_4, A_4, D_4, V_4^n, C_4, V_4^d`) -/

/-- Universal bridge converting any `CertsS4` certificate into permanental dominance for `(H, χ)`. -/
lemma dominance_of_cert4_int (H : Subgroup (Equiv.Perm (Fin 4))) (χ : H → ℂ)
    (target : Fin 24 → ℤ) (scale : ℕ) (hscale : 0 < scale)
    (hmatch : ∀ k : Fin 24, ((target k : ℤ) : ℂ) = (scale : ℂ) *
      (1 - if h : perm4OfFin k ∈ H then (χ 1)⁻¹ * χ ⟨perm4OfFin k, h⟩ else 0))
    {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hcert : 0 ≤ (∑ k : Fin 24, ((target k : ℤ) : ℂ) * permProd A (perm4OfFin k)).re) :
    (d_chi_H H χ A).re ≤ A.permanent.re := by
  have hsum :
      ∑ k : Fin 24, ((target k : ℤ) : ℂ) * permProd A (perm4OfFin k) =
        (scale : ℂ) * (A.permanent - d_chi_H H χ A) := by
    simp_rw [hmatch, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [permanent_eq_sum_permProd, ← Fintype.sum_equiv perm4Equiv _ _ (fun _ => rfl)]
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
    congr 1
    unfold d_chi_H
    rw [Finset.mul_sum]
    have hs :
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ ∈ H),
          (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ =
        ∑ σ : H, (if h : σ.1 ∈ H then (χ 1)⁻¹ * χ ⟨σ.1, h⟩ else 0) * permProd A σ.1 :=
      Finset.sum_subtype _ (fun _ => by simp) _
    rw [Finset.sum_filter] at hs
    have hrhs : ∑ σ : Equiv.Perm (Fin 4),
        (if σ ∈ H then (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ else 0) =
        ∑ σ : Equiv.Perm (Fin 4),
          (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h : σ ∈ H <;> simp [h]
    rw [hrhs] at hs
    have hperm : ∑ k : Fin 24,
        (if h : perm4OfFin k ∈ H then (χ 1)⁻¹ * χ ⟨perm4OfFin k, h⟩ else 0) *
          permProd A (perm4OfFin k) =
        ∑ σ : Equiv.Perm (Fin 4),
          (if h : σ ∈ H then (χ 1)⁻¹ * χ ⟨σ, h⟩ else 0) * permProd A σ :=
      Fintype.sum_equiv perm4Equiv _ _ (fun _ => rfl)
    rw [hperm, hs]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [dif_pos σ.2]; ring
  rw [hsum] at hcert
  have hre : ((scale : ℂ) * (A.permanent - d_chi_H H χ A)).re =
      (scale : ℝ) * (A.permanent.re - (d_chi_H H χ A).re) := by
    have : (scale : ℂ) = ((scale : ℝ) : ℂ) := by norm_cast
    rw [this, Complex.re_ofReal_mul, Complex.sub_re]
  rw [hre] at hcert
  have hpos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  have hnn := nonneg_of_mul_nonneg_right hcert hpos
  linarith

/-- Pairing index `Fin 4 → Fin 4 → Fin 3` for the quotient homomorphism `S_4 → S_4 / V_4^n ≃ S_3`. -/
private def pairIdx4 (a b : Fin 4) : Fin 3 :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
  else 2

private def quotV4Fun (σ : Equiv.Perm (Fin 4)) (k : Fin 3) : Fin 3 :=
  pairIdx4 (σ 0) (σ k.succ)

private lemma quotV4Fun_left_inv : ∀ k : Fin 24, ∀ x : Fin 3,
    quotV4Fun (perm4OfFin k)⁻¹ (quotV4Fun (perm4OfFin k) x) = x := by decide

private lemma quotV4Fun_right_inv : ∀ k : Fin 24, ∀ x : Fin 3,
    quotV4Fun (perm4OfFin k) (quotV4Fun (perm4OfFin k)⁻¹ x) = x := by decide

private lemma quotV4Fun_mul : ∀ i j : Fin 24, ∀ x : Fin 3,
    quotV4Fun (perm4OfFin i * perm4OfFin j) x =
      quotV4Fun (perm4OfFin i) (quotV4Fun (perm4OfFin j) x) := by decide

/-- Explicit quotient homomorphism `S_4 →* S_3` with kernel `V_4^n`. -/
def quotV4Hom : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3) where
  toFun σ :=
    { toFun := quotV4Fun σ
      invFun := quotV4Fun σ⁻¹
      left_inv := fun x => by
        have h := quotV4Fun_left_inv (finOfPerm4 σ) x
        rwa [perm4OfFin_finOfPerm4] at h
      right_inv := fun x => by
        have h := quotV4Fun_right_inv (finOfPerm4 σ) x
        rwa [perm4OfFin_finOfPerm4] at h }
  map_one' := by apply Equiv.ext; intro x; fin_cases x <;> decide
  map_mul' σ τ := by
    apply Equiv.ext; intro x
    have h := quotV4Fun_mul (finOfPerm4 σ) (finOfPerm4 τ) x
    simpa [perm4OfFin_finOfPerm4, Equiv.Perm.mul_apply] using h

/-- Complete `S_4 = ⊤` dominance via all 5 irreducible representations + `CertsS4`. -/
theorem order4_S4_dominance
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 4))) V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 4))) ρ.character A).re ≤ A.permanent.re := by
  let cl4 : Fin 24 → Fin 5 := fun k =>
    let σ := perm4OfFin k
    let fp := (Finset.univ.filter fun i : Fin 4 => σ i = i).card
    if fp = 4 then 0
    else if fp = 2 then 1
    else if fp = 1 then 3
    else if Equiv.Perm.sign σ = 1 then 2 else 4
  let cl : (⊤ : Subgroup (Equiv.Perm (Fin 4))) → Fin 5 := fun g => cl4 (finOfPerm4 g.1)
  let rep : Fin 5 → (⊤ : Subgroup (Equiv.Perm (Fin 4)))
    | 0 => ⟨perm4OfFin 0, trivial⟩
    | 1 => ⟨perm4OfFin 1, trivial⟩
    | 2 => ⟨perm4OfFin 7, trivial⟩
    | 3 => ⟨perm4OfFin 3, trivial⟩
    | 4 => ⟨perm4OfFin 9, trivial⟩
  have hconj4 : ∀ k : Fin 24, ∃ j : Fin 24,
      perm4OfFin j * perm4OfFin k * (perm4OfFin j)⁻¹ = (rep (cl4 k)).1 := by decide
  have hconj : ∀ g : (⊤ : Subgroup (Equiv.Perm (Fin 4))), ∃ x, x * g * x⁻¹ = rep (cl g) := by
    intro ⟨σ, _⟩
    rcases hconj4 (finOfPerm4 σ) with ⟨j, hj⟩
    refine ⟨⟨perm4OfFin j, trivial⟩, Subtype.ext ?_⟩
    simpa [cl, perm4OfFin_finOfPerm4] using hj
  let dims : Fin 5 → ℕ | 0 => 1 | 1 => 1 | 2 => 3 | 3 => 3 | 4 => 2
  let trivHom : (⊤ : Subgroup (Equiv.Perm (Fin 4))) →* ℂ := 1
  let sgnHom : (⊤ : Subgroup (Equiv.Perm (Fin 4))) →* ℂ :=
    { toFun := fun g => ((Equiv.Perm.sign g.1 : ℤ) : ℂ)
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul] }
  let ρ31 : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 4))) (Fin 3 → ℂ) :=
    (stdRep 3).comp Subgroup.topEquiv.toMonoidHom
  let ρ22 : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 4))) (Fin 2 → ℂ) :=
    (stdRep 2).comp (quotV4Hom.comp Subgroup.topEquiv.toMonoidHom)
  let ρs : (i : Fin 5) → Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 4))) (Fin (dims i) → ℂ)
    | 0 => rep1D trivHom
    | 1 => rep1D sgnHom
    | 2 => ρ31
    | 3 => twistSign ρ31
    | 4 => ρ22
  -- Integer character tables for all 5 irreps of `S_4`
  let chInt : Fin 5 → Fin 24 → ℤ
    | 0, _ => 1
    | 1, k => (Equiv.Perm.sign (perm4OfFin k) : ℤ)
    | 2, k => ((Finset.univ.filter fun i : Fin 4 => perm4OfFin k i = i).card : ℤ) - 1
    | 3, k => (Equiv.Perm.sign (perm4OfFin k) : ℤ) *
        (((Finset.univ.filter fun i : Fin 4 => perm4OfFin k i = i).card : ℤ) - 1)
    | 4, k => ((Finset.univ.filter fun i : Fin 3 => quotV4Hom (perm4OfFin k) i = i).card : ℤ) - 1
  have hch_eq : ∀ (i : Fin 5) (k : Fin 24),
      (ρs i).character ⟨perm4OfFin k, trivial⟩ = (chInt i k : ℂ) := by
    intro i k
    fin_cases i
    · change (rep1D trivHom).character _ = _; rw [rep1D_character]; simp [trivHom, chInt]
    · change (rep1D sgnHom).character _ = _; rw [rep1D_character]; simp [sgnHom, chInt]
    · change (stdRep 3).character (perm4OfFin k) = _; rw [stdRep_character]; simp [chInt]
    · rw [show ρs 3 = twistSign ρ31 from rfl, twistSign_character]
      change ((Equiv.Perm.sign (perm4OfFin k) : ℤ) : ℂ) * (stdRep 3).character (perm4OfFin k) = _
      rw [stdRep_character]; simp [chInt]
    · change (stdRep 2).character (quotV4Hom (perm4OfFin k)) = _
      rw [stdRep_character]; simp [chInt]
  let eTop : Fin 24 ≃ (⊤ : Subgroup (Equiv.Perm (Fin 4))) :=
    perm4Equiv.trans Subgroup.topEquiv.symm.toEquiv
  have hcard : Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 4))) = 24 := by
    rw [← Fintype.card_congr eTop]; simp
  have hortho_int : ∀ i j : Fin 5,
      ∑ k : Fin 24, chInt i k * chInt j (finOfPerm4 (perm4OfFin k)⁻¹) =
        if i = j then 24 else 0 := by decide
  have hortho : ∀ i j : Fin 5,
      ((Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 4))) : ℂ)⁻¹) *
        ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 4))), (ρs i).character g * (ρs j).character g⁻¹ =
        if i = j then 1 else 0 := by
    intro i j
    rw [hcard, ← Fintype.sum_equiv eTop _ _ (fun _ => rfl)]
    have hsum :
        ∑ k : Fin 24, (ρs i).character (eTop k) * (ρs j).character (eTop k)⁻¹ =
          ((∑ k : Fin 24, chInt i k * chInt j (finOfPerm4 (perm4OfFin k)⁻¹) : ℤ) : ℂ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (ρs i).character (eTop k) = (chInt i k : ℂ) := hch_eq i k
      have h2 : (eTop k)⁻¹ = ⟨perm4OfFin (finOfPerm4 (perm4OfFin k)⁻¹), trivial⟩ := by
        apply Subtype.ext; change (perm4OfFin k)⁻¹ = _; rw [perm4OfFin_finOfPerm4]
      rw [h1, h2, hch_eq j, Int.cast_mul]
    rw [hsum, hortho_int i j]
    split_ifs <;> norm_num
  obtain ⟨i₀, hi₀⟩ := irrep_character_mem_of_orthonormal_reps cl rep hconj dims ρs hortho ρ
  rw [hi₀]
  have h1eq : (1 : (⊤ : Subgroup (Equiv.Perm (Fin 4)))) = ⟨perm4OfFin 0, trivial⟩ := by
    apply Subtype.ext; decide
  fin_cases i₀
  · have heq : d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 4))) (ρs 0).character A = A.permanent := by
      unfold d_chi_H
      have h0 : ∀ g : (⊤ : Subgroup (Equiv.Perm (Fin 4))), (ρs 0).character g = 1 := fun g => by
        change (rep1D trivHom).character g = 1; rw [rep1D_character]; rfl
      simp only [h0, inv_one, one_mul]
      rw [permanent_eq_sum_permProd]
      exact Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ (fun _ => rfl)
    rw [heq]
  · refine dominance_of_cert4_int ⊤ (ρs 1).character cert_s4_det_target cert_s4_det_scale (by decide) ?_
      (cert_s4_det_nonneg hA)
    intro k
    have hd : ∀ k : Fin 24, cert_s4_det_target k = (cert_s4_det_scale : ℤ) * (1 - chInt 1 k) := by decide
    rw [hd k, dif_pos (Subgroup.mem_top _), h1eq, hch_eq 1 0, hch_eq 1 k]
    have hc0 : chInt 1 0 = 1 := by decide
    rw [hc0]; push_cast; ring
  · refine dominance_of_cert4_int ⊤ (ρs 2).character cert_s4_31_target cert_s4_31_scale (by decide) ?_
      (cert_s4_31_nonneg hA)
    intro k
    have hd : ∀ k : Fin 24, 3 * cert_s4_31_target k = (cert_s4_31_scale : ℤ) * (3 - chInt 2 k) := by decide
    have hdk : (3 : ℂ) * (cert_s4_31_target k : ℂ) = (cert_s4_31_scale : ℂ) * (3 - (chInt 2 k : ℂ)) := by
      exact_mod_cast hd k
    rw [dif_pos (Subgroup.mem_top _), h1eq, hch_eq 2 0, hch_eq 2 k]
    have hc0 : chInt 2 0 = 3 := by decide
    rw [hc0]; push_cast; linear_combination (1 / 3 : ℂ) * hdk
  · refine dominance_of_cert4_int ⊤ (ρs 3).character cert_s4_211_target cert_s4_211_scale (by decide) ?_
      (cert_s4_211_nonneg hA)
    intro k
    have hd : ∀ k : Fin 24, 3 * cert_s4_211_target k = (cert_s4_211_scale : ℤ) * (3 - chInt 3 k) := by decide
    have hdk : (3 : ℂ) * (cert_s4_211_target k : ℂ) = (cert_s4_211_scale : ℂ) * (3 - (chInt 3 k : ℂ)) := by
      exact_mod_cast hd k
    rw [dif_pos (Subgroup.mem_top _), h1eq, hch_eq 3 0, hch_eq 3 k]
    have hc0 : chInt 3 0 = 3 := by decide
    rw [hc0]; push_cast; linear_combination (1 / 3 : ℂ) * hdk
  · refine dominance_of_cert4_int ⊤ (ρs 4).character cert_s4_22_target cert_s4_22_scale (by decide) ?_
      (cert_s4_22_nonneg hA)
    intro k
    have hd : ∀ k : Fin 24, 2 * cert_s4_22_target k = (cert_s4_22_scale : ℤ) * (2 - chInt 4 k) := by decide
    have hdk : (2 : ℂ) * (cert_s4_22_target k : ℂ) = (cert_s4_22_scale : ℂ) * (2 - (chInt 4 k : ℂ)) := by
      exact_mod_cast hd k
    rw [dif_pos (Subgroup.mem_top _), h1eq, hch_eq 4 0, hch_eq 4 k]
    have hc0 : chInt 4 0 = 2 := by decide
    rw [hc0]; push_cast; linear_combination (1 / 2 : ℂ) * hdk

/-- Reusable `S_4` normalized character dominance lemmas for downstream reductions (`A_4`, `V_4^n`). -/
private lemma s4_det_dominance {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) * permProd A σ).re ≤ A.permanent.re := by
  let sgnHom : (⊤ : Subgroup (Equiv.Perm (Fin 4))) →* ℂ :=
    { toFun := fun g => ((Equiv.Perm.sign g.1 : ℤ) : ℂ)
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul] }
  have h := dominance_of_cert4_int ⊤ (rep1D sgnHom).character cert_s4_det_target cert_s4_det_scale
    (by decide) (fun k => by
      have hd : ∀ k : Fin 24, cert_s4_det_target k =
          (cert_s4_det_scale : ℤ) * (1 - (Equiv.Perm.sign (perm4OfFin k) : ℤ)) := by decide
      rw [hd k, dif_pos (Subgroup.mem_top _), rep1D_character, rep1D_character]
      simp [sgnHom]) (cert_s4_det_nonneg hA)
  have heq : d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 4))) (rep1D sgnHom).character A =
      ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) * permProd A σ := by
    unfold d_chi_H
    simp only [rep1D_character, sgnHom, MonoidHom.coe_mk, OneHom.coe_mk, map_one, inv_one, one_mul]
    exact Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ (fun _ => rfl)
  rwa [heq] at h

private lemma s4_22_dominance {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    ((1 / 2 : ℂ) * ∑ σ : Equiv.Perm (Fin 4),
        (((Finset.univ.filter fun i : Fin 3 => quotV4Hom σ i = i).card : ℂ) - 1) *
          permProd A σ).re ≤ A.permanent.re := by
  let ρ22 : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 4))) (Fin 2 → ℂ) :=
    (stdRep 2).comp (quotV4Hom.comp Subgroup.topEquiv.toMonoidHom)
  have h := dominance_of_cert4_int ⊤ ρ22.character cert_s4_22_target cert_s4_22_scale
    (by decide) (fun k => by
      have hd : ∀ k : Fin 24, 2 * cert_s4_22_target k = (cert_s4_22_scale : ℤ) *
          (2 - (((Finset.univ.filter fun i : Fin 3 => quotV4Hom (perm4OfFin k) i = i).card : ℤ) - 1)) := by decide
      have hdk : (2 : ℂ) * (cert_s4_22_target k : ℂ) = (cert_s4_22_scale : ℂ) *
          (2 - (((Finset.univ.filter fun i : Fin 3 => quotV4Hom (perm4OfFin k) i = i).card : ℂ) - 1)) := by
        exact_mod_cast hd k
      rw [dif_pos (Subgroup.mem_top _)]
      have h1 : ρ22.character 1 = 2 := by
        change (stdRep 2).character (quotV4Hom 1) = 2
        rw [map_one, stdRep_character]; norm_num
      have hk : ρ22.character ⟨perm4OfFin k, trivial⟩ =
          ((Finset.univ.filter fun i : Fin 3 => quotV4Hom (perm4OfFin k) i = i).card : ℂ) - 1 :=
        stdRep_character 2 (quotV4Hom (perm4OfFin k))
      rw [h1, hk]; linear_combination (1 / 2 : ℂ) * hdk) (cert_s4_22_nonneg hA)
  have heq : d_chi_H (⊤ : Subgroup (Equiv.Perm (Fin 4))) ρ22.character A =
      (1 / 2 : ℂ) * ∑ σ : Equiv.Perm (Fin 4),
        (((Finset.univ.filter fun i : Fin 3 => quotV4Hom σ i = i).card : ℂ) - 1) * permProd A σ := by
    unfold d_chi_H
    have h1 : ρ22.character 1 = 2 := by
      change (stdRep 2).character (quotV4Hom 1) = 2; rw [map_one, stdRep_character]; norm_num
    rw [h1, one_div]
    congr 1
    refine Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun σ => ?_
    change (stdRep 2).character (quotV4Hom σ.1) * _ = _
    rw [stdRep_character]
    rfl
  rwa [heq] at h

private lemma s4_31_211_avg_dominance {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    ((1 / 3 : ℂ) * ∑ σ : alternatingGroup (Fin 4),
        (((Finset.univ.filter fun i : Fin 4 => σ.1 i = i).card : ℂ) - 1) *
          permProd A σ.1).re ≤ A.permanent.re := by
  let ρ31 : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 4))) (Fin 3 → ℂ) :=
    (stdRep 3).comp Subgroup.topEquiv.toMonoidHom
  let ρ211 := twistSign ρ31
  have h1 : (d_chi_H ⊤ ρ31.character A).re ≤ A.permanent.re := by
    refine dominance_of_cert4_int ⊤ ρ31.character cert_s4_31_target cert_s4_31_scale (by decide) ?_
      (cert_s4_31_nonneg hA)
    intro k
    have hd : ∀ k : Fin 24, 3 * cert_s4_31_target k = (cert_s4_31_scale : ℤ) *
        (3 - (((Finset.univ.filter fun i : Fin 4 => perm4OfFin k i = i).card : ℤ) - 1)) := by decide
    have hdk : (3 : ℂ) * (cert_s4_31_target k : ℂ) = (cert_s4_31_scale : ℂ) *
        (3 - (((Finset.univ.filter fun i : Fin 4 => perm4OfFin k i = i).card : ℂ) - 1)) := by
      exact_mod_cast hd k
    rw [dif_pos (Subgroup.mem_top _)]
    have h1' : ρ31.character 1 = 3 := by
      change (stdRep 3).character 1 = 3; rw [stdRep_character]; norm_num
    have hk' : ρ31.character ⟨perm4OfFin k, trivial⟩ =
        ((Finset.univ.filter fun i : Fin 4 => perm4OfFin k i = i).card : ℂ) - 1 :=
      stdRep_character 3 (perm4OfFin k)
    rw [h1', hk']; linear_combination (1 / 3 : ℂ) * hdk
  have h2 : (d_chi_H ⊤ ρ211.character A).re ≤ A.permanent.re := by
    refine dominance_of_cert4_int ⊤ ρ211.character cert_s4_211_target cert_s4_211_scale (by decide) ?_
      (cert_s4_211_nonneg hA)
    intro k
    have hd : ∀ k : Fin 24, 3 * cert_s4_211_target k = (cert_s4_211_scale : ℤ) *
        (3 - (Equiv.Perm.sign (perm4OfFin k) : ℤ) *
          (((Finset.univ.filter fun i : Fin 4 => perm4OfFin k i = i).card : ℤ) - 1)) := by decide
    have hdk : (3 : ℂ) * (cert_s4_211_target k : ℂ) = (cert_s4_211_scale : ℂ) *
        (3 - ((Equiv.Perm.sign (perm4OfFin k) : ℤ) : ℂ) *
          (((Finset.univ.filter fun i : Fin 4 => perm4OfFin k i = i).card : ℂ) - 1)) := by
      exact_mod_cast hd k
    rw [dif_pos (Subgroup.mem_top _)]
    have h1' : ρ211.character 1 = 3 := by
      rw [twistSign_character]
      simp only [Subgroup.coe_one, map_one, Units.val_one, Int.cast_one, one_mul]
      change (stdRep 3).character 1 = 3; rw [stdRep_character]; norm_num
    have hk' : ρ211.character ⟨perm4OfFin k, trivial⟩ =
        ((Equiv.Perm.sign (perm4OfFin k) : ℤ) : ℂ) *
          (((Finset.univ.filter fun i : Fin 4 => perm4OfFin k i = i).card : ℂ) - 1) := by
      rw [twistSign_character]; change _ * (stdRep 3).character (perm4OfFin k) = _; rw [stdRep_character]
    rw [h1', hk']; linear_combination (1 / 3 : ℂ) * hdk
  have havg :
      (1 / 3 : ℂ) * ∑ σ : alternatingGroup (Fin 4),
          (((Finset.univ.filter fun i : Fin 4 => σ.1 i = i).card : ℂ) - 1) * permProd A σ.1 =
        (1 / 2 : ℂ) * (d_chi_H ⊤ ρ31.character A + d_chi_H ⊤ ρ211.character A) := by
    unfold d_chi_H
    have h1a : ρ31.character 1 = 3 := by change (stdRep 3).character 1 = 3; rw [stdRep_character]; norm_num
    have h1b : ρ211.character 1 = 3 := by
      rw [twistSign_character]
      simp only [Subgroup.coe_one, map_one, Units.val_one, Int.cast_one, one_mul]
      change (stdRep 3).character 1 = 3; rw [stdRep_character]; norm_num
    have hsub :
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ ∈ alternatingGroup (Fin 4)),
          (((Finset.univ.filter fun i : Fin 4 => σ i = i).card : ℂ) - 1) * permProd A σ =
        ∑ σ : alternatingGroup (Fin 4),
          (((Finset.univ.filter fun i : Fin 4 => σ.1 i = i).card : ℂ) - 1) * permProd A σ.1 :=
      Finset.sum_subtype _ (fun _ => by simp) _
    rw [Finset.sum_filter] at hsub
    have hs1 : ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 4))), ρ31.character g * permProd A g.1 =
        ∑ σ : Equiv.Perm (Fin 4), ρ31.character ⟨σ, trivial⟩ * permProd A σ :=
      Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ (fun _ => rfl)
    have hs2 : ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 4))), ρ211.character g * permProd A g.1 =
        ∑ σ : Equiv.Perm (Fin 4), ρ211.character ⟨σ, trivial⟩ * permProd A σ :=
      Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ (fun _ => rfl)
    rw [h1a, h1b, ← hsub, hs1, hs2, ← mul_add, ← Finset.sum_add_distrib, ← mul_assoc,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hc1 : ρ31.character ⟨σ, trivial⟩ =
        ((Finset.univ.filter fun i : Fin 4 => σ i = i).card : ℂ) - 1 := stdRep_character 3 σ
    have hc2 : ρ211.character ⟨σ, trivial⟩ = ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (((Finset.univ.filter fun i : Fin 4 => σ i = i).card : ℂ) - 1) := by
      rw [twistSign_character]; change _ * (stdRep 3).character σ = _; rw [stdRep_character]
    rw [hc1, hc2]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [if_pos (by exact hs)]; simp [hs]; ring
    · rw [if_neg (by intro h; change Equiv.Perm.sign σ = 1 at h; rw [hs] at h; exact absurd h (by decide))]
      simp [hs]; ring
  rw [havg]
  have hre : ((1 / 2 : ℂ) * (d_chi_H ⊤ ρ31.character A + d_chi_H ⊤ ρ211.character A)).re =
      ((d_chi_H ⊤ ρ31.character A).re + (d_chi_H ⊤ ρ211.character A).re) / 2 := by
    simp [Complex.mul_re, Complex.add_re]; ring
  rw [hre]; linarith

/-- Complete `A_4` dominance via its 4 irreducible representations (`1, ω, ω̄, std3|_{A_4}`). -/
theorem order4_A4_dominance
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin 4)) V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (d_chi_H (alternatingGroup (Fin 4)) ρ.character A).re ≤ A.permanent.re := by
  let a4Elem : Fin 12 → alternatingGroup (Fin 4)
    | ⟨0, _⟩  => ⟨perm4OfFin 0,  (by decide : Equiv.Perm.sign (perm4OfFin 0) = 1)⟩
    | ⟨1, _⟩  => ⟨perm4OfFin 3,  (by decide : Equiv.Perm.sign (perm4OfFin 3) = 1)⟩
    | ⟨2, _⟩  => ⟨perm4OfFin 4,  (by decide : Equiv.Perm.sign (perm4OfFin 4) = 1)⟩
    | ⟨3, _⟩  => ⟨perm4OfFin 7,  (by decide : Equiv.Perm.sign (perm4OfFin 7) = 1)⟩
    | ⟨4, _⟩  => ⟨perm4OfFin 8,  (by decide : Equiv.Perm.sign (perm4OfFin 8) = 1)⟩
    | ⟨5, _⟩  => ⟨perm4OfFin 11, (by decide : Equiv.Perm.sign (perm4OfFin 11) = 1)⟩
    | ⟨6, _⟩  => ⟨perm4OfFin 12, (by decide : Equiv.Perm.sign (perm4OfFin 12) = 1)⟩
    | ⟨7, _⟩  => ⟨perm4OfFin 15, (by decide : Equiv.Perm.sign (perm4OfFin 15) = 1)⟩
    | ⟨8, _⟩  => ⟨perm4OfFin 16, (by decide : Equiv.Perm.sign (perm4OfFin 16) = 1)⟩
    | ⟨9, _⟩  => ⟨perm4OfFin 19, (by decide : Equiv.Perm.sign (perm4OfFin 19) = 1)⟩
    | ⟨10, _⟩ => ⟨perm4OfFin 20, (by decide : Equiv.Perm.sign (perm4OfFin 20) = 1)⟩
    | ⟨11, _⟩ => ⟨perm4OfFin 23, (by decide : Equiv.Perm.sign (perm4OfFin 23) = 1)⟩
  let a4Idx : alternatingGroup (Fin 4) → Fin 12 := fun g =>
    match (finOfPerm4 g.1).1 with
    | 0 => 0 | 3 => 1 | 4 => 2 | 7 => 3 | 8 => 4 | 11 => 5
    | 12 => 6 | 15 => 7 | 16 => 8 | 19 => 9 | 20 => 10 | _ => 11
  have ha4_left : ∀ i : Fin 12, a4Idx (a4Elem i) = i := by decide
  have ha4_right : ∀ g : alternatingGroup (Fin 4), a4Elem (a4Idx g) = g := by
    intro ⟨σ, hσ⟩
    have hdec : ∀ k : Fin 24, ∀ hk : Equiv.Perm.sign (perm4OfFin k) = 1,
        (a4Elem (a4Idx ⟨perm4OfFin k, hk⟩)).1 = perm4OfFin k := by decide
    have h := hdec (finOfPerm4 σ) (by rwa [perm4OfFin_finOfPerm4])
    apply Subtype.ext
    simpa [perm4OfFin_finOfPerm4] using h
  let eA4 : Fin 12 ≃ alternatingGroup (Fin 4) := ⟨a4Elem, a4Idx, ha4_left, ha4_right⟩
  let cl : alternatingGroup (Fin 4) → Fin 4 := fun g =>
    if g.1 = 1 then 0
    else if g.1 ∈ a4CPlus then 2
    else if g.1⁻¹ ∈ a4CPlus then 3
    else 1
  let rep : Fin 4 → alternatingGroup (Fin 4)
    | 0 => a4Elem 0
    | 1 => a4Elem 3
    | 2 => a4Elem 2
    | 3 => a4Elem 1
  have hconj12 : ∀ i : Fin 12, ∃ j : Fin 12, a4Elem j * a4Elem i * (a4Elem j)⁻¹ = rep (cl (a4Elem i)) := by decide
  have hconj : ∀ g : alternatingGroup (Fin 4), ∃ x, x * g * x⁻¹ = rep (cl g) := by
    intro g
    rcases hconj12 (a4Idx g) with ⟨j, hj⟩
    exact ⟨a4Elem j, by rwa [ha4_right g] at hj⟩
  -- Define `chiA4Omega` as a `MonoidHom`
  have hmul_cplus : ∀ i j : Fin 12,
      (let v (g : alternatingGroup (Fin 4)) : Fin 3 :=
        if g.1 ∈ a4CPlus then 1 else if g.1⁻¹ ∈ a4CPlus then 2 else 0
       (v (a4Elem i) + v (a4Elem j)) = v (a4Elem i * a4Elem j)) := by decide
  let expA4 (g : alternatingGroup (Fin 4)) : Fin 3 :=
    if g.1 ∈ a4CPlus then 1 else if g.1⁻¹ ∈ a4CPlus then 2 else 0
  have hexp_mul : ∀ g h : alternatingGroup (Fin 4), expA4 (g * h) = expA4 g + expA4 h := by
    intro g h
    have h1 := hmul_cplus (a4Idx g) (a4Idx h)
    rw [ha4_right g, ha4_right h] at h1
    exact h1.symm
  let omegaHom : alternatingGroup (Fin 4) →* ℂ :=
    { toFun := chiA4Omega
      map_one' := by
        have h1 : (1 : Equiv.Perm (Fin 4)) ∉ a4CPlus := by decide
        simp [chiA4Omega, h1]
      map_mul' := fun g h => by
        have hch : ∀ x : alternatingGroup (Fin 4), chiA4Omega x = omegaA4 ^ (expA4 x).1 := by
          intro x; dsimp [chiA4Omega, expA4]; split_ifs <;> simp
        have hpow3 : ∀ n : ℕ, omegaA4 ^ n = omegaA4 ^ (n % 3) := fun n => by
          conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, omegaA4_cube, one_pow, one_mul]
        rw [hch (g * h), hch g, hch h, hexp_mul, ← pow_add, Fin.val_add, ← hpow3] }
  let omegaBarHom : alternatingGroup (Fin 4) →* ℂ :=
    { toFun := fun g => chiA4Omega g⁻¹
      map_one' := by simp only [inv_one]; exact omegaHom.map_one
      map_mul' := fun g h => by
        have h1 := omegaHom.map_mul h⁻¹ g⁻¹
        simp only [omegaHom, MonoidHom.coe_mk, OneHom.coe_mk] at h1
        rw [_root_.mul_inv_rev, h1, mul_comm] }
  let dims : Fin 4 → ℕ | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 3
  let ρs : (i : Fin 4) → Representation ℂ (alternatingGroup (Fin 4)) (Fin (dims i) → ℂ)
    | 0 => rep1D (1 : alternatingGroup (Fin 4) →* ℂ)
    | 1 => rep1D omegaHom
    | 2 => rep1D omegaBarHom
    | 3 => (stdRep 3).comp (alternatingGroup (Fin 4)).subtype
  have hcard : Fintype.card (alternatingGroup (Fin 4)) = 12 := by
    rw [← Fintype.card_congr eA4]; simp
  let chA4 : Fin 4 → Fin 12 → ℤ × ℤ
    | 0, _ => (1, 0)
    | 1, k => if (a4Elem k).1 ∈ a4CPlus then (0, 1) else if (a4Elem k).1⁻¹ ∈ a4CPlus then (-1, -1) else (1, 0)
    | 2, k => if (a4Elem k).1 ∈ a4CPlus then (-1, -1) else if (a4Elem k).1⁻¹ ∈ a4CPlus then (0, 1) else (1, 0)
    | 3, k => (((Finset.univ.filter fun m : Fin 4 => (a4Elem k).1 m = m).card : ℤ) - 1, 0)
  have hchA4_eq : ∀ (i : Fin 4) (k : Fin 12), (ρs i).character (a4Elem k) = zOmToC (chA4 i k) := by
    intro i k
    fin_cases i
    · change (rep1D (1 : alternatingGroup (Fin 4) →* ℂ)).character _ = _
      rw [rep1D_character]; simp [chA4, zOmToC]
    · change (rep1D omegaHom).character _ = _
      rw [rep1D_character]
      dsimp only [omegaHom, MonoidHom.coe_mk, OneHom.coe_mk, chiA4Omega, chA4]
      split_ifs
      · simp [zOmToC]
      · simp [zOmToC, omegaA4_sq]; ring
      · simp [zOmToC]
    · change (rep1D omegaBarHom).character _ = _
      rw [rep1D_character]
      dsimp only [omegaBarHom, MonoidHom.coe_mk, OneHom.coe_mk, chiA4Omega, chA4, Subgroup.coe_inv]
      have hdisj : ∀ j : Fin 12, ¬ ((a4Elem j).1 ∈ a4CPlus ∧ (a4Elem j).1⁻¹ ∈ a4CPlus) := by decide
      by_cases hp : (a4Elem k).1 ∈ a4CPlus
      · have hnp : (a4Elem k).1⁻¹ ∉ a4CPlus := fun h => hdisj k ⟨hp, h⟩
        simp [hp, hnp, zOmToC, omegaA4_sq]; ring
      · by_cases hm : (a4Elem k).1⁻¹ ∈ a4CPlus
        · simp [hp, hm, zOmToC]
        · simp [hp, hm, zOmToC]
    · change (stdRep 3).character (a4Elem k).1 = _
      rw [stdRep_character]; simp [chA4, zOmToC]
  have hortho_z : ∀ i j : Fin 4,
      zOmSumList ((List.finRange 12).map fun k => zOmMul (chA4 i k) (chA4 j (a4Idx (a4Elem k)⁻¹))) =
        if i = j then (12, 0) else (0, 0) := by decide
  have hortho : ∀ i j : Fin 4,
      ((Fintype.card (alternatingGroup (Fin 4)) : ℂ)⁻¹) *
        ∑ g : alternatingGroup (Fin 4), (ρs i).character g * (ρs j).character g⁻¹ =
        if i = j then 1 else 0 := by
    intro i j
    rw [hcard, ← Fintype.sum_equiv eA4 _ _ (fun _ => rfl)]
    have hsum : ∑ k : Fin 12, (ρs i).character (a4Elem k) * (ρs j).character (a4Elem k)⁻¹ =
        zOmToC (zOmSumList ((List.finRange 12).map fun k =>
          zOmMul (chA4 i k) (chA4 j (a4Idx (a4Elem k)⁻¹)))) := by
      rw [zOmToC_sumList, List.map_map, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Function.comp_apply, zOmToC_mul, ← hchA4_eq i k, ← hchA4_eq j, ha4_right]
    change (12 : ℂ)⁻¹ * ∑ k : Fin 12, (ρs i).character (a4Elem k) * (ρs j).character (a4Elem k)⁻¹ = _
    rw [hsum, hortho_z i j]
    split_ifs <;> simp [zOmToC]
  obtain ⟨i₀, hi₀⟩ := irrep_character_mem_of_orthonormal_reps cl rep hconj dims ρs hortho ρ
  rw [hi₀]
  fin_cases i₀
  · -- Trivial character of `A_4`: `(per + det) / 2 ≤ per`
    have hdet := s4_det_dominance hA
    have h0 : ∀ g : alternatingGroup (Fin 4), (ρs 0).character g = 1 := fun g => by
      change (rep1D (1 : alternatingGroup (Fin 4) →* ℂ)).character g = 1
      rw [rep1D_character]; rfl
    have havg : d_chi_H (alternatingGroup (Fin 4)) (ρs 0).character A =
        (1 / 2 : ℂ) * (A.permanent +
          ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) * permProd A σ) := by
      unfold d_chi_H
      simp only [h0, inv_one, one_mul]
      have hsub :
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ ∈ alternatingGroup (Fin 4)),
            permProd A σ =
          ∑ σ : alternatingGroup (Fin 4), permProd A σ.1 :=
        Finset.sum_subtype _ (fun _ => by simp) _
      rw [Finset.sum_filter] at hsub
      rw [fintype_sum_congr_inst (i2 := inferInstance) (fun _ => rfl), ← hsub,
        permanent_eq_sum_permProd, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · rw [if_pos (by exact hs)]; simp [hs]; ring
      · rw [if_neg (by intro h; change Equiv.Perm.sign σ = 1 at h; rw [hs] at h; exact absurd h (by decide))]
        simp [hs]
    rw [havg]
    have hre : ((1 / 2 : ℂ) * (A.permanent +
        ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) * permProd A σ)).re =
        (A.permanent.re + (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) * permProd A σ).re) / 2 := by
      simp [Complex.mul_re, Complex.add_re]; ring
    rw [hre]; linarith
  · have heq : (ρs 1).character = chiA4Omega := by
      funext g; change (rep1D omegaHom).character g = _; rw [rep1D_character]; rfl
    rw [heq]; exact a4_omega_dominance hA
  · have heq : (ρs 2).character = fun g => chiA4Omega g⁻¹ := by
      funext g; change (rep1D omegaBarHom).character g = _; rw [rep1D_character]; rfl
    rw [heq]; exact a4_omega_bar_dominance hA
  · have h3 : d_chi_H (alternatingGroup (Fin 4)) (ρs 3).character A =
        (1 / 3 : ℂ) * ∑ σ : alternatingGroup (Fin 4),
          (((Finset.univ.filter fun i : Fin 4 => σ.1 i = i).card : ℂ) - 1) * permProd A σ.1 := by
      unfold d_chi_H
      have h1 : (ρs 3).character 1 = 3 := by
        change (stdRep 3).character 1 = 3; rw [stdRep_character]; norm_num
      rw [h1, one_div]
      congr 1
      exact fintype_sum_congr_inst fun σ => by
        change (stdRep 3).character σ.1 * _ = _; rw [stdRep_character]
    rw [h3]
    exact s4_31_211_avg_dominance hA

/-- Canonical `D_4` subgroup of `S_4` matching `grpD4_list` in `CertsS4.lean`. -/
def canonD4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | σ ∈ grpD4_list}
  one_mem' := by decide
  mul_mem' {a b} ha hb := by
    have hdec : ∀ i j : Fin 24, perm4OfFin i ∈ grpD4_list → perm4OfFin j ∈ grpD4_list →
        perm4OfFin i * perm4OfFin j ∈ grpD4_list := by decide
    have h := hdec (finOfPerm4 a) (finOfPerm4 b) (by rwa [perm4OfFin_finOfPerm4]) (by rwa [perm4OfFin_finOfPerm4])
    simpa [perm4OfFin_finOfPerm4] using h
  inv_mem' {a} ha := by
    have hdec : ∀ i : Fin 24, perm4OfFin i ∈ grpD4_list → (perm4OfFin i)⁻¹ ∈ grpD4_list := by decide
    have h := hdec (finOfPerm4 a) (by rwa [perm4OfFin_finOfPerm4])
    simpa [perm4OfFin_finOfPerm4] using h

private def d4Elem : Fin 8 → canonD4
  | ⟨0, _⟩ => ⟨perm4OfFin 0,  (by decide : perm4OfFin 0 ∈ grpD4_list)⟩   -- 1
  | ⟨1, _⟩ => ⟨perm4OfFin 9,  (by decide : perm4OfFin 9 ∈ grpD4_list)⟩   -- r = (1,2,3,0)
  | ⟨2, _⟩ => ⟨perm4OfFin 16, (by decide : perm4OfFin 16 ∈ grpD4_list)⟩  -- r^2 = (2,3,0,1)
  | ⟨3, _⟩ => ⟨perm4OfFin 18, (by decide : perm4OfFin 18 ∈ grpD4_list)⟩  -- r^3 = (3,0,1,2)
  | ⟨4, _⟩ => ⟨perm4OfFin 14, (by decide : perm4OfFin 14 ∈ grpD4_list)⟩  -- s = (2,1,0,3)
  | ⟨5, _⟩ => ⟨perm4OfFin 7,  (by decide : perm4OfFin 7 ∈ grpD4_list)⟩   -- s*r = (1,0,3,2)
  | ⟨6, _⟩ => ⟨perm4OfFin 5,  (by decide : perm4OfFin 5 ∈ grpD4_list)⟩   -- s*r^2 = (0,3,2,1)
  | ⟨7, _⟩ => ⟨perm4OfFin 23, (by decide : perm4OfFin 23 ∈ grpD4_list)⟩  -- s*r^3 = (3,2,1,0)

private def d4Idx (g : canonD4) : Fin 8 :=
  match (finOfPerm4 g.1).1 with
  | 0 => 0 | 9 => 1 | 16 => 2 | 18 => 3 | 14 => 4 | 7 => 5 | 5 => 6 | _ => 7

private lemma d4Idx_left : ∀ i : Fin 8, d4Idx (d4Elem i) = i := by decide

private lemma d4Idx_right (g : canonD4) : d4Elem (d4Idx g) = g := by
  have hdec : ∀ k : Fin 24, ∀ hk : perm4OfFin k ∈ grpD4_list,
      (d4Elem (d4Idx ⟨perm4OfFin k, hk⟩)).1 = perm4OfFin k := by decide
  have h := hdec (finOfPerm4 g.1) (by rw [perm4OfFin_finOfPerm4]; exact g.2)
  apply Subtype.ext
  simpa [perm4OfFin_finOfPerm4] using h

private def d4Equiv : Fin 8 ≃ canonD4 := ⟨d4Elem, d4Idx, d4Idx_left, d4Idx_right⟩

private lemma card_canonD4 : Fintype.card canonD4 = 8 := by
  rw [← Fintype.card_congr d4Equiv]; simp

/-- Helper: `(rs, ss) ∈ {±1}²` linear character of `canonD4`. -/
private def d4LinHom (rs ss : ℤ) (hrs : rs * rs = 1) (hss : ss * ss = 1) : canonD4 →* ℂ where
  toFun g := (((rs ^ ((d4Idx g).1 % 4) * ss ^ ((d4Idx g).1 / 4) : ℤ)) : ℂ)
  map_one' := by
    have : d4Idx 1 = 0 := by decide
    simp [this]
  map_mul' a b := by
    have hdec : ∀ i j : Fin 8,
        ((d4Idx (d4Elem i * d4Elem j)).1 % 4) % 2 = ((i.1 % 4) + (j.1 % 4)) % 2 ∧
        ((d4Idx (d4Elem i * d4Elem j)).1 / 4) % 2 = ((i.1 / 4) + (j.1 / 4)) % 2 := by decide
    have h := hdec (d4Idx a) (d4Idx b)
    rw [d4Idx_right a, d4Idx_right b] at h
    have hpow : ∀ (x : ℤ), x * x = 1 → ∀ m n : ℕ, m % 2 = n % 2 → x ^ m = x ^ n := by
      intro x hx m n hmn
      have hx2 : x ^ 2 = 1 := by rw [sq]; exact hx
      rw [← Nat.div_add_mod m 2, ← Nat.div_add_mod n 2, hmn, pow_add, pow_add, pow_mul, pow_mul,
        hx2, one_pow, one_pow]
    have h1 : rs ^ ((d4Idx (a * b)).1 % 4) = rs ^ ((d4Idx a).1 % 4 + (d4Idx b).1 % 4) :=
      hpow rs hrs _ _ h.1
    have h2 : ss ^ ((d4Idx (a * b)).1 / 4) = ss ^ ((d4Idx a).1 / 4 + (d4Idx b).1 / 4) :=
      hpow ss hss _ _ h.2
    rw [h1, h2, pow_add, pow_add]
    push_cast; ring

/-- Direct dominance for the 4 linear characters `(±1, ±1)` of `canonD4`. -/
private lemma d4_lin_dominance_pp {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonD4 (d4LinHom 1 1 rfl rfl) A).re ≤ A.permanent.re := by
  refine dominance_of_cert4_int canonD4 (d4LinHom 1 1 rfl rfl) cert_d4_pp_target cert_d4_pp_scale
    (by decide) ?_ (cert_d4_pp_nonneg hA)
  intro k
  have hd : ∀ k : Fin 24, cert_d4_pp_target k = (cert_d4_pp_scale : ℤ) *
      (if perm4OfFin k ∈ grpD4_list then 0 else 1) := by decide
  rw [hd k]; by_cases hm : perm4OfFin k ∈ canonD4
  · have hml : perm4OfFin k ∈ grpD4_list := hm
    rw [dif_pos hm, if_pos hml]; simp [d4LinHom]
  · have hml : perm4OfFin k ∉ grpD4_list := hm
    rw [dif_neg hm, if_neg hml]; simp

private lemma d4_lin_dominance_pm {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonD4 (d4LinHom 1 (-1) rfl rfl) A).re ≤ A.permanent.re := by
  refine dominance_of_cert4_int canonD4 (d4LinHom 1 (-1) rfl rfl) cert_d4_pm_target cert_d4_pm_scale
    (by decide) ?_ (cert_d4_pm_nonneg hA)
  intro k
  have hd : ∀ k : Fin 24, cert_d4_pm_target k = (cert_d4_pm_scale : ℤ) *
      (if h : perm4OfFin k ∈ grpD4_list then
        1 - ((-1 : ℤ) ^ ((d4Idx ⟨perm4OfFin k, h⟩).1 / 4)) else 1) := by decide
  rw [hd k]; by_cases hm : perm4OfFin k ∈ canonD4
  · have hml : perm4OfFin k ∈ grpD4_list := hm
    rw [dif_pos hm, dif_pos hml]
    simp [d4LinHom, show d4Idx 1 = 0 by decide]
  · have hml : perm4OfFin k ∉ grpD4_list := hm
    rw [dif_neg hm, dif_neg hml]; simp

private lemma d4_lin_dominance_mp {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonD4 (d4LinHom (-1) 1 rfl rfl) A).re ≤ A.permanent.re := by
  refine dominance_of_cert4_int canonD4 (d4LinHom (-1) 1 rfl rfl) cert_d4_mp_target cert_d4_mp_scale
    (by decide) ?_ (cert_d4_mp_nonneg hA)
  intro k
  have hd : ∀ k : Fin 24, cert_d4_mp_target k = (cert_d4_mp_scale : ℤ) *
      (if h : perm4OfFin k ∈ grpD4_list then
        1 - ((-1 : ℤ) ^ ((d4Idx ⟨perm4OfFin k, h⟩).1 % 4)) else 1) := by decide
  rw [hd k]; by_cases hm : perm4OfFin k ∈ canonD4
  · have hml : perm4OfFin k ∈ grpD4_list := hm
    rw [dif_pos hm, dif_pos hml]
    simp [d4LinHom, show d4Idx 1 = 0 by decide]
  · have hml : perm4OfFin k ∉ grpD4_list := hm
    rw [dif_neg hm, dif_neg hml]; simp

private lemma d4_lin_dominance_mm {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonD4 (d4LinHom (-1) (-1) rfl rfl) A).re ≤ A.permanent.re := by
  refine dominance_of_cert4_int canonD4 (d4LinHom (-1) (-1) rfl rfl) cert_d4_mm_target cert_d4_mm_scale
    (by decide) ?_ (cert_d4_mm_nonneg hA)
  intro k
  have hd : ∀ k : Fin 24, cert_d4_mm_target k = (cert_d4_mm_scale : ℤ) *
      (if h : perm4OfFin k ∈ grpD4_list then
        1 - ((-1 : ℤ) ^ ((d4Idx ⟨perm4OfFin k, h⟩).1 % 4) * (-1 : ℤ) ^ ((d4Idx ⟨perm4OfFin k, h⟩).1 / 4))
      else 1) := by decide
  rw [hd k]; by_cases hm : perm4OfFin k ∈ canonD4
  · have hml : perm4OfFin k ∈ grpD4_list := hm
    rw [dif_pos hm, dif_pos hml]
    simp [d4LinHom, show d4Idx 1 = 0 by decide]
  · have hml : perm4OfFin k ∉ grpD4_list := hm
    rw [dif_neg hm, dif_neg hml]; simp

/-- Helper: 4×4 diagonal dominance `(A 0 0 * A 1 1 * A 2 2 * A 3 3).re ≤ A.permanent.re`. -/
lemma order4_diag_le_permanent {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (A 0 0 * A 1 1 * A 2 2 * A 3 3).re ≤ A.permanent.re := by
  have h1 := lieb_block_1_3 hA
  have h2 := order3_diag_le_permanent (hA.submatrix Fin.succ)
  have h0_nn := psd_diag_re_nonneg hA 0
  have h0_im := psd_diag_im_eq_zero hA 0
  have h1_im := psd_diag_im_eq_zero hA 1
  have h2_im := psd_diag_im_eq_zero hA 2
  have h3_im := psd_diag_im_eq_zero hA 3
  have hp_im := permanent_im_eq_zero (hA.submatrix Fin.succ).isHermitian
  have hl : (A 0 0 * A 1 1 * A 2 2 * A 3 3).re = (A 0 0).re * (A 1 1 * A 2 2 * A 3 3).re := by
    simp [Complex.mul_re, h0_im, h1_im, h2_im, h3_im]; ring
  have hr : (A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent).re =
      (A 0 0).re * (A.submatrix Fin.succ Fin.succ).permanent.re := by
    simp [Complex.mul_re, h0_im, hp_im]
  have hsub : A.submatrix Fin.succ Fin.succ 0 0 * A.submatrix Fin.succ Fin.succ 1 1 *
      A.submatrix Fin.succ Fin.succ 2 2 = A 1 1 * A 2 2 * A 3 3 := rfl
  rw [hsub] at h2
  rw [hl]; rw [hr] at h1
  exact le_trans (mul_le_mul_of_nonneg_left h2 h0_nn) h1

/-- Complete `canonD4` dominance via its 5 irreducible representations (`++, +-, -+, --, 2D`). -/
theorem order4_D4_dominance
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonD4 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonD4 ρ.character A).re ≤ A.permanent.re := by
  let cl : canonD4 → Fin 5 := fun g =>
    match (d4Idx g).1 with
    | 0 => 0 | 2 => 1 | 1 | 3 => 2 | 4 | 6 => 3 | _ => 4
  let rep : Fin 5 → canonD4
    | 0 => d4Elem 0 | 1 => d4Elem 2 | 2 => d4Elem 1 | 3 => d4Elem 4 | 4 => d4Elem 5
  have hconj8 : ∀ i : Fin 8, ∃ j : Fin 8, d4Elem j * d4Elem i * (d4Elem j)⁻¹ = rep (cl (d4Elem i)) := by decide
  have hconj : ∀ g : canonD4, ∃ x, x * g * x⁻¹ = rep (cl g) := by
    intro g; rcases hconj8 (d4Idx g) with ⟨j, hj⟩
    exact ⟨d4Elem j, by rwa [d4Idx_right g] at hj⟩
  -- Explicit 2×2 integer representation of `D_4`
  let mat2Int : Fin 8 → Matrix (Fin 2) (Fin 2) ℤ
    | ⟨0, _⟩ => ![![1, 0], ![0, 1]]
    | ⟨1, _⟩ => ![![0, -1], ![1, 0]]
    | ⟨2, _⟩ => ![![-1, 0], ![0, -1]]
    | ⟨3, _⟩ => ![![0, 1], ![-1, 0]]
    | ⟨4, _⟩ => ![![1, 0], ![0, -1]]
    | ⟨5, _⟩ => ![![0, -1], ![-1, 0]]
    | ⟨6, _⟩ => ![![-1, 0], ![0, 1]]
    | ⟨7, _⟩ => ![![0, 1], ![1, 0]]
  have hmat2_mul : ∀ i j : Fin 8, mat2Int (d4Idx (d4Elem i * d4Elem j)) = mat2Int i * mat2Int j := by decide
  let hom2 : canonD4 →* Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun g => (mat2Int (d4Idx g)).map (Int.cast : ℤ → ℂ)
      map_one' := by
        have : d4Idx 1 = 0 := by decide
        rw [this]; ext i j; fin_cases i <;> fin_cases j <;> simp [mat2Int, Matrix.map]
      map_mul' := fun a b => by
        have h := hmat2_mul (d4Idx a) (d4Idx b)
        rw [d4Idx_right a, d4Idx_right b] at h
        rw [h]; ext i j
        simp [Matrix.mul_apply, Fin.sum_univ_two] }
  let dims : Fin 5 → ℕ | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2
  let ρs : (i : Fin 5) → Representation ℂ canonD4 (Fin (dims i) → ℂ)
    | 0 => rep1D (d4LinHom 1 1 rfl rfl)
    | 1 => rep1D (d4LinHom 1 (-1) rfl rfl)
    | 2 => rep1D (d4LinHom (-1) 1 rfl rfl)
    | 3 => rep1D (d4LinHom (-1) (-1) rfl rfl)
    | 4 => repOfMatrixHom hom2
  let chD4 : Fin 5 → Fin 8 → ℤ
    | 0, _ => 1
    | 1, k => (-1 : ℤ) ^ (k.1 / 4)
    | 2, k => (-1 : ℤ) ^ (k.1 % 4)
    | 3, k => (-1 : ℤ) ^ (k.1 % 4) * (-1 : ℤ) ^ (k.1 / 4)
    | 4, k => (mat2Int k).trace
  have hchD4_eq : ∀ (i : Fin 5) (k : Fin 8), (ρs i).character (d4Elem k) = (chD4 i k : ℂ) := by
    intro i k
    fin_cases i
    · change (rep1D (d4LinHom 1 1 rfl rfl)).character _ = _
      rw [rep1D_character]; simp [d4LinHom, chD4]
    · change (rep1D (d4LinHom 1 (-1) rfl rfl)).character _ = _
      rw [rep1D_character]; simp [d4LinHom, d4Idx_left, chD4]
    · change (rep1D (d4LinHom (-1) 1 rfl rfl)).character _ = _
      rw [rep1D_character]; simp [d4LinHom, d4Idx_left, chD4]
    · change (rep1D (d4LinHom (-1) (-1) rfl rfl)).character _ = _
      rw [rep1D_character]; simp [d4LinHom, d4Idx_left, chD4]
    · change (repOfMatrixHom hom2).character (d4Elem k) = _
      rw [repOfMatrixHom_character]
      simp [hom2, d4Idx_left, chD4, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hortho_int : ∀ i j : Fin 5,
      ∑ k : Fin 8, chD4 i k * chD4 j (d4Idx (d4Elem k)⁻¹) = if i = j then 8 else 0 := by decide
  have hortho : ∀ i j : Fin 5,
      ((Fintype.card canonD4 : ℂ)⁻¹) *
        ∑ g : canonD4, (ρs i).character g * (ρs j).character g⁻¹ =
        if i = j then 1 else 0 := by
    intro i j
    rw [card_canonD4, ← Fintype.sum_equiv d4Equiv _ _ (fun _ => rfl)]
    have hsum : ∑ k : Fin 8, (ρs i).character (d4Elem k) * (ρs j).character (d4Elem k)⁻¹ =
        ((∑ k : Fin 8, chD4 i k * chD4 j (d4Idx (d4Elem k)⁻¹) : ℤ) : ℂ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : (ρs j).character (d4Elem k)⁻¹ = (chD4 j (d4Idx (d4Elem k)⁻¹) : ℂ) := by
        conv_lhs => rw [← d4Idx_right (d4Elem k)⁻¹]
        exact hchD4_eq j (d4Idx (d4Elem k)⁻¹)
      rw [hchD4_eq i k, h2, Int.cast_mul]
    change (8 : ℂ)⁻¹ * ∑ k : Fin 8, (ρs i).character (d4Elem k) * (ρs j).character (d4Elem k)⁻¹ = _
    rw [hsum, hortho_int i j]
    split_ifs <;> norm_num
  obtain ⟨i₀, hi₀⟩ := irrep_character_mem_of_orthonormal_reps cl rep hconj dims ρs hortho ρ
  rw [hi₀]
  fin_cases i₀
  · have heq : (ρs 0).character = d4LinHom 1 1 rfl rfl := by
      funext g; change (rep1D _).character g = _; rw [rep1D_character]
    rw [heq]; exact d4_lin_dominance_pp hA
  · have heq : (ρs 1).character = d4LinHom 1 (-1) rfl rfl := by
      funext g; change (rep1D _).character g = _; rw [rep1D_character]
    rw [heq]; exact d4_lin_dominance_pm hA
  · have heq : (ρs 2).character = d4LinHom (-1) 1 rfl rfl := by
      funext g; change (rep1D _).character g = _; rw [rep1D_character]
    rw [heq]; exact d4_lin_dominance_mp hA
  · have heq : (ρs 3).character = d4LinHom (-1) (-1) rfl rfl := by
      funext g; change (rep1D _).character g = _; rw [rep1D_character]
    rw [heq]; exact d4_lin_dominance_mm hA
  · -- 2D irrep of `D_4`: `A_{00}A_{11}A_{22}A_{33} - |A_{02}|^2 |A_{13}|^2 ≤ A_{00}A_{11}A_{22}A_{33} ≤ per(A)`
    have heq : d_chi_H canonD4 (ρs 4).character A =
        A 0 0 * A 1 1 * A 2 2 * A 3 3 - (A 0 2 * A 2 0) * (A 1 3 * A 3 1) := by
      unfold d_chi_H
      have h1 : (ρs 4).character 1 = 2 := by
        rw [show (1 : canonD4) = d4Elem 0 by decide, hchD4_eq 4 0]
        simp [chD4, mat2Int, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      rw [h1, ← Fintype.sum_equiv d4Equiv _ _ (fun _ => rfl), Fin.sum_univ_eight]
      simp only [d4Equiv, Equiv.coe_fn_mk, hchD4_eq 4, chD4, mat2Int, Matrix.trace, Matrix.diag,
        Fin.sum_univ_two]
      have hp0 : permProd A (d4Elem 0).1 = A 0 0 * A 1 1 * A 2 2 * A 3 3 := by
        simp [d4Elem, perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four]
      have hp2 : permProd A (d4Elem 2).1 = (A 0 2 * A 2 0) * (A 1 3 * A 3 1) := by
        simp [d4Elem, perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four]; ring
      rw [hp0, hp2]; norm_num; ring
    have h20 : A 2 0 = star (A 0 2) := (hA.isHermitian.apply 2 0).symm
    have h31 : A 3 1 = star (A 1 3) := (hA.isHermitian.apply 3 1).symm
    have hnn : 0 ≤ ((A 0 2 * A 2 0) * (A 1 3 * A 3 1)).re := by
      rw [h20, h31]
      have h1 : A 0 2 * star (A 0 2) = ((Complex.normSq (A 0 2) : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [Complex.mul_re, Complex.normSq_apply]
        · simp [Complex.mul_im]; ring
      have h2 : A 1 3 * star (A 1 3) = ((Complex.normSq (A 1 3) : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [Complex.mul_re, Complex.normSq_apply]
        · simp [Complex.mul_im]; ring
      rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    rw [heq, Complex.sub_re]
    linarith [order4_diag_le_permanent hA]

private def v4nList : List (Equiv.Perm (Fin 4)) :=
  [perm4OfFin 0, perm4OfFin 7, perm4OfFin 16, perm4OfFin 23]

/-- Canonical normal Klein-4 subgroup `V_4^n = {1, (0 1)(2 3), (0 2)(1 3), (0 3)(1 2)} ≤ canonD4`. -/
def canonV4n : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {perm4OfFin 0, perm4OfFin 7, perm4OfFin 16, perm4OfFin 23}
  one_mem' := by left; decide
  mul_mem' {a b} ha hb := by
    have hdec : ∀ i j : Fin 24,
        perm4OfFin i ∈ v4nList → perm4OfFin j ∈ v4nList →
        perm4OfFin i * perm4OfFin j ∈ v4nList := by decide
    have hm : ∀ σ : Equiv.Perm (Fin 4),
        σ ∈ ({perm4OfFin 0, perm4OfFin 7, perm4OfFin 16, perm4OfFin 23} : Set _) ↔ σ ∈ v4nList := by
      intro σ; simp [v4nList]
    have h := hdec (finOfPerm4 a) (finOfPerm4 b)
      ((hm a).mp ha |> fun h' => by rwa [perm4OfFin_finOfPerm4])
      ((hm b).mp hb |> fun h' => by rwa [perm4OfFin_finOfPerm4])
    rw [perm4OfFin_finOfPerm4, perm4OfFin_finOfPerm4] at h
    exact (hm _).mpr h
  inv_mem' {a} ha := by
    have hdec : ∀ i : Fin 24, perm4OfFin i ∈ v4nList → (perm4OfFin i)⁻¹ ∈ v4nList := by decide
    have hm : ∀ σ : Equiv.Perm (Fin 4),
        σ ∈ ({perm4OfFin 0, perm4OfFin 7, perm4OfFin 16, perm4OfFin 23} : Set _) ↔ σ ∈ v4nList := by
      intro σ; simp [v4nList]
    have h := hdec (finOfPerm4 a) ((hm a).mp ha |> fun h' => by rwa [perm4OfFin_finOfPerm4])
    rw [perm4OfFin_finOfPerm4] at h
    exact (hm _).mpr h

/-- Trivial character of `V_4^n`: `1 + S_{2,2} = (1/6) per + (1/6) det + (2/3) d_{(2,2)}^{S_4} ≤ per`. -/
private lemma v4n_triv_dominance {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (permProd A (perm4OfFin 0) + permProd A (perm4OfFin 7) +
      permProd A (perm4OfFin 16) + permProd A (perm4OfFin 23)).re ≤ A.permanent.re := by
  have hdet := s4_det_dominance hA
  have h22 := s4_22_dominance hA
  have hid :
      permProd A (perm4OfFin 0) + permProd A (perm4OfFin 7) +
        permProd A (perm4OfFin 16) + permProd A (perm4OfFin 23) =
      (1 / 6 : ℂ) * A.permanent +
      (1 / 6 : ℂ) * (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) * permProd A σ) +
      (2 / 3 : ℂ) * ((1 / 2 : ℂ) * ∑ σ : Equiv.Perm (Fin 4),
        (((Finset.univ.filter fun i : Fin 3 => quotV4Hom σ i = i).card : ℂ) - 1) * permProd A σ) := by
    have hs1 : ∑ σ : Equiv.Perm (Fin 4), permProd A σ = ∑ k : Fin 24, permProd A (perm4OfFin k) :=
      (Fintype.sum_equiv perm4Equiv _ _ (fun _ => rfl)).symm
    have hs2 : ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) * permProd A σ =
        ∑ k : Fin 24, ((Equiv.Perm.sign (perm4OfFin k) : ℤ) : ℂ) * permProd A (perm4OfFin k) :=
      (Fintype.sum_equiv perm4Equiv _ _ (fun _ => rfl)).symm
    have hs3 : ∑ σ : Equiv.Perm (Fin 4),
          (((Finset.univ.filter fun i : Fin 3 => quotV4Hom σ i = i).card : ℂ) - 1) * permProd A σ =
        ∑ k : Fin 24,
          (((Finset.univ.filter fun i : Fin 3 => quotV4Hom (perm4OfFin k) i = i).card : ℂ) - 1) *
            permProd A (perm4OfFin k) :=
      (Fintype.sum_equiv perm4Equiv _ _ (fun _ => rfl)).symm
    have hcoef : ∀ k : Fin 24,
        (1 / 6 : ℂ) + (1 / 6 : ℂ) * ((Equiv.Perm.sign (perm4OfFin k) : ℤ) : ℂ) +
        (1 / 3 : ℂ) * (((Finset.univ.filter fun i : Fin 3 => quotV4Hom (perm4OfFin k) i = i).card : ℂ) - 1) =
        if k ∈ ({0, 7, 16, 23} : Finset (Fin 24)) then 1 else 0 := by
      intro k
      have hint : ∀ k : Fin 24,
          1 + (Equiv.Perm.sign (perm4OfFin k) : ℤ) +
          2 * (((Finset.univ.filter fun i : Fin 3 => quotV4Hom (perm4OfFin k) i = i).card : ℤ) - 1) =
          if k ∈ ({0, 7, 16, 23} : Finset (Fin 24)) then 6 else 0 := by decide
      have hc : (1 : ℂ) + ((Equiv.Perm.sign (perm4OfFin k) : ℤ) : ℂ) +
          2 * (((Finset.univ.filter fun i : Fin 3 => quotV4Hom (perm4OfFin k) i = i).card : ℂ) - 1) =
          if k ∈ ({0, 7, 16, 23} : Finset (Fin 24)) then 6 else 0 := by
        have hk := congr_arg (Int.cast : ℤ → ℂ) (hint k)
        split_ifs at hk ⊢ <;> simpa using hk
      split_ifs at hc ⊢ <;> linear_combination (1 / 6 : ℂ) * hc
    have hrhs :
        (1 / 6 : ℂ) * ∑ k : Fin 24, permProd A (perm4OfFin k) +
        (1 / 6 : ℂ) * ∑ k : Fin 24, ((Equiv.Perm.sign (perm4OfFin k) : ℤ) : ℂ) * permProd A (perm4OfFin k) +
        (2 / 3 : ℂ) * ((1 / 2 : ℂ) * ∑ k : Fin 24,
          (((Finset.univ.filter fun i : Fin 3 => quotV4Hom (perm4OfFin k) i = i).card : ℂ) - 1) *
            permProd A (perm4OfFin k)) =
        ∑ k : Fin 24, (if k ∈ ({0, 7, 16, 23} : Finset (Fin 24)) then (1 : ℂ) else 0) *
          permProd A (perm4OfFin k) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hcoef k]; ring
    rw [permanent_eq_sum_permProd, hs1, hs2, hs3, hrhs]
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
      show Finset.univ.filter (fun k : Fin 24 => k ∈ ({0, 7, 16, 23} : Finset (Fin 24))) =
        {0, 7, 16, 23} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    ring
  have hre : (permProd A (perm4OfFin 0) + permProd A (perm4OfFin 7) +
      permProd A (perm4OfFin 16) + permProd A (perm4OfFin 23)).re =
    (1 / 6 : ℝ) * A.permanent.re +
    (1 / 6 : ℝ) * (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) * permProd A σ).re +
    (2 / 3 : ℝ) * ((1 / 2 : ℂ) * ∑ σ : Equiv.Perm (Fin 4),
      (((Finset.univ.filter fun i : Fin 3 => quotV4Hom σ i = i).card : ℂ) - 1) * permProd A σ).re := by
    rw [hid]
    simp only [Complex.add_re]
    have h16 : (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) := by norm_num
    have h23 : (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by norm_num
    rw [h16, h23, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rw [hre]; linarith

/-- Helper: every `σ ∈ V_4^n` has real nonnegative `permProd A σ`. -/
private lemma permProd_v4n_nonneg {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef)
    {σ : Equiv.Perm (Fin 4)} (hσ : σ ∈ canonV4n) :
    0 ≤ (permProd A σ).re ∧ (permProd A σ).im = 0 := by
  have hreal_prod : ∀ i j : Fin 4, ∃ r : ℝ, 0 ≤ r ∧ A i j * A j i = (r : ℂ) := by
    intro i j
    refine ⟨Complex.normSq (A i j), Complex.normSq_nonneg _, ?_⟩
    rw [(hA.isHermitian.apply j i).symm]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.normSq_apply]
    · simp [Complex.mul_im]; ring
  have hdiag : ∀ i : Fin 4, ∃ r : ℝ, 0 ≤ r ∧ A i i = (r : ℂ) := fun i =>
    ⟨(A i i).re, psd_diag_re_nonneg hA i, by apply Complex.ext <;> simp [psd_diag_im_eq_zero hA i]⟩
  rcases hσ with rfl | rfl | rfl | rfl
  · rcases hdiag 0 with ⟨a, ha, hae⟩; rcases hdiag 1 with ⟨b, hb, hbe⟩
    rcases hdiag 2 with ⟨c, hc, hce⟩; rcases hdiag 3 with ⟨d, hd, hde⟩
    have hp : permProd A (perm4OfFin 0) = ((a * b * c * d : ℝ) : ℂ) := by
      simp [perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four, hae, hbe, hce, hde]
    rw [hp, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by positivity, rfl⟩
  · rcases hreal_prod 0 1 with ⟨a, ha, hae⟩; rcases hreal_prod 2 3 with ⟨b, hb, hbe⟩
    have hp : permProd A (perm4OfFin 7) = ((a * b : ℝ) : ℂ) := by
      have : permProd A (perm4OfFin 7) = (A 0 1 * A 1 0) * (A 2 3 * A 3 2) := by
        simp [perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four]; ring
      rw [this, hae, hbe, Complex.ofReal_mul]
    rw [hp, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by positivity, rfl⟩
  · rcases hreal_prod 0 2 with ⟨a, ha, hae⟩; rcases hreal_prod 1 3 with ⟨b, hb, hbe⟩
    have hp : permProd A (perm4OfFin 16) = ((a * b : ℝ) : ℂ) := by
      have : permProd A (perm4OfFin 16) = (A 0 2 * A 2 0) * (A 1 3 * A 3 1) := by
        simp [perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four]; ring
      rw [this, hae, hbe, Complex.ofReal_mul]
    rw [hp, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by positivity, rfl⟩
  · rcases hreal_prod 0 3 with ⟨a, ha, hae⟩; rcases hreal_prod 1 2 with ⟨b, hb, hbe⟩
    have hp : permProd A (perm4OfFin 23) = ((a * b : ℝ) : ℂ) := by
      have : permProd A (perm4OfFin 23) = (A 0 3 * A 3 0) * (A 1 2 * A 2 1) := by
        simp [perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four]; ring
      rw [this, hae, hbe, Complex.ofReal_mul]
    rw [hp, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by positivity, rfl⟩

/-- Complete `canonV4n` dominance (all 4 irreps at once via central involutions + `v4n_triv_dominance`). -/
theorem order4_V4n_dominance
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonV4n V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonV4n ρ.character A).re ≤ A.permanent.re := by
  have hdim_ne : ρ.character 1 ≠ 0 := by
    rw [Representation.char_one]
    exact Nat.cast_ne_zero.mpr (finrank_pos_of_isIrreducible ρ).ne'
  have hterm_le : ∀ g : canonV4n, ((ρ.character 1)⁻¹ * (ρ.character g * permProd A g.1)).re ≤
      (permProd A g.1).re := by
    intro g
    have hg_center : g ∈ Submonoid.center canonV4n := by
      rw [Submonoid.mem_center_iff]; intro h; apply Subtype.ext
      rcases g with ⟨g, hg⟩; rcases h with ⟨h, hh⟩
      rcases hg with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;> decide
    have hg2 : g * g = 1 := by
      rcases g with ⟨g, hg⟩; apply Subtype.ext
      rcases hg with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨c, hc_pm, hc_char, _⟩ := central_involution_character ρ hg_center hg2
    have hcg : ρ.character g = c * ρ.character 1 := by simpa using hc_char 1
    have hcancel : (ρ.character 1)⁻¹ * (ρ.character g * permProd A g.1) = c * permProd A g.1 := by
      rw [hcg]; field_simp [hdim_ne]
    rw [hcancel]
    have hnn := (permProd_v4n_nonneg hA g.2).1
    rcases hc_pm with rfl | rfl
    · simp
    · simp; linarith
  have hle_sum : (d_chi_H canonV4n ρ.character A).re ≤ ∑ g : canonV4n, (permProd A g.1).re := by
    unfold d_chi_H
    rw [Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_le_sum fun g _ => hterm_le g
  have hsum_eq : ∑ g : canonV4n, (permProd A g.1).re =
      (permProd A (perm4OfFin 0) + permProd A (perm4OfFin 7) +
        permProd A (perm4OfFin 16) + permProd A (perm4OfFin 23)).re := by
    let e4 : Fin 4 ≃ canonV4n :=
      { toFun := fun i => match i with
          | 0 => ⟨perm4OfFin 0, Or.inl rfl⟩
          | 1 => ⟨perm4OfFin 7, Or.inr (Or.inl rfl)⟩
          | 2 => ⟨perm4OfFin 16, Or.inr (Or.inr (Or.inl rfl))⟩
          | 3 => ⟨perm4OfFin 23, Or.inr (Or.inr (Or.inr rfl))⟩
        invFun := fun g =>
          if g.1 = perm4OfFin 0 then 0
          else if g.1 = perm4OfFin 7 then 1
          else if g.1 = perm4OfFin 16 then 2 else 3
        left_inv := by decide
        right_inv := fun g => by
          rcases g with ⟨σ, hσ⟩
          rcases hσ with rfl | rfl | rfl | rfl <;> (apply Subtype.ext; decide) }
    rw [← Fintype.sum_equiv e4 _ _ (fun _ => rfl), Fin.sum_univ_four]
    simp [e4, Complex.add_re]
  linarith [v4n_triv_dominance hA]

private def c4List : List (Equiv.Perm (Fin 4)) :=
  [perm4OfFin 0, perm4OfFin 9, perm4OfFin 16, perm4OfFin 18]

/-- Canonical `C_4 = ⟨(1, 2, 3, 0)⟩ ≤ canonD4`. -/
def canonC4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {perm4OfFin 0, perm4OfFin 9, perm4OfFin 16, perm4OfFin 18}
  one_mem' := by left; decide
  mul_mem' {a b} ha hb := by
    have hdec : ∀ i j : Fin 24,
        perm4OfFin i ∈ c4List → perm4OfFin j ∈ c4List →
        perm4OfFin i * perm4OfFin j ∈ c4List := by decide
    have hm : ∀ σ : Equiv.Perm (Fin 4),
        σ ∈ ({perm4OfFin 0, perm4OfFin 9, perm4OfFin 16, perm4OfFin 18} : Set _) ↔ σ ∈ c4List := by
      intro σ; simp [c4List]
    have h := hdec (finOfPerm4 a) (finOfPerm4 b)
      ((hm a).mp ha |> fun h' => by rwa [perm4OfFin_finOfPerm4])
      ((hm b).mp hb |> fun h' => by rwa [perm4OfFin_finOfPerm4])
    rw [perm4OfFin_finOfPerm4, perm4OfFin_finOfPerm4] at h
    exact (hm _).mpr h
  inv_mem' {a} ha := by
    have hdec : ∀ i : Fin 24, perm4OfFin i ∈ c4List → (perm4OfFin i)⁻¹ ∈ c4List := by decide
    have hm : ∀ σ : Equiv.Perm (Fin 4),
        σ ∈ ({perm4OfFin 0, perm4OfFin 9, perm4OfFin 16, perm4OfFin 18} : Set _) ↔ σ ∈ c4List := by
      intro σ; simp [c4List]
    have h := hdec (finOfPerm4 a) ((hm a).mp ha |> fun h' => by rwa [perm4OfFin_finOfPerm4])
    rw [perm4OfFin_finOfPerm4] at h
    exact (hm _).mpr h

private def zIToC (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
private def zIMul (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)
private def zISumList : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | p :: ps => let s := zISumList ps; (p.1 + s.1, p.2 + s.2)

private lemma zIToC_mul (p q : ℤ × ℤ) : zIToC (zIMul p q) = zIToC p * zIToC q := by
  dsimp [zIToC, zIMul]; push_cast
  linear_combination -(p.2 : ℂ) * (q.2 : ℂ) * Complex.I_sq

private lemma zIToC_sumList (l : List (ℤ × ℤ)) : zIToC (zISumList l) = (l.map zIToC).sum := by
  induction l with
  | nil => simp [zISumList, zIToC]
  | cons p ps ih =>
    simp only [zISumList, List.map_cons, List.sum_cons, ← ih, zIToC, Int.cast_add]; ring

/-- Complete `canonC4` dominance via its 4 1D characters (`D_4` averages for `χ_0, χ_2`;
exact `Complex.normSq` AM-GM ≤ `V_4^n` for `χ_1, χ_3`). -/
theorem order4_C4_dominance
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ canonC4 V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonC4 ρ.character A).re ≤ A.permanent.re := by
  let c4Elem : Fin 4 → canonC4
    | 0 => ⟨perm4OfFin 0, Or.inl rfl⟩
    | 1 => ⟨perm4OfFin 9, Or.inr (Or.inl rfl)⟩
    | 2 => ⟨perm4OfFin 16, Or.inr (Or.inr (Or.inl rfl))⟩
    | 3 => ⟨perm4OfFin 18, Or.inr (Or.inr (Or.inr rfl))⟩
  let c4Idx (g : canonC4) : Fin 4 :=
    if g.1 = perm4OfFin 0 then 0
    else if g.1 = perm4OfFin 9 then 1
    else if g.1 = perm4OfFin 16 then 2 else 3
  have hc4_left : ∀ i : Fin 4, c4Idx (c4Elem i) = i := by decide
  have hc4_right : ∀ g : canonC4, c4Elem (c4Idx g) = g := fun ⟨σ, hσ⟩ => by
    rcases hσ with rfl | rfl | rfl | rfl <;> (apply Subtype.ext; decide)
  let eC4 : Fin 4 ≃ canonC4 := ⟨c4Elem, c4Idx, hc4_left, hc4_right⟩
  have hcard : Fintype.card canonC4 = 4 := by rw [← Fintype.card_congr eC4]; simp
  have hmul_idx : ∀ i j : Fin 4, c4Idx (c4Elem i * c4Elem j) = i + j := by decide
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  have hpow4 : ∀ n : ℕ, Complex.I ^ n = Complex.I ^ (n % 4) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hI4, one_pow, one_mul]
  let powI (m : Fin 4) : canonC4 →* ℂ :=
    { toFun := fun g => Complex.I ^ (m.1 * (c4Idx g).1)
      map_one' := by
        have h1 : c4Idx 1 = 0 := by decide
        simp [h1]
      map_mul' := fun a b => by
        have h := hmul_idx (c4Idx a) (c4Idx b)
        rw [hc4_right a, hc4_right b] at h
        rw [h, ← pow_add, ← mul_add, Fin.val_add]
        have hmod : (m.1 * ((c4Idx a).1 + (c4Idx b).1)) % 4 =
            (m.1 * (((c4Idx a).1 + (c4Idx b).1) % 4)) % 4 := by simp [Nat.mul_mod]
        rw [hpow4 (m.1 * (((c4Idx a).1 + (c4Idx b).1) % 4)), ← hmod, ← hpow4] }
  let ρs : (m : Fin 4) → Representation ℂ canonC4 (Fin 1 → ℂ) := fun m => rep1D (powI m)
  let chC4 : Fin 4 → Fin 4 → ℤ × ℤ := fun m k =>
    match (m.1 * k.1) % 4 with | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 0) | _ => (0, -1)
  have hchC4_eq : ∀ (m k : Fin 4), (ρs m).character (c4Elem k) = zIToC (chC4 m k) := by
    intro m k
    simp only [ρs, rep1D_character, powI, MonoidHom.coe_mk, OneHom.coe_mk, hc4_left, chC4]
    rw [hpow4]
    have hlt : (m.1 * k.1) % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases (m.1 * k.1) % 4 <;> simp [zIToC, pow_succ]
  have hortho_z : ∀ i j : Fin 4,
      zISumList ((List.finRange 4).map fun k => zIMul (chC4 i k) (chC4 j (c4Idx (c4Elem k)⁻¹))) =
        if i = j then (4, 0) else (0, 0) := by decide
  have hortho : ∀ i j : Fin 4,
      ((Fintype.card canonC4 : ℂ)⁻¹) *
        ∑ g : canonC4, (ρs i).character g * (ρs j).character g⁻¹ = if i = j then 1 else 0 := by
    intro i j
    rw [hcard, ← Fintype.sum_equiv eC4 _ _ (fun _ => rfl)]
    have hsum : ∑ k : Fin 4, (ρs i).character (c4Elem k) * (ρs j).character (c4Elem k)⁻¹ =
        zIToC (zISumList ((List.finRange 4).map fun k =>
          zIMul (chC4 i k) (chC4 j (c4Idx (c4Elem k)⁻¹)))) := by
      rw [zIToC_sumList, List.map_map, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Function.comp_apply, zIToC_mul, ← hchC4_eq i k, ← hchC4_eq j, hc4_right]
    change (4 : ℂ)⁻¹ * ∑ k : Fin 4, (ρs i).character (c4Elem k) * (ρs j).character (c4Elem k)⁻¹ = _
    rw [hsum, hortho_z i j]
    split_ifs <;> simp [zIToC]
  obtain ⟨m₀, hm₀⟩ := irrep_character_mem_of_orthonormal_reps c4Idx c4Elem
    (fun g => ⟨1, by simp [hc4_right g]⟩) (fun _ => 1) ρs hortho ρ
  rw [hm₀]
  have hd_exp : d_chi_H canonC4 (ρs m₀).character A =
      permProd A (perm4OfFin 0) + Complex.I ^ m₀.1 * permProd A (perm4OfFin 9) +
      Complex.I ^ (2 * m₀.1) * permProd A (perm4OfFin 16) +
      Complex.I ^ (3 * m₀.1) * permProd A (perm4OfFin 18) := by
    unfold d_chi_H
    rw [← Fintype.sum_equiv eC4 _ _ (fun _ => rfl), Fin.sum_univ_four]
    simp [ρs, rep1D_character, powI, eC4, hc4_left, mul_comm m₀.1]
    ring
  rw [hd_exp]
  -- Helper: D_4 linear character averages give `χ_0` and `χ_2`
  have hd4_eval : ∀ (rs ss : ℤ) (hrs : rs * rs = 1) (hss : ss * ss = 1),
      d_chi_H canonD4 (d4LinHom rs ss hrs hss) A =
        permProd A (perm4OfFin 0) + (rs : ℂ) * permProd A (perm4OfFin 9) +
        permProd A (perm4OfFin 16) + (rs : ℂ) * permProd A (perm4OfFin 18) +
        (ss : ℂ) * (permProd A (perm4OfFin 14) + (rs : ℂ) * permProd A (perm4OfFin 7) +
          permProd A (perm4OfFin 5) + (rs : ℂ) * permProd A (perm4OfFin 23)) := by
    intro rs ss hrs hss
    unfold d_chi_H
    rw [← Fintype.sum_equiv d4Equiv _ _ (fun _ => rfl), Fin.sum_univ_eight]
    simp only [d4LinHom, MonoidHom.coe_mk, OneHom.coe_mk,
      show d4Idx 1 = 0 by decide, d4Equiv, Equiv.coe_fn_mk, d4Idx_left]
    have hrs2 : (rs : ℂ) ^ 2 = 1 := by exact_mod_cast (by rw [sq]; exact hrs : rs ^ 2 = 1)
    have hrs3 : (rs : ℂ) ^ 3 = (rs : ℂ) := by rw [pow_succ, hrs2, one_mul]
    simp only [d4Elem]
    push_cast
    norm_num
    simp only [hrs2, hrs3]
    ring
  have hm₀_cases : m₀.1 = 0 ∨ m₀.1 = 1 ∨ m₀.1 = 2 ∨ m₀.1 = 3 := by omega
  rcases hm₀_cases with hm | hm | hm | hm
  · rw [hm]
    have hpp := d4_lin_dominance_pp hA
    have hpm := d4_lin_dominance_pm hA
    have havg : (permProd A (perm4OfFin 0) + Complex.I ^ 0 * permProd A (perm4OfFin 9) +
        Complex.I ^ (2 * 0) * permProd A (perm4OfFin 16) +
        Complex.I ^ (3 * 0) * permProd A (perm4OfFin 18)).re =
        ((d_chi_H canonD4 (d4LinHom 1 1 rfl rfl) A).re +
         (d_chi_H canonD4 (d4LinHom 1 (-1) rfl rfl) A).re) / 2 := by
      rw [hd4_eval 1 1 rfl rfl, hd4_eval 1 (-1) rfl rfl]
      simp [Complex.add_re]; ring
    rw [havg]
    calc ((d_chi_H canonD4 (d4LinHom 1 1 rfl rfl) A).re +
          (d_chi_H canonD4 (d4LinHom 1 (-1) rfl rfl) A).re) / 2
        ≤ (A.permanent.re + A.permanent.re) / 2 :=
          div_le_div_of_nonneg_right (add_le_add hpp hpm) (by norm_num)
      _ = A.permanent.re := by ring
  · -- `χ_1`: `1 + i r - r^2 - i r^3 ≤ 1 + (01)(23) + (02)(13) + (03)(12) ≤ per`
    rw [hm]
    have h10 : A 1 0 = star (A 0 1) := (hA.isHermitian.apply 1 0).symm
    have h21 : A 2 1 = star (A 1 2) := (hA.isHermitian.apply 2 1).symm
    have h32 : A 3 2 = star (A 2 3) := (hA.isHermitian.apply 3 2).symm
    have h03 : A 0 3 = star (A 3 0) := (hA.isHermitian.apply 0 3).symm
    let a : ℂ := A 0 1 * A 2 3
    let b : ℂ := A 1 2 * A 3 0
    have hpr : permProd A (perm4OfFin 9) = a * b := by
      simp [a, b, perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four]; ring
    have hpr3 : permProd A (perm4OfFin 18) = star (a * b) := by
      simp [a, b, perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four, h10, h21, h32, h03, star_mul']
      ring
    have hp7 : (permProd A (perm4OfFin 7)).re = Complex.normSq a := by
      have : permProd A (perm4OfFin 7) = a * star a := by
        simp [a, perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four, h10, h32, star_mul']; ring
      rw [this]; simp [Complex.mul_re, Complex.normSq_apply]
    have hp23 : (permProd A (perm4OfFin 23)).re = Complex.normSq b := by
      have : permProd A (perm4OfFin 23) = b * star b := by
        simp [b, perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four, h21, h03, star_mul']; ring
      rw [this]; simp [Complex.mul_re, Complex.normSq_apply]
    have hsq : 0 ≤ Complex.normSq (a + Complex.I * star b) := Complex.normSq_nonneg _
    have hgap : (Complex.I * (a * b) - Complex.I * star (a * b)).re ≤
        Complex.normSq a + Complex.normSq b := by
      have hid : Complex.normSq (a + Complex.I * star b) =
          Complex.normSq a + Complex.normSq b - (Complex.I * (a * b) - Complex.I * star (a * b)).re := by
        simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.I_re, Complex.I_im]; ring
      linarith
    have hp16_nn : 0 ≤ (permProd A (perm4OfFin 16)).re :=
      (permProd_v4n_nonneg hA (Or.inr (Or.inr (Or.inl rfl)))).1
    have hv4 := v4n_triv_dominance hA
    have hI2 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    simp only [pow_one, mul_one, hI2, hI3, hpr, hpr3]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re, Complex.one_im,
      Complex.neg_im, Complex.sub_re, Complex.I_re, Complex.I_im] at hv4 hgap ⊢
    linarith
  · rw [hm]
    have hmp := d4_lin_dominance_mp hA
    have hmm := d4_lin_dominance_mm hA
    have hI2 := Complex.I_sq
    have hI4 : Complex.I ^ 4 = 1 := by calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hI2]; norm_num
    have hI6 : Complex.I ^ 6 = -1 := by calc Complex.I ^ 6 = Complex.I ^ 4 * Complex.I ^ 2 := by ring
      _ = -1 := by rw [hI4, hI2]; ring
    have havg : (permProd A (perm4OfFin 0) + Complex.I ^ 2 * permProd A (perm4OfFin 9) +
        Complex.I ^ (2 * 2) * permProd A (perm4OfFin 16) +
        Complex.I ^ (3 * 2) * permProd A (perm4OfFin 18)).re =
        ((d_chi_H canonD4 (d4LinHom (-1) 1 rfl rfl) A).re +
         (d_chi_H canonD4 (d4LinHom (-1) (-1) rfl rfl) A).re) / 2 := by
      rw [hd4_eval (-1) 1 rfl rfl, hd4_eval (-1) (-1) rfl rfl, hI2, hI4, hI6]
      simp [Complex.add_re]; ring
    rw [havg]
    calc ((d_chi_H canonD4 (d4LinHom (-1) 1 rfl rfl) A).re +
          (d_chi_H canonD4 (d4LinHom (-1) (-1) rfl rfl) A).re) / 2
        ≤ (A.permanent.re + A.permanent.re) / 2 :=
          div_le_div_of_nonneg_right (add_le_add hmp hmm) (by norm_num)
      _ = A.permanent.re := by ring
  · -- `χ_3`: `1 - i r - r^2 + i r^3 ≤ 1 + (01)(23) + (02)(13) + (03)(12) ≤ per`
    rw [hm]
    have h10 : A 1 0 = star (A 0 1) := (hA.isHermitian.apply 1 0).symm
    have h21 : A 2 1 = star (A 1 2) := (hA.isHermitian.apply 2 1).symm
    have h32 : A 3 2 = star (A 2 3) := (hA.isHermitian.apply 3 2).symm
    have h03 : A 0 3 = star (A 3 0) := (hA.isHermitian.apply 0 3).symm
    let a : ℂ := A 0 1 * A 2 3
    let b : ℂ := A 1 2 * A 3 0
    have hpr : permProd A (perm4OfFin 9) = a * b := by
      simp [a, b, perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four]; ring
    have hpr3 : permProd A (perm4OfFin 18) = star (a * b) := by
      simp [a, b, perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four, h10, h21, h32, h03, star_mul']
      ring
    have hp7 : (permProd A (perm4OfFin 7)).re = Complex.normSq a := by
      have : permProd A (perm4OfFin 7) = a * star a := by
        simp [a, perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four, h10, h32, star_mul']; ring
      rw [this]; simp [Complex.mul_re, Complex.normSq_apply]
    have hp23 : (permProd A (perm4OfFin 23)).re = Complex.normSq b := by
      have : permProd A (perm4OfFin 23) = b * star b := by
        simp [b, perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four, h21, h03, star_mul']; ring
      rw [this]; simp [Complex.mul_re, Complex.normSq_apply]
    have hsq : 0 ≤ Complex.normSq (a - Complex.I * star b) := Complex.normSq_nonneg _
    have hgap : (-Complex.I * (a * b) + Complex.I * star (a * b)).re ≤
        Complex.normSq a + Complex.normSq b := by
      have hid : Complex.normSq (a - Complex.I * star b) =
          Complex.normSq a + Complex.normSq b - (-Complex.I * (a * b) + Complex.I * star (a * b)).re := by
        simp [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]; ring
      linarith
    have hp16_nn : 0 ≤ (permProd A (perm4OfFin 16)).re :=
      (permProd_v4n_nonneg hA (Or.inr (Or.inr (Or.inl rfl)))).1
    have hv4 := v4n_triv_dominance hA
    have hI2 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    have hI6 : Complex.I ^ 6 = -1 := by
      calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
        _ = -1 := by rw [hI2]; norm_num
    have hI9 : Complex.I ^ 9 = Complex.I := by
      calc Complex.I ^ 9 = (Complex.I ^ 2) ^ 4 * Complex.I := by ring
        _ = Complex.I := by rw [hI2]; norm_num
    simp only [hI3, hI6, hI9, hpr, hpr3]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re, Complex.one_im,
      Complex.neg_im, Complex.I_re, Complex.I_im] at hv4 hgap ⊢
    linarith

private def v4d01Set : Finset (Equiv.Perm (Fin 4)) :=
  {perm4OfFin 0, perm4OfFin 1, perm4OfFin 6, perm4OfFin 7}

private lemma v4d01_comm : ∀ a ∈ v4d01Set, ∀ b ∈ v4d01Set, a * b = b * a := by decide
private lemma v4d01_sq : ∀ a ∈ v4d01Set, a * a = 1 := by decide
private lemma v4d01_sum_eq (f : Equiv.Perm (Fin 4) → ℝ) :
    ∑ σ ∈ v4d01Set, f σ =
      f (perm4OfFin 0) + f (perm4OfFin 1) + f (perm4OfFin 6) + f (perm4OfFin 7) := by
  dsimp only [v4d01Set]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

private lemma perm4_card_dec : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
private lemma fact24_two_dec : Nat.factorization 24 2 = 3 := by
  have h : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization (by norm_num : Nat.Prime 3)]
  simp
private lemma perm4_0_eq_one : perm4OfFin 0 = 1 := by decide
private lemma perm4_9_sq : perm4OfFin 9 * perm4OfFin 9 = perm4OfFin 16 := by decide
private lemma perm4_9_cube : perm4OfFin 9 * perm4OfFin 16 = perm4OfFin 18 := by decide
private lemma perm4_18_inv : (perm4OfFin 18)⁻¹ = perm4OfFin 9 := by decide
private lemma perm4_14_7 : perm4OfFin 14 * perm4OfFin 7 = perm4OfFin 9 := by decide
private lemma perm4_5_7 : perm4OfFin 5 * perm4OfFin 7 = perm4OfFin 18 := by decide
private lemma perm4_14_23 : perm4OfFin 14 * perm4OfFin 23 = perm4OfFin 18 := by decide
private lemma perm4_5_23 : perm4OfFin 5 * perm4OfFin 23 = perm4OfFin 9 := by decide
private lemma perm4_c4_count : (Finset.univ.filter fun k : Fin 24 => perm4OfFin k ∈ c4List).card = 4 := by decide
private lemma perm4_v4n_count : (Finset.univ.filter fun k : Fin 24 => perm4OfFin k ∈ v4nList).card = 4 := by decide
private lemma perm4_a4_count : (Finset.univ.filter fun k : Fin 24 => Equiv.Perm.sign (perm4OfFin k) = 1).card = 12 := by decide
private lemma perm4_sw12_v4d :
    ∀ σ ∈ ([perm4OfFin 0, perm4OfFin 16, perm4OfFin 14, perm4OfFin 5] : List _),
      Equiv.swap (1 : Fin 4) 2 * σ * (Equiv.swap (1 : Fin 4) 2)⁻¹ ∈ v4d01Set := by decide
private lemma perm4_even_is_sq : ∀ k : Fin 24, Equiv.Perm.sign (perm4OfFin k) = 1 →
    ∃ a : Fin 24, perm4OfFin a * perm4OfFin a = perm4OfFin k := by
  decide
private lemma perm4_preserves_01_mem_v4d01 : ∀ k : Fin 24,
    (perm4OfFin k 0 = 0 ∨ perm4OfFin k 0 = 1) →
    (perm4OfFin k 1 = 0 ∨ perm4OfFin k 1 = 1) →
    perm4OfFin k ∈ v4d01Set := by decide

/-- Every subgroup `H ≤ V4d_01 = {1, (0 1), (2 3), (0 1)(2 3)}` satisfies permanental dominance
(every element is a central involution with real nonnegative `permProd`, bounded by `lieb_block_2_2`). -/
private theorem order4_dominance_of_le_V4d01
    (H : Subgroup (Equiv.Perm (Fin 4)))
    (hle : ∀ σ ∈ H, σ ∈ v4d01Set)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  have hdim_ne : ρ.character 1 ≠ 0 := by
    rw [Representation.char_one]
    exact Nat.cast_ne_zero.mpr (finrank_pos_of_isIrreducible ρ).ne'
  have hpp_nn : ∀ σ ∈ v4d01Set, 0 ≤ (permProd A σ).re := by
    intro σ hσ
    have hdiag : ∀ i : Fin 4, ∃ r : ℝ, 0 ≤ r ∧ A i i = (r : ℂ) := fun i =>
      ⟨(A i i).re, psd_diag_re_nonneg hA i, by apply Complex.ext <;> simp [psd_diag_im_eq_zero hA i]⟩
    have hpair : ∀ i j : Fin 4, ∃ r : ℝ, 0 ≤ r ∧ A i j * A j i = (r : ℂ) := fun i j =>
      ⟨Complex.normSq (A i j), Complex.normSq_nonneg _, by
        rw [(hA.isHermitian.apply j i).symm]
        apply Complex.ext
        · simp [Complex.mul_re, Complex.normSq_apply]
        · simp [Complex.mul_im]; ring⟩
    simp only [v4d01Set, Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl
    · exact (permProd_v4n_nonneg hA (Or.inl rfl)).1
    · rcases hdiag 0 with ⟨a, ha, hae⟩; rcases hdiag 1 with ⟨b, hb, hbe⟩
      rcases hpair 2 3 with ⟨c, hc, hce⟩
      have hp : permProd A (perm4OfFin 1) = ((a * b * c : ℝ) : ℂ) := by
        have : permProd A (perm4OfFin 1) = A 0 0 * A 1 1 * (A 2 3 * A 3 2) := by
          simp [perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four]; ring
        rw [this, hae, hbe, hce]; push_cast; ring
      rw [hp, Complex.ofReal_re]; positivity
    · rcases hpair 0 1 with ⟨a, ha, hae⟩; rcases hdiag 2 with ⟨b, hb, hbe⟩
      rcases hdiag 3 with ⟨c, hc, hce⟩
      have hp : permProd A (perm4OfFin 6) = ((a * b * c : ℝ) : ℂ) := by
        have : permProd A (perm4OfFin 6) = (A 0 1 * A 1 0) * A 2 2 * A 3 3 := by
          simp [perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four]
        rw [this, hae, hbe, hce]; push_cast; ring
      rw [hp, Complex.ofReal_re]; positivity
    · exact (permProd_v4n_nonneg hA (Or.inr (Or.inl rfl))).1
  have hle_sum : (d_chi_H H ρ.character A).re ≤ ∑ g : H, (permProd A g.1).re := by
    unfold d_chi_H
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    have hg_center : g ∈ Submonoid.center H := by
      rw [Submonoid.mem_center_iff]; intro h; apply Subtype.ext
      exact (v4d01_comm g.1 (hle g.1 g.2) h.1 (hle h.1 h.2)).symm
    have hg2 : g * g = 1 := Subtype.ext (v4d01_sq g.1 (hle g.1 g.2))
    obtain ⟨c, hc_pm, hc_char, _⟩ := central_involution_character ρ hg_center hg2
    have hcg : ρ.character g = c * ρ.character 1 := by simpa using hc_char 1
    have hcancel : (ρ.character 1)⁻¹ * (ρ.character g * permProd A g.1) = c * permProd A g.1 := by
      rw [hcg]; field_simp [hdim_ne]
    rw [hcancel]
    have hnn := hpp_nn g.1 (hle g.1 g.2)
    rcases hc_pm with rfl | rfl
    · simp
    · simp; linarith
  have hsum_le_V4 : ∑ g : H, (permProd A g.1).re ≤ ∑ σ ∈ v4d01Set, (permProd A σ).re := by
    have hsub :
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ ∈ H), (permProd A σ).re =
        ∑ g : H, (permProd A g.1).re :=
      Finset.sum_subtype _ (fun _ => by simp) _
    rw [← hsub]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun σ hσ _ => hpp_nn σ hσ)
    intro σ hσ; exact hle σ (Finset.mem_filter.mp hσ).2
  have hV4_eq :
      ∑ σ ∈ v4d01Set, (permProd A σ).re =
      ((A.submatrix ![0, 1] ![0, 1]).permanent * (A.submatrix ![2, 3] ![2, 3]).permanent).re := by
    rw [v4d01_sum_eq, ← Complex.add_re, ← Complex.add_re, ← Complex.add_re]
    congr 1
    have hp01 : (A.submatrix ![0, 1] ![0, 1]).permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
      rw [permanent_eq_sum_permProd, perm2_univ_dec, Finset.sum_pair perm2_one_ne_swap]
      simp [permProd, Fin.prod_univ_two]
    have hp23 : (A.submatrix ![2, 3] ![2, 3]).permanent = A 2 2 * A 3 3 + A 2 3 * A 3 2 := by
      rw [permanent_eq_sum_permProd, perm2_univ_dec, Finset.sum_pair perm2_one_ne_swap]
      simp [permProd, Fin.prod_univ_two]
    rw [hp01, hp23]
    simp [perm4OfFin, mkPerm4, permProd, Fin.prod_univ_four]; ring
  linarith [lieb_block_2_2 hA]

/-- Reduction for any subgroup `H ≤ S_4` fixing `0 : Fin 4` (`H ≤ S_1 × S_3`). -/
private theorem order4_dominance_of_fixes_zero
    (H : Subgroup (Equiv.Perm (Fin 4))) (hfix : ∀ σ ∈ H, σ 0 = 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  let restrictHom : H →* Equiv.Perm (Fin 3) :=
    { toFun := fun σ =>
        have h0 : σ.1 0 = 0 := hfix σ.1 σ.2
        have hne : ∀ i : Fin 3, σ.1 i.succ ≠ 0 := fun i hi =>
          Fin.succ_ne_zero i (σ.1.injective (hi.trans h0.symm))
        have hinv0 : σ.1⁻¹ 0 = 0 := (Equiv.symm_apply_eq σ.1).mpr h0.symm
        have hinv_ne : ∀ i : Fin 3, σ.1⁻¹ i.succ ≠ 0 := fun i hi =>
          Fin.succ_ne_zero i (σ.1⁻¹.injective (hi.trans hinv0.symm))
        { toFun := fun i => (σ.1 i.succ).pred (hne i)
          invFun := fun i => (σ.1⁻¹ i.succ).pred (hinv_ne i)
          left_inv := fun i => by apply Fin.succ_injective; simp
          right_inv := fun i => by apply Fin.succ_injective; simp }
      map_one' := by apply Equiv.ext; intro i; apply Fin.succ_injective; simp
      map_mul' := fun σ τ => by
        apply Equiv.ext; intro i; apply Fin.succ_injective; simp [Subgroup.coe_mul, Equiv.Perm.mul_apply] }
  have hlift : ∀ σ : H, liftPerm0 (restrictHom σ) = σ.1 := by
    intro σ; apply Equiv.ext; intro x
    refine Fin.cases (hfix σ.1 σ.2).symm (fun i => by simp [restrictHom]) x
  have hinj : Function.Injective restrictHom := by
    intro σ τ h; apply Subtype.ext; apply Equiv.ext; intro x
    have h1 := congr_arg (fun α => liftPerm0 α x) h
    rwa [hlift σ, hlift τ] at h1
  let K : Subgroup (Equiv.Perm (Fin 3)) := restrictHom.range
  let e : H ≃* K := MulEquiv.ofBijective restrictHom.rangeRestrict
    ⟨fun σ τ h => hinj (congr_arg Subtype.val h), restrictHom.rangeRestrict_surjective⟩
  let ρ3 : Representation ℂ K V := transportRep e.symm ρ
  have : Representation.IsIrreducible ρ3 := transportRep_isIrreducible e.symm ρ
  let B : Matrix (Fin 3) (Fin 3) ℂ := A.submatrix Fin.succ Fin.succ
  have hB : B.PosSemidef := hA.submatrix Fin.succ
  have hdom3 := order3_all_subgroups K ρ3 hB
  have hfact : d_chi_H H ρ.character A = A 0 0 * d_chi_H K ρ3.character B := by
    unfold d_chi_H
    have h1 : ρ3.character 1 = ρ.character 1 := by
      change ρ.character (e.symm 1) = ρ.character 1; rw [map_one]
    rw [h1]
    have hsum : ∑ σ : H, ρ.character σ * permProd A σ.1 =
        A 0 0 * ∑ τ : K, ρ3.character τ * permProd B τ.1 := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv e.toEquiv _ _ fun σ => ?_
      have hch : ρ3.character (e σ) = ρ.character σ := by
        change ρ.character (e.symm (e σ)) = ρ.character σ; rw [MulEquiv.symm_apply_apply]
      have heval : (e σ).1 = restrictHom σ := rfl
      have hpp : permProd A σ.1 = A 0 0 * permProd B (e σ).1 := by
        rw [← hlift σ, heval]; unfold permProd; rw [Fin.prod_univ_succ]
        simp [B, Matrix.submatrix_apply]
      change ρ.character σ * permProd A σ.1 = A 0 0 * (ρ3.character (e σ) * permProd B (e σ).1)
      rw [hch, hpp]; ring
    rw [fintype_sum_congr_inst (i2 := inferInstance) (fun _ => rfl), hsum, mul_left_comm]
    congr 1; congr 1
    exact fintype_sum_congr_inst (fun _ => rfl)
  have h0_nn := psd_diag_re_nonneg hA 0
  have h0_im := psd_diag_im_eq_zero hA 0
  have hd_im := d_chi_H_im_eq_zero ρ3 hB.isHermitian
  have hp_im := permanent_im_eq_zero hB.isHermitian
  have hre1 : (d_chi_H H ρ.character A).re = (A 0 0).re * (d_chi_H K ρ3.character B).re := by
    rw [hfact]; simp [Complex.mul_re, h0_im, hd_im]
  have hre2 : (A 0 0 * B.permanent).re = (A 0 0).re * B.permanent.re := by
    simp [Complex.mul_re, h0_im, hp_im]
  rw [hre1]
  exact le_trans (mul_le_mul_of_nonneg_left hdom3 h0_nn) (by rw [← hre2]; exact lieb_block_1_3 hA)

/-! ## 4. Complete Order-4 Subgroup Classification & Dominance Theorem (`order4_all_subgroups`) -/

/-- **Complete Order-4 Subgroup Permanental Dominance:**
For EVERY subgroup `H ≤ S_4`, EVERY finite-dimensional irreducible complex representation `ρ`
of `H`, and EVERY `4 × 4` Hermitian PSD matrix `A`, `(d_chi_H H ρ.character A).re ≤ A.permanent.re`. -/
theorem order4_all_subgroups
    (H : Subgroup (Equiv.Perm (Fin 4)))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  -- Case 1: `H` fixes a point `i : Fin 4`
  by_cases hfix : ∃ i : Fin 4, ∀ σ ∈ H, σ i = i
  · rcases hfix with ⟨i, hi⟩
    let π : Equiv.Perm (Fin 4) := Equiv.swap 0 i
    refine dominance_of_conjSubgroup π H ?_ ρ hA
    intro ρ' _ B hB
    refine order4_dominance_of_fixes_zero (conjSubgroup π H) ?_ ρ' hB
    intro τ hτ; rcases hτ with ⟨σ, hσ, rfl⟩; simp [π, hi σ hσ]
  · push Not at hfix
    -- Case 2: `H` is intransitive (no fixed point => must have a 2-element invariant orbit!)
    by_cases htrans : ∀ i j : Fin 4, ∃ σ ∈ H, σ i = j
    · -- Case 3: `H` is transitive on `Fin 4` => `4 ∣ |H| ∣ 24` => `|H| ∈ {4, 8, 12, 24}`
      have h4dvd : 4 ∣ Fintype.card H := by
        have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H (0 : Fin 4)
        have hfull : Fintype.card (MulAction.orbit H (0 : Fin 4)) = 4 := by
          have heq : (MulAction.orbit H (0 : Fin 4) : Set (Fin 4)) = Set.univ := by
            ext j; simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
            rcases htrans 0 j with ⟨σ, hσ, h0j⟩
            exact ⟨⟨σ, hσ⟩, h0j⟩
          rw [Fintype.card_of_subtype (Finset.univ) (fun x => by rw [heq]; simp)]
          simp
        rw [hfull] at horb
        exact ⟨Fintype.card (MulAction.stabilizer H (0 : Fin 4)), horb.symm⟩
      have hdvd24 : Fintype.card H ∣ 24 := by
        have h := Subgroup.card_subgroup_dvd_card H
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, perm4_card_dec] at h
        exact h
      have hcard_cases : Fintype.card H = 4 ∨ Fintype.card H = 8 ∨
          Fintype.card H = 12 ∨ Fintype.card H = 24 := by
        have hle : Fintype.card H ≤ 24 := Nat.le_of_dvd (by norm_num) hdvd24
        rcases h4dvd with ⟨q, hq⟩
        have hqle : q ≤ 6 := by omega
        interval_cases q <;> simp_all
      rcases hcard_cases with h4 | h8 | h12 | h24
      · -- `|H| = 4`: 2-group => conjugate into Sylow-2 `canonD4`, hence `C_4`, `V_4^n`, or `V_4^d`
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have h2grp : IsPGroup 2 H := IsPGroup.of_card (n := 2) (by rw [Nat.card_eq_fintype_card, h4]; norm_num)
        have hD4_2 : IsPGroup 2 canonD4 :=
          IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card, card_canonD4]; norm_num)
        obtain ⟨P, hHP⟩ := h2grp.exists_le_sylow
        obtain ⟨Q, hD4Q⟩ := hD4_2.exists_le_sylow
        have hQ_eq : (Q : Subgroup (Equiv.Perm (Fin 4))) = canonD4 := by
          have hQcard : Fintype.card Q = 8 := by
            have := Sylow.card_eq_multiplicity Q
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, perm4_card_dec, fact24_two_dec] at this
            norm_num at this; exact this
          exact (Subgroup.eq_of_le_of_card_ge hD4Q
            (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_canonD4, hQcard])).symm
        obtain ⟨π, hπ⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin 4)) P Q
        have hconj_le : conjSubgroup π H ≤ canonD4 := by
          intro τ hτ
          rcases hτ with ⟨σ, hσ, rfl⟩
          have hmem : π * σ * π⁻¹ ∈ ((π • P : Sylow 2 (Equiv.Perm (Fin 4))) : Subgroup (Equiv.Perm (Fin 4))) := by
            rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
            have : (MulAut.conj π)⁻¹ (π * σ * π⁻¹) = σ := by simp; group
            change (MulAut.conj π)⁻¹ (π * σ * π⁻¹) ∈ P
            rw [this]; exact hHP hσ
          rw [hπ, hQ_eq] at hmem; exact hmem
        refine dominance_of_conjSubgroup π H ?_ ρ hA
        intro ρ' _ B hB
        let H' := conjSubgroup π H
        have hH'_card : Fintype.card H' = 4 := by
          rw [← Fintype.card_congr (conjSubgroupEquiv π H).toEquiv]; exact h4
        by_cases hr : perm4OfFin 9 ∈ H'
        · have hle : canonC4 ≤ H' := by
            intro σ hσ
            rcases hσ with rfl | rfl | rfl | rfl
            · rw [perm4_0_eq_one]; exact H'.one_mem
            · exact hr
            · rw [← perm4_9_sq]; exact H'.mul_mem hr hr
            · rw [← perm4_9_cube]; exact H'.mul_mem hr (by rw [← perm4_9_sq]; exact H'.mul_mem hr hr)
          have heq : H' = canonC4 := by
            have hC4c : Fintype.card canonC4 = 4 := by
              trans (Finset.univ.filter fun k : Fin 24 => perm4OfFin k ∈ c4List).card
              · refine Finset.card_bij (fun g _ => finOfPerm4 g.1) ?_ ?_ ?_
                · intro ⟨σ, hσ⟩ _
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  rw [perm4OfFin_finOfPerm4]
                  rcases hσ with rfl | rfl | rfl | rfl <;> decide
                · intro a _ b _ hab; exact Subtype.ext (perm4Equiv.symm.injective hab)
                · intro k hk
                  have hm : perm4OfFin k ∈ canonC4 := by
                    have := (Finset.mem_filter.mp hk).2
                    simp only [c4List, List.mem_cons, List.not_mem_nil, or_false] at this
                    rcases this with h | h | h | h
                    · exact Or.inl h
                    · exact Or.inr (Or.inl h)
                    · exact Or.inr (Or.inr (Or.inl h))
                    · exact Or.inr (Or.inr (Or.inr h))
                  exact ⟨⟨perm4OfFin k, hm⟩, Finset.mem_univ _, finOfPerm4_perm4OfFin k⟩
              · exact perm4_c4_count
            exact (Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hH'_card, hC4c])).symm
          exact dominance_of_eq heq ρ' fun ρ'' _ => order4_C4_dominance ρ'' hB
        · have hr3 : perm4OfFin 18 ∉ H' := fun h => hr (by
            rw [← perm4_18_inv]; exact H'.inv_mem h)
          by_cases hs : perm4OfFin 14 ∈ H' ∨ perm4OfFin 5 ∈ H'
          · -- `H' ≤ {1, r^2, s, s*r^2} = canonV4d` (conjugate by `swap 1 2` to `V4d_01`!)
            have hno7 : perm4OfFin 7 ∉ H' := fun h7 => by
              rcases hs with h14 | h5
              · exact hr (perm4_14_7 ▸ H'.mul_mem h14 h7)
              · exact hr3 (perm4_5_7 ▸ H'.mul_mem h5 h7)
            have hno23 : perm4OfFin 23 ∉ H' := fun h23 => by
              rcases hs with h14 | h5
              · exact hr3 (perm4_14_23 ▸ H'.mul_mem h14 h23)
              · exact hr (perm4_5_23 ▸ H'.mul_mem h5 h23)
            let sw : Equiv.Perm (Fin 4) := Equiv.swap 1 2
            refine dominance_of_conjSubgroup sw H' ?_ ρ' hB
            intro ρ'' _ C hC
            refine order4_dominance_of_le_V4d01 (conjSubgroup sw H') ?_ ρ'' hC
            intro τ hτ
            rcases hτ with ⟨σ, hσ, rfl⟩
            have hmemD4 : σ ∈ grpD4_list := hconj_le hσ
            have hcase : σ ∈ ([perm4OfFin 0, perm4OfFin 16, perm4OfFin 14, perm4OfFin 5] : List _) := by
              have h8 : σ ∈ ({perm4OfFin 0, perm4OfFin 9, perm4OfFin 16, perm4OfFin 18,
                  perm4OfFin 14, perm4OfFin 7, perm4OfFin 5, perm4OfFin 23} : Set _) := by
                simpa [grpD4_list] using hmemD4
              rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp <;> tauto
            exact perm4_sw12_v4d σ hcase
          · -- `H' ≤ canonV4n` => `H' = canonV4n`
            push Not at hs
            have hle : H' ≤ canonV4n := by
              intro σ hσ
              have hmemD4 : σ ∈ grpD4_list := hconj_le hσ
              have h8 : σ ∈ ({perm4OfFin 0, perm4OfFin 9, perm4OfFin 16, perm4OfFin 18,
                  perm4OfFin 14, perm4OfFin 7, perm4OfFin 5, perm4OfFin 23} : Set _) := by
                simpa [grpD4_list] using hmemD4
              rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact (hr hσ).elim
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact (hr3 hσ).elim
              · exact (hs.1 hσ).elim
              · exact Or.inr (Or.inl rfl)
              · exact (hs.2 hσ).elim
              · exact Or.inr (Or.inr (Or.inr rfl))
            have hV4c : Fintype.card canonV4n = 4 := by
              trans (Finset.univ.filter fun k : Fin 24 => perm4OfFin k ∈ v4nList).card
              · refine Finset.card_bij (fun g _ => finOfPerm4 g.1) ?_ ?_ ?_
                · intro ⟨σ, hσ⟩ _
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  rw [perm4OfFin_finOfPerm4]
                  rcases hσ with rfl | rfl | rfl | rfl <;> decide
                · intro a _ b _ hab; exact Subtype.ext (perm4Equiv.symm.injective hab)
                · intro k hk
                  have hm : perm4OfFin k ∈ canonV4n := by
                    have := (Finset.mem_filter.mp hk).2
                    simp only [v4nList, List.mem_cons, List.not_mem_nil, or_false] at this
                    rcases this with h | h | h | h
                    · exact Or.inl h
                    · exact Or.inr (Or.inl h)
                    · exact Or.inr (Or.inr (Or.inl h))
                    · exact Or.inr (Or.inr (Or.inr h))
                  exact ⟨⟨perm4OfFin k, hm⟩, Finset.mem_univ _, finOfPerm4_perm4OfFin k⟩
              · exact perm4_v4n_count
            have heq : H' = canonV4n :=
              Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hH'_card, hV4c])
            exact dominance_of_eq heq ρ' fun ρ'' _ => order4_V4n_dominance ρ'' hB
      · -- `|H| = 8`: Sylow-2 => conjugate to `canonD4`!
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have h2grp : IsPGroup 2 H := IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card, h8]; norm_num)
        have hD4_2 : IsPGroup 2 canonD4 :=
          IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card, card_canonD4]; norm_num)
        obtain ⟨P, hHP⟩ := h2grp.exists_le_sylow
        obtain ⟨Q, hD4Q⟩ := hD4_2.exists_le_sylow
        have hQ_eq : (Q : Subgroup (Equiv.Perm (Fin 4))) = canonD4 := by
          have hQcard : Fintype.card Q = 8 := by
            have := Sylow.card_eq_multiplicity Q
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, perm4_card_dec, fact24_two_dec] at this
            norm_num at this; exact this
          exact (Subgroup.eq_of_le_of_card_ge hD4Q
            (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_canonD4, hQcard])).symm
        obtain ⟨π, hπ⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin 4)) P Q
        have hconj_le : conjSubgroup π H ≤ canonD4 := by
          intro τ hτ; rcases hτ with ⟨σ, hσ, rfl⟩
          have hmem : π * σ * π⁻¹ ∈ ((π • P : Sylow 2 (Equiv.Perm (Fin 4))) : Subgroup (Equiv.Perm (Fin 4))) := by
            rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
            have : (MulAut.conj π)⁻¹ (π * σ * π⁻¹) = σ := by simp; group
            change (MulAut.conj π)⁻¹ (π * σ * π⁻¹) ∈ P; rw [this]; exact hHP hσ
          rw [hπ, hQ_eq] at hmem; exact hmem
        have hconj_eq : conjSubgroup π H = canonD4 := by
          apply Subgroup.eq_of_le_of_card_ge hconj_le
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_canonD4,
            ← Fintype.card_congr (conjSubgroupEquiv π H).toEquiv, h8]
        refine dominance_of_conjSubgroup π H ?_ ρ hA
        intro ρ' _ B hB
        exact dominance_of_eq hconj_eq ρ' fun ρ'' _ => order4_D4_dominance ρ'' hB
      · -- `|H| = 12`: index 2 => normal => contains all squares => `A_4 ≤ H` => `H = A_4`!
        have hidx : H.index = 2 := by
          have hmul := H.card_mul_index
          rw [Nat.card_eq_fintype_card, h12, Nat.card_eq_fintype_card, perm4_card_dec] at hmul; omega
        have : H.Normal := Subgroup.normal_of_index_eq_two hidx
        have hsq : ∀ σ : Equiv.Perm (Fin 4), σ * σ ∈ H := by
          intro σ
          have hqcard : Nat.card (Equiv.Perm (Fin 4) ⧸ H) = 2 := by
            rw [← Subgroup.index_eq_card, hidx]
          have h2 : (QuotientGroup.mk σ : Equiv.Perm (Fin 4) ⧸ H) ^ 2 = 1 := by
            rw [← hqcard, Nat.card_eq_fintype_card]; exact pow_card_eq_one
          rw [sq, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff] at h2
          exact h2
        have hA4_le : alternatingGroup (Fin 4) ≤ H := by
          intro σ hσ
          rcases perm4_even_is_sq (finOfPerm4 σ) (by rw [perm4OfFin_finOfPerm4]; exact hσ) with ⟨a, ha⟩
          rw [perm4OfFin_finOfPerm4] at ha
          rw [← ha]
          exact hsq _
        have hA4c : Fintype.card (alternatingGroup (Fin 4)) = 12 := by
          trans (Finset.univ.filter fun k : Fin 24 => Equiv.Perm.sign (perm4OfFin k) = 1).card
          · refine Finset.card_bij (fun g _ => finOfPerm4 g.1) ?_ ?_ ?_
            · intro g _
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [perm4OfFin_finOfPerm4]; exact g.2
            · intro a _ b _ hab; exact Subtype.ext (perm4Equiv.symm.injective hab)
            · intro k hk
              exact ⟨⟨perm4OfFin k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, finOfPerm4_perm4OfFin k⟩
          · exact perm4_a4_count
        have heq : H = alternatingGroup (Fin 4) :=
          (Subgroup.eq_of_le_of_card_ge hA4_le
            (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h12, hA4c])).symm
        exact dominance_of_eq heq ρ fun ρ'' _ => order4_A4_dominance ρ'' hA
      · -- `|H| = 24`: `H = ⊤`!
        have htop : H = ⊤ := by
          apply Subgroup.eq_top_of_card_eq
          rw [Nat.card_eq_fintype_card, h24, Nat.card_eq_fintype_card, perm4_card_dec]
        exact dominance_of_eq htop ρ fun ρ'' _ => order4_S4_dominance ρ'' hA
    · -- Case 2: Intransitive with no fixed point => orbit of `0` has size 2!
      push Not at htrans
      rcases htrans with ⟨i0, j0, hij0⟩
      let O : Finset (Fin 4) := Finset.univ.filter fun y => ∃ σ ∈ H, σ i0 = y
      have hi0_mem : i0 ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, H.one_mem, rfl⟩⟩
      have hj0_nmem : j0 ∉ O := fun h => by
        rcases (Finset.mem_filter.mp h).2 with ⟨σ, hσ, heq⟩; exact hij0 σ hσ heq
      have hO_inv : ∀ σ ∈ H, ∀ y ∈ O, σ y ∈ O := by
        intro σ hσ y hy
        rcases (Finset.mem_filter.mp hy).2 with ⟨τ, hτ, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ * τ, H.mul_mem hσ hτ, rfl⟩⟩
      have hO_gt1 : 1 < O.card := by
        rcases hfix i0 with ⟨σ, hσ, hne⟩
        have hσi : σ i0 ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ, hσ, rfl⟩⟩
        have hsub : ({i0, σ i0} : Finset (Fin 4)) ⊆ O := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : ({i0, σ i0} : Finset (Fin 4)).card = 2 := Finset.card_pair hne.symm
        have := Finset.card_le_card hsub; omega
      have hO_lt4 : O.card < 4 := by
        have hlt : O ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h => hj0_nmem (h ▸ Finset.mem_univ j0)
        simpa using Finset.card_lt_card hlt
      have hO_ne3 : O.card ≠ 3 := by
        intro h3
        have hc1 : (Finset.univ \ O).card = 1 := by
          have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ O)
          simp [h3] at hadd; omega
        rcases Finset.card_eq_one.mp hc1 with ⟨z, hz⟩
        rcases hfix z with ⟨σ, hσ, hne⟩
        have hz_nmem : z ∉ O := by
          have : z ∈ Finset.univ \ O := hz ▸ Finset.mem_singleton_self z
          exact (Finset.mem_sdiff.mp this).2
        have hσz_nmem : σ z ∉ O := fun h => by
          have : σ⁻¹ (σ z) ∈ O := hO_inv σ⁻¹ (H.inv_mem hσ) (σ z) h
          rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this; exact hz_nmem this
        have hσz_mem : σ z ∈ ({z} : Finset (Fin 4)) := by
          rw [← hz, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, hσz_nmem⟩
        exact hne (Finset.mem_singleton.mp hσz_mem)
      have hO_eq2 : O.card = 2 := by omega
      -- Choose `π : Equiv.Perm (Fin 4)` mapping `{0, 1}` onto `O` (and `{2, 3}` onto `Oᶜ`)
      have hexπ : ∃ π : Equiv.Perm (Fin 4), π 0 ∈ O ∧ π 1 ∈ O := by
        rcases Finset.card_eq_two.mp hO_eq2 with ⟨a, b, hab, hOab⟩
        let π₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 a
        let b' : Fin 4 := π₁⁻¹ b
        have hb'_ne0 : b' ≠ 0 := fun h => hab (by
          have : b = π₁ 0 := by rw [← h]; dsimp only [b']; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          simpa [π₁] using this.symm)
        let π : Equiv.Perm (Fin 4) := π₁ * Equiv.swap 1 b'
        refine ⟨π, ?_, ?_⟩
        · have h0 : π 0 = a := by
            simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hb'_ne0.symm]
            simp [π₁]
          rw [h0, hOab]; simp
        · have h1 : π 1 = b := by
            simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_left, b', Equiv.Perm.inv_def,
              Equiv.apply_symm_apply]
          rw [h1, hOab]; simp
      rcases hexπ with ⟨π, hπ0, hπ1⟩
      refine dominance_of_conjSubgroup π⁻¹ H ?_ ρ hA
      intro ρ' _ B hB
      refine order4_dominance_of_le_V4d01 (conjSubgroup π⁻¹ H) ?_ ρ' hB
      intro τ hτ
      rcases hτ with ⟨σ, hσ, rfl⟩
      have h0O : σ (π 0) ∈ O := hO_inv σ hσ (π 0) hπ0
      have h1O : σ (π 1) ∈ O := hO_inv σ hσ (π 1) hπ1
      have hO_pair : O = {π 0, π 1} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [hO_eq2, Finset.card_pair (fun h => by have := π.injective h; simp at this)]
      have hmap0 : (π⁻¹ * σ * π⁻¹⁻¹) 0 = 0 ∨ (π⁻¹ * σ * π⁻¹⁻¹) 0 = 1 := by
        rw [hO_pair] at h0O; simp only [Finset.mem_insert, Finset.mem_singleton] at h0O
        rcases h0O with h | h
        · left; simp [Equiv.Perm.mul_apply, h]
        · right; simp [Equiv.Perm.mul_apply, h]
      have hmap1 : (π⁻¹ * σ * π⁻¹⁻¹) 1 = 0 ∨ (π⁻¹ * σ * π⁻¹⁻¹) 1 = 1 := by
        rw [hO_pair] at h1O; simp only [Finset.mem_insert, Finset.mem_singleton] at h1O
        rcases h1O with h | h
        · left; simp [Equiv.Perm.mul_apply, h]
        · right; simp [Equiv.Perm.mul_apply, h]
      have hmem := perm4_preserves_01_mem_v4d01 (finOfPerm4 (π⁻¹ * σ * π⁻¹⁻¹))
        (by rwa [perm4OfFin_finOfPerm4]) (by rwa [perm4OfFin_finOfPerm4])
      rwa [perm4OfFin_finOfPerm4] at hmem

end LiebOrder5
