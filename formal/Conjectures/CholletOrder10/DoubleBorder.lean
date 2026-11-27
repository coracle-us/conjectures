import Conjectures.CholletOrder10.SmallEntryProof

/-!
# Two-Parameter Double-Border Induction (`q → q + 2`, Theorem 4.1)

This module proves the complete analytic double-border step connecting Mathlib
`Matrix.PosSemidef`, `Matrix.permanent`, and `Matrix.hadamard` directly to the
kernel-verified Sylvester minor positivity certificates in `CertsN7`..`CertsN10P3`:
1. **Multiset-Fiber Gram Decomposition** (`sum_normSq_gramSymSum_split`) and the
   exact `2`-column double-border sector identity (`double_border_sector_identities`)
   expressing `per(B(t₁, t₂))` and `per(doubleBorderMat S x₁ x₂ r)` directly as
   sums of real symmetric tridiagonal quadratic forms over even/odd sectors.
2. **Exact Schur Complement & Loewner Domination** (`double_border_schur_and_loewner`):
   proves `S = B - R_+ - R_- ≥ 0`, `A = doubleBorderMat S x_+ x_- r`,
   `A ⊙ Aᵀ = doubleBorderMat T₀ y_+ y_- (r²)`, `Λ ≥ 0` (from `det(Λ) = 0` and
   `tr(Λ) > 0`), and `B(t₁, t₂) ⊙ B(t₁, t₂)ᵀ ≽ T₀ + w₁ R₂⁺ + w₂ R₂⁻`.
3. **Master Double-Border Step (`double_border_step`)**:
   combines Sylvester's criterion (`tridiag_posDef_of_minors_pos`), Loewner monotonicity
   (`PosSemidef.permanent_add_ge`), and `Chollet(q)` to deduce `per(A ⊙ Aᵀ).re ≤ per(A).re²`
   for every `(q + 2) × (q + 2)` normalized correlation matrix with `r ∈ [r_lo, r_hi] ∩ [0, 1)`.
-/

namespace CholletOrder10.DoubleBorder

open Matrix Finset BigOperators CholletOrder10 CholletOrder10.AnalyticBase CholletOrder10.SmallEntryProof
open scoped Matrix ComplexOrder MatrixOrder

/-! ### Part 1: Canonical Multiset-Fiber Gram Decomposition on `m ⊕ Fin 2` -/

/-- Canonical function `Fin N → m ⊕ Fin 2` putting `h` on `0 .. N-k-1`, `inr 0` on the next
`a` positions, and `inr 1` on the remaining `k - a` positions. -/
def canonFun {m : Type*} (N k a : ℕ) (_hk : k ≤ N) (_ha : a ≤ k)
    (h : Fin (N - k) → m) (i : Fin N) : m ⊕ Fin 2 :=
  if h1 : i.1 < N - k then Sum.inl (h ⟨i.1, h1⟩)
  else if i.1 < N - k + a then Sum.inr 0
  else Sum.inr 1

private def set0 {m : Type*} [DecidableEq m] {N : ℕ} (f : Fin N → m ⊕ Fin 2) : Finset (Fin N) :=
  Finset.univ.filter fun i => f i = Sum.inr 0

private def set1 {m : Type*} [DecidableEq m] {N : ℕ} (f : Fin N → m ⊕ Fin 2) : Finset (Fin N) :=
  Finset.univ.filter fun i => f i = Sum.inr 1

private def setInl {m : Type*} {N : ℕ} (f : Fin N → m ⊕ Fin 2) : Finset (Fin N) :=
  Finset.univ.filter fun i => (f i).isLeft

private lemma card_inl_add_zero_add_one {m : Type*} [DecidableEq m] {N : ℕ} (f : Fin N → m ⊕ Fin 2) :
    (setInl f).card + (set0 f).card + (set1 f).card = N := by
  have hd01 : Disjoint (set0 f) (set1 f) := by
    rw [Finset.disjoint_left]; intro i h0 h1
    have e0 := (Finset.mem_filter.mp h0).2; have e1 := (Finset.mem_filter.mp h1).2
    rw [e0] at e1; exact absurd (Sum.inr.inj e1) (by decide)
  have hdL : Disjoint (setInl f) (set0 f ∪ set1 f) := by
    rw [Finset.disjoint_left]; intro i hL hR
    have eL := (Finset.mem_filter.mp hL).2
    rcases Finset.mem_union.mp hR with h0 | h1
    · rw [(Finset.mem_filter.mp h0).2] at eL; simp at eL
    · rw [(Finset.mem_filter.mp h1).2] at eL; simp at eL
  have hunion : setInl f ∪ (set0 f ∪ set1 f) = Finset.univ := by
    ext i; simp only [Finset.mem_union, setInl, set0, set1, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    cases hf : f i with
    | inl a => left; simp
    | inr b => right; fin_cases b <;> simp
  have hc := congr_arg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdL, Finset.card_union_of_disjoint hd01, Finset.card_univ,
    Fintype.card_fin] at hc
  omega

/-- Every `f : Fin N → m ⊕ Fin 2` is a permutation of `canonFun` with the same `inl`-sequence
and `inr 0` / `inr 1` counts. -/
private lemma exists_perm_eq_canonFun {m : Type*} [DecidableEq m] {N k a : ℕ} (hk : k ≤ N) (ha : a ≤ k)
    (f : Fin N → m ⊕ Fin 2)
    (h0 : (set0 f).card = a) (h1 : (set1 f).card = k - a)
    (h : Fin (N - k) → m)
    (hseq : ∀ t : Fin (N - k),
      f ((setInl f).orderEmbOfFin (by have := card_inl_add_zero_add_one f; omega) t) = Sum.inl (h t)) :
    ∃ π : Equiv.Perm (Fin N), (fun i => f (π i)) = canonFun N k a hk ha h := by
  have hLcard : (setInl f).card = N - k := by
    have := card_inl_add_zero_add_one f; omega
  let eL := (setInl f).orderEmbOfFin hLcard
  let e0 := (set0 f).orderEmbOfFin h0
  let e1 := (set1 f).orderEmbOfFin h1
  let toF : Fin N → Fin N := fun i =>
    if hi : i.1 < N - k then eL ⟨i.1, hi⟩
    else if hi2 : i.1 < N - k + a then e0 ⟨i.1 - (N - k), by omega⟩
    else e1 ⟨i.1 - (N - k + a), by omega⟩
  have hmemL : ∀ (i : Fin N) (hi : i.1 < N - k), eL ⟨i.1, hi⟩ ∈ setInl f := fun i hi =>
    Finset.orderEmbOfFin_mem _ hLcard _
  have hmem0 : ∀ (i : Fin N) (hi : i.1 - (N - k) < a), e0 ⟨i.1 - (N - k), hi⟩ ∈ set0 f := fun i hi =>
    Finset.orderEmbOfFin_mem _ h0 _
  have hmem1 : ∀ (i : Fin N) (hi : i.1 - (N - k + a) < k - a), e1 ⟨i.1 - (N - k + a), hi⟩ ∈ set1 f := fun i hi =>
    Finset.orderEmbOfFin_mem _ h1 _
  have hinj : Function.Injective toF := by
    intro i j hij
    have hdisj : ∀ x y, x ∈ setInl f → y ∈ set0 f → x ≠ y := fun x y hx hy hxy => by
      subst hxy; have eL' := (Finset.mem_filter.mp hx).2; rw [(Finset.mem_filter.mp hy).2] at eL'; simp at eL'
    have hdisj1 : ∀ x y, x ∈ setInl f → y ∈ set1 f → x ≠ y := fun x y hx hy hxy => by
      subst hxy; have eL' := (Finset.mem_filter.mp hx).2; rw [(Finset.mem_filter.mp hy).2] at eL'; simp at eL'
    have hdisj01 : ∀ x y, x ∈ set0 f → y ∈ set1 f → x ≠ y := fun x y hx hy hxy => by
      subst hxy; have e0' := (Finset.mem_filter.mp hx).2; rw [(Finset.mem_filter.mp hy).2] at e0'
      exact absurd (Sum.inr.inj e0') (by decide)
    dsimp only [toF] at hij
    by_cases hi : i.1 < N - k <;> by_cases hj : j.1 < N - k
    · simp only [dif_pos hi, dif_pos hj] at hij
      have := congr_arg (fun x : Fin (N - k) => x.1) (eL.injective hij)
      exact Fin.ext this
    · simp only [dif_pos hi, dif_neg hj] at hij
      by_cases hj2 : j.1 < N - k + a
      · simp only [dif_pos hj2] at hij
        exact (hdisj _ _ (hmemL i hi) (hmem0 j (by omega)) hij).elim
      · simp only [dif_neg hj2] at hij
        exact (hdisj1 _ _ (hmemL i hi) (hmem1 j (by omega)) hij).elim
    · simp only [dif_neg hi, dif_pos hj] at hij
      by_cases hi2 : i.1 < N - k + a
      · simp only [dif_pos hi2] at hij
        exact (hdisj _ _ (hmemL j hj) (hmem0 i (by omega)) hij.symm).elim
      · simp only [dif_neg hi2] at hij
        exact (hdisj1 _ _ (hmemL j hj) (hmem1 i (by omega)) hij.symm).elim
    · simp only [dif_neg hi, dif_neg hj] at hij
      by_cases hi2 : i.1 < N - k + a <;> by_cases hj2 : j.1 < N - k + a
      · simp only [dif_pos hi2, dif_pos hj2] at hij
        have := congr_arg (fun x : Fin a => x.1) (e0.injective hij)
        dsimp only at this
        exact Fin.ext (by omega)
      · simp only [dif_pos hi2, dif_neg hj2] at hij
        exact (hdisj01 _ _ (hmem0 i (by omega)) (hmem1 j (by omega)) hij).elim
      · simp only [dif_neg hi2, dif_pos hj2] at hij
        exact (hdisj01 _ _ (hmem0 j (by omega)) (hmem1 i (by omega)) hij.symm).elim
      · simp only [dif_neg hi2, dif_neg hj2] at hij
        have := congr_arg (fun x : Fin (k - a) => x.1) (e1.injective hij)
        dsimp only at this
        exact Fin.ext (by omega)
  let π : Equiv.Perm (Fin N) := Equiv.ofBijective toF (Finite.injective_iff_bijective.mp hinj)
  refine ⟨π, funext fun i => ?_⟩
  change f (toF i) = canonFun N k a hk ha h i
  simp only [toF, canonFun]
  by_cases hi : i.1 < N - k
  · simp only [dif_pos hi]; exact hseq ⟨i.1, hi⟩
  · simp only [dif_neg hi]
    by_cases hi2 : i.1 < N - k + a
    · simp only [dif_pos hi2, if_pos hi2]
      exact (Finset.mem_filter.mp (hmem0 i (by omega))).2
    · simp only [dif_neg hi2, if_neg hi2]
      exact (Finset.mem_filter.mp (hmem1 i (by omega))).2

private abbrev SplitFiber (N : ℕ) (k : Fin (N + 1)) (a : Fin (k.1 + 1)) :=
  Σ S₀ : {S : Finset (Fin N) // S.card = a.1},
    {S : Finset (Fin N) // S ⊆ S₀.1ᶜ ∧ S.card = k.1 - a.1}

private abbrev SplitBig (m : Type*) (N : ℕ) :=
  Σ k : Fin (N + 1), Σ a : Fin (k.1 + 1), (Fin (N - k.1) → m) × SplitFiber N k a

private lemma orderEmbOfFin_orderIsoOfFin_symm {N m : ℕ} {s t : Finset (Fin N)}
    (hst : s = t) (hs : s.card = m) (ht : t.card = m) {i : Fin N} (hx : i ∈ s) :
    (t.orderEmbOfFin ht) ((s.orderIsoOfFin hs).symm ⟨i, hx⟩) = i := by
  subst hst
  exact congr_arg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨i, hx⟩)

private lemma orderIsoOfFin_symm_orderEmbOfFin {N m : ℕ} {s u : Finset (Fin N)}
    (hsu : s = u) (hs : s.card = m) (hu : u.card = m) (t : Fin m) :
    (u.orderIsoOfFin hu).symm ⟨(s.orderEmbOfFin hs) t, hsu ▸ Finset.orderEmbOfFin_mem _ hs t⟩ = t := by
  subst hsu
  exact (s.orderIsoOfFin hs).symm_apply_apply t

private def splitBigInvFun {m : Type*} {N : ℕ} (b : SplitBig m N) : Fin N → m ⊕ Fin 2 :=
  let k := b.1
  let a := b.2.1
  let h := b.2.2.1
  let S₀ := b.2.2.2.1
  let S₁ := b.2.2.2.2
  fun i =>
    if h0 : i ∈ S₀.1 then Sum.inr 0
    else if h1 : i ∈ S₁.1 then Sum.inr 1
    else
      have hcard : (Finset.univ \ (S₀.1 ∪ S₁.1)).card = N - k.1 := by
        have hdisj : Disjoint S₀.1 S₁.1 :=
          Finset.disjoint_left.mpr fun x hx0 hx1 => Finset.mem_compl.mp (S₁.2.1 hx1) hx0
        have hu : (S₀.1 ∪ S₁.1).card = k.1 := by
          rw [Finset.card_union_of_disjoint hdisj, S₀.2, S₁.2.2]
          have := Nat.lt_succ_iff.mp a.2; omega
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hu]
      let eInv := (Finset.univ \ (S₀.1 ∪ S₁.1)).orderIsoOfFin hcard
      Sum.inl (h (eInv.symm ⟨i, by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
        exact ⟨h0, h1⟩⟩))

/-- Exact multiset-fiber Gram expansion for ANY `U : Matrix (m ⊕ Fin 2) (Fin N) ℂ`:
`(1 / N!) ∑ f, ‖S(U, f)‖² = ∑_{k ≤ N} (1 / (N - k)!) ∑_h ∑_{a ≤ k} (1 / (a! (k - a)!)) ‖S(U, canonFun N k a h)‖²`. -/
theorem sum_normSq_gramSymSum_split {m : Type*} [Fintype m] [DecidableEq m]
    {N : ℕ} (U : Matrix (m ⊕ Fin 2) (Fin N) ℂ) :
    (∑ f : Fin N → m ⊕ Fin 2, Complex.normSq (gramSymSum U f)) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) =
    ∑ k : Fin (N + 1),
      (1 / ((Nat.factorial (N - k.1) : ℕ) : ℝ)) *
      ∑ h : Fin (N - k.1) → m,
        ∑ a : Fin (k.1 + 1),
          (1 / (((Nat.factorial a.1 * Nat.factorial (k.1 - a.1) : ℕ) : ℝ))) *
          Complex.normSq (gramSymSum U (canonFun N k.1 a.1
            (Nat.lt_succ_iff.mp k.2) (Nat.lt_succ_iff.mp a.2) h)) := by
  let rhs_term (k : Fin (N + 1)) (a : Fin (k.1 + 1)) (h : Fin (N - k.1) → m) : ℝ :=
    Complex.normSq (gramSymSum U (canonFun N k.1 a.1 (Nat.lt_succ_iff.mp k.2)
      (Nat.lt_succ_iff.mp a.2) h))
  -- Build exact bijection between `Fin N → m ⊕ Fin 2` and triples `(k, a, h, S₀, S₁)`!
  let eBig : (Fin N → m ⊕ Fin 2) ≃ SplitBig m N :=
    { toFun := fun f =>
        let k_val := (set0 f).card + (set1 f).card
        have hk : k_val < N + 1 := by have := card_inl_add_zero_add_one f; omega
        let k : Fin (N + 1) := ⟨k_val, hk⟩
        have ha : (set0 f).card < k_val + 1 := by omega
        let a : Fin (k.1 + 1) := ⟨(set0 f).card, ha⟩
        have hLcard : (setInl f).card = N - k_val := by have := card_inl_add_zero_add_one f; omega
        let h : Fin (N - k.1) → m := fun t =>
          let x := (setInl f).orderEmbOfFin hLcard t
          have hx : (f x).isLeft := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ hLcard t)).2
          sumGetLeft (f x) hx
        have hsub : set1 f ⊆ (set0 f)ᶜ := by
          intro i hi; simp only [Finset.mem_compl, set0, Finset.mem_filter, Finset.mem_univ, true_and]
          have e1 := (Finset.mem_filter.mp hi).2; rw [e1]
          exact fun h => absurd (Sum.inr.inj h) (by decide)
        ⟨k, a, (h, ⟨⟨set0 f, rfl⟩, ⟨set1 f, hsub, by change (set1 f).card = k_val - (set0 f).card; omega⟩⟩)⟩
      invFun := splitBigInvFun
      left_inv := fun f => by
        funext i
        dsimp only [splitBigInvFun]
        by_cases h0 : i ∈ set0 f
        · simp only [dif_pos h0]; exact ((Finset.mem_filter.mp h0).2).symm
        · simp only [dif_neg h0]
          by_cases h1 : i ∈ set1 f
          · simp only [dif_pos h1]; exact ((Finset.mem_filter.mp h1).2).symm
          · simp only [dif_neg h1]
            have hset_eq : Finset.univ \ (set0 f ∪ set1 f) = setInl f := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and,
                set0, set1, setInl, Finset.mem_filter, not_or]
              cases hf : f x with
              | inl _ => simp
              | inr b => fin_cases b <;> simp
            rw [sum_inl_getLeft]
            congr 1
            exact orderEmbOfFin_orderIsoOfFin_symm hset_eq _ _ _
      right_inv := by
        rintro ⟨⟨kv, hkv⟩, ⟨av, hav⟩, h, ⟨S₀, S₁⟩⟩
        have hright : ∀ (f : Fin N → m ⊕ Fin 2),
            f = splitBigInvFun ⟨⟨kv, hkv⟩, ⟨av, hav⟩, h, ⟨S₀, S₁⟩⟩ →
            (⟨⟨(set0 f).card + (set1 f).card, by have := card_inl_add_zero_add_one f; omega⟩,
              ⟨(set0 f).card, by dsimp only; omega⟩,
              (fun t =>
                let x := (setInl f).orderEmbOfFin (by dsimp only; have := card_inl_add_zero_add_one f; omega) t
                sumGetLeft (f x)
                  (Finset.mem_filter.mp
                    (show x ∈ Finset.univ.filter (fun i => (f i).isLeft) from
                      Finset.orderEmbOfFin_mem (setInl f) _ t)).2,
               ⟨⟨set0 f, rfl⟩, ⟨set1 f,
                 fun i hi => by
                   simp only [Finset.mem_compl, set0, Finset.mem_filter, Finset.mem_univ, true_and]
                   have e1 := (Finset.mem_filter.mp hi).2; rw [e1]
                   exact fun h => absurd (Sum.inr.inj h) (by decide),
                 by dsimp only; omega⟩⟩)⟩ : SplitBig m N) =
            ⟨⟨kv, hkv⟩, ⟨av, hav⟩, h, ⟨S₀, S₁⟩⟩ := by
          intro f hf_def
          have hf0 : set0 f = S₀.1 := by
            ext i; simp only [set0, Finset.mem_filter, Finset.mem_univ, true_and, hf_def, splitBigInvFun]
            by_cases h0 : i ∈ S₀.1
            · simp [h0]
            · by_cases h1 : i ∈ S₁.1 <;> simp [h0, h1]
          have hf1 : set1 f = S₁.1 := by
            ext i; simp only [set1, Finset.mem_filter, Finset.mem_univ, true_and, hf_def, splitBigInvFun]
            by_cases h0 : i ∈ S₀.1
            · have h1 : i ∉ S₁.1 := fun hc => Finset.mem_compl.mp (S₁.2.1 hc) h0
              simp [h0, h1]
            · by_cases h1 : i ∈ S₁.1 <;> simp [h0, h1]
          have hfL : setInl f = Finset.univ \ (S₀.1 ∪ S₁.1) := by
            ext i; simp only [setInl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
              Finset.mem_union, not_or, hf_def, splitBigInvFun]
            by_cases h0 : i ∈ S₀.1
            · simp [h0]
            · by_cases h1 : i ∈ S₁.1 <;> simp [h0, h1]
          have hk_val_eq : (set0 f).card + (set1 f).card = kv := by
            rw [hf0, hf1, S₀.2, S₁.2.2]; dsimp only at hav ⊢; omega
          have ha_val_eq : (set0 f).card = av := by rw [hf0, S₀.2]
          have hStep : ∀ (kv' : ℕ) (hkv' : kv' < N + 1) (hk' : kv' = kv)
              (av' : ℕ) (hav' : av' < kv' + 1) (ha' : av' = av)
              (h' : Fin (N - kv') → m) (hh' : ∀ (t : Fin (N - kv')), h' t = h ⟨t.1, by dsimp only; omega⟩)
              (S₀' : {S : Finset (Fin N) // S.card = av'}) (hS0' : S₀'.1 = S₀.1)
              (S₁' : {S : Finset (Fin N) // S ⊆ S₀'.1ᶜ ∧ S.card = kv' - av'}) (hS1' : S₁'.1 = S₁.1),
              (⟨⟨kv', hkv'⟩, ⟨av', hav'⟩, (h', ⟨S₀', S₁'⟩)⟩ : SplitBig m N) =
              ⟨⟨kv, hkv⟩, ⟨av, hav⟩, (h, ⟨S₀, S₁⟩)⟩ := by
            intro kv' hkv' hk' av' hav' ha' h' hh' S₀' hS0' S₁' hS1'
            subst hk'; subst ha'
            refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))))
            · funext t; exact hh' t
            · refine Sigma.ext (Subtype.ext hS0') ?_
              cases S₀' with | mk s0' hs0' =>
              cases S₀ with | mk s0 hs0 =>
              cases S₁' with | mk s1' hs1' =>
              cases S₁ with | mk s1 hs1 =>
              dsimp only at hS0' hS1'
              subst hS0'; subst hS1'
              exact heq_of_eq (Subtype.ext rfl)
          refine hStep _ _ hk_val_eq _ _ ha_val_eq _ ?_ _ hf0 _ hf1
          intro t
          have hmem : (setInl f).orderEmbOfFin (by have := card_inl_add_zero_add_one f; omega) t ∈
              Finset.univ \ (S₀.1 ∪ S₁.1) := hfL ▸ Finset.orderEmbOfFin_mem _ _ t
          have hnot0 : (setInl f).orderEmbOfFin (by have := card_inl_add_zero_add_one f; omega) t ∉ S₀.1 :=
            fun hc => (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_left S₁.1 hc)
          have hnot1 : (setInl f).orderEmbOfFin (by have := card_inl_add_zero_add_one f; omega) t ∉ S₁.1 :=
            fun hc => (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right S₀.1 hc)
          have hft : f ((setInl f).orderEmbOfFin (by have := card_inl_add_zero_add_one f; omega) t) =
              Sum.inl (h ⟨t.1, by dsimp only; omega⟩) := by
            rw [congr_fun hf_def ((setInl f).orderEmbOfFin (by have := card_inl_add_zero_add_one f; omega) t)]
            simp only [splitBigInvFun, dif_neg hnot0, dif_neg hnot1]
            congr 2
            have hsymm : ∀ (m1 m2 : ℕ) (hm : m1 = m2) (s u : Finset (Fin N)) (hsu : s = u)
                (hs : s.card = m1) (hu : u.card = m2) (t0 : Fin m1),
                (u.orderIsoOfFin hu).symm ⟨(s.orderEmbOfFin hs) t0, hsu ▸ Finset.orderEmbOfFin_mem _ hs t0⟩ =
                ⟨t0.1, hm ▸ t0.2⟩ := by
              intro m1 m2 hm s u hsu hs hu t0
              subst hm; subst hsu
              exact (s.orderIsoOfFin hs).symm_apply_apply t0
            exact hsymm (N - ((set0 f).card + (set1 f).card)) (N - kv) (by omega)
              (setInl f) (Finset.univ \ (S₀.1 ∪ S₁.1)) hfL _ _ t
          exact sumGetLeft_eq _ hft
        exact hright _ rfl }
  -- Compute cardinality of `SplitFiber N k a`: `choose N a * choose (N - a) (k - a)`
  have hFiber_card : ∀ (k : Fin (N + 1)) (a : Fin (k.1 + 1)),
      Fintype.card (SplitFiber N k a) = Nat.choose N a.1 * Nat.choose (N - a.1) (k.1 - a.1) := by
    intro k a
    rw [Fintype.card_sigma]
    have hinner : ∀ S₀ : {S : Finset (Fin N) // S.card = a.1},
        Fintype.card {S : Finset (Fin N) // S ⊆ S₀.1ᶜ ∧ S.card = k.1 - a.1} =
          Nat.choose (N - a.1) (k.1 - a.1) := fun S₀ => by
      have hc : (S₀.1ᶜ).card = N - a.1 := by
        have := Finset.card_compl_add_card S₀.1; rw [S₀.2, Fintype.card_fin] at this; omega
      have heq : Fintype.card {S : Finset (Fin N) // S ⊆ S₀.1ᶜ ∧ S.card = k.1 - a.1} =
          (Finset.powersetCard (k.1 - a.1) S₀.1ᶜ).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.mpr hS⟩
            invFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.mp hS⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      rw [heq, Finset.card_powersetCard, hc]
    simp only [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    congr 1
    have heq : Fintype.card {S : Finset (Fin N) // S.card = a.1} =
        (Finset.powersetCard a.1 (Finset.univ : Finset (Fin N))).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
          invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Apply `eBig` and notice every `f` in the fiber has the exact same `gramSymSum` as `canonFun`!
  let instSplitFiber (k : Fin (N + 1)) (a : Fin (k.1 + 1)) : Fintype (SplitFiber N k a) :=
    @Sigma.instFintype _ _ (fun _ => inferInstance) inferInstance
  let instSplitA (k : Fin (N + 1)) :
      Fintype (Σ a : Fin (k.1 + 1), (Fin (N - k.1) → m) × SplitFiber N k a) :=
    @Sigma.instFintype _ _ (fun a => @instFintypeProd _ _ inferInstance (instSplitFiber k a)) inferInstance
  let : Fintype (SplitBig m N) :=
    @Sigma.instFintype _ _ (fun k => instSplitA k) inferInstance
  have hsum_big :
      ∑ f : Fin N → m ⊕ Fin 2, Complex.normSq (gramSymSum U f) =
      ∑ k : Fin (N + 1), ∑ h : Fin (N - k.1) → m, ∑ a : Fin (k.1 + 1),
        ((Nat.choose N a.1 * Nat.choose (N - a.1) (k.1 - a.1) : ℕ) : ℝ) * rhs_term k a h := by
    rw [Fintype.sum_equiv eBig _ (fun b => Complex.normSq (gramSymSum U (eBig.symm b)))
      (fun f => by simp)]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_sigma]
    have hconst : ∀ (a : Fin (k.1 + 1)) (h : Fin (N - k.1) → m) (fib : SplitFiber N k a),
        Complex.normSq (gramSymSum U (eBig.symm ⟨k, a, (h, fib)⟩)) = rhs_term k a h := by
      intro a h ⟨S₀, S₁⟩
      let f := eBig.symm ⟨k, a, (h, ⟨S₀, S₁⟩)⟩
      have hback : eBig f = ⟨k, a, (h, ⟨S₀, S₁⟩)⟩ := eBig.apply_symm_apply _
      have hf0 : (set0 f).card = a.1 := by
        have := eBig.apply_symm_apply ⟨k, a, (h, ⟨S₀, S₁⟩)⟩
        have hS0 : set0 f = S₀.1 := by
          ext i; simp only [set0, Finset.mem_filter, Finset.mem_univ, true_and, f, eBig,
            Equiv.coe_fn_symm_mk, splitBigInvFun]
          by_cases h0 : i ∈ S₀.1
          · simp [h0]
          · by_cases h1 : i ∈ S₁.1 <;> simp [h0, h1]
        rw [hS0, S₀.2]
      have hf1 : (set1 f).card = k.1 - a.1 := by
        have hS1 : set1 f = S₁.1 := by
          ext i; simp only [set1, Finset.mem_filter, Finset.mem_univ, true_and, f, eBig,
            Equiv.coe_fn_symm_mk, splitBigInvFun]
          by_cases h0 : i ∈ S₀.1
          · have h1 : i ∉ S₁.1 := fun hc => Finset.mem_compl.mp (S₁.2.1 hc) h0
            simp [h0, h1]
          · by_cases h1 : i ∈ S₁.1 <;> simp [h0, h1]
        rw [hS1, S₁.2.2]
      have hseq : ∀ t : Fin (N - k.1),
          f ((setInl f).orderEmbOfFin (by have := card_inl_add_zero_add_one f; omega) t) = Sum.inl (h t) := by
        intro t
        have hfL : setInl f = Finset.univ \ (S₀.1 ∪ S₁.1) := by
          ext i; simp only [setInl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Finset.mem_union, not_or, f, eBig, Equiv.coe_fn_symm_mk, splitBigInvFun]
          by_cases h0 : i ∈ S₀.1
          · simp [h0]
          · by_cases h1 : i ∈ S₁.1 <;> simp [h0, h1]
        let x := (setInl f).orderEmbOfFin (by have := card_inl_add_zero_add_one f; omega) t
        have hmem : x ∈ Finset.univ \ (S₀.1 ∪ S₁.1) :=
          hfL ▸ Finset.orderEmbOfFin_mem (setInl f) _ t
        have hnot0 : x ∉ S₀.1 :=
          fun hc => (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_left S₁.1 hc)
        have hnot1 : x ∉ S₁.1 :=
          fun hc => (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right S₀.1 hc)
        change splitBigInvFun ⟨k, a, h, ⟨S₀, S₁⟩⟩ x = Sum.inl (h t)
        dsimp only [splitBigInvFun]
        rw [dif_neg hnot0, dif_neg hnot1]
        congr 2
        exact orderIsoOfFin_symm_orderEmbOfFin hfL _ _ t
      obtain ⟨π, hπ⟩ := exists_perm_eq_canonFun (Nat.lt_succ_iff.mp k.2) (Nat.lt_succ_iff.mp a.2)
        f hf0 hf1 h hseq
      simp only [rhs_term, ← hπ, gramSymSum_comp_perm]
      rfl
    simp_rw [Fintype.sum_prod_type, hconst, Finset.sum_const, Finset.card_univ, hFiber_card,
      nsmul_eq_mul]
    rw [Finset.sum_comm]
  rw [hsum_big, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hkN : k.1 ≤ N := Nat.lt_succ_iff.mp k.2
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hak : a.1 ≤ k.1 := Nat.lt_succ_iff.mp a.2
  have hfact : Fintype.card (Equiv.Perm (Fin N)) = Nat.factorial N := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hmult : Nat.choose N a.1 * Nat.choose (N - a.1) (k.1 - a.1) *
      (Nat.factorial (N - k.1) * (Nat.factorial a.1 * Nat.factorial (k.1 - a.1))) = Nat.factorial N := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (le_trans hak hkN)
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k.1 - a.1 ≤ N - a.1)
    have hsub : N - a.1 - (k.1 - a.1) = N - k.1 := by omega
    rw [hsub] at h2
    calc
      Nat.choose N a.1 * Nat.choose (N - a.1) (k.1 - a.1) *
          (Nat.factorial (N - k.1) * (Nat.factorial a.1 * Nat.factorial (k.1 - a.1)))
        = Nat.choose N a.1 * Nat.factorial a.1 *
            (Nat.choose (N - a.1) (k.1 - a.1) * Nat.factorial (k.1 - a.1) * Nat.factorial (N - k.1)) := by ring
      _ = Nat.choose N a.1 * Nat.factorial a.1 * Nat.factorial (N - a.1) := by rw [h2]
      _ = Nat.factorial N := h1
  have hfact_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hden1 : (0 : ℝ) < (Nat.factorial (N - k.1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hden2 : (0 : ℝ) < ((Nat.factorial a.1 * Nat.factorial (k.1 - a.1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have hmult_r : ((Nat.choose N a.1 * Nat.choose (N - a.1) (k.1 - a.1) : ℕ) : ℝ) *
      ((Nat.factorial (N - k.1) : ℝ) * ((Nat.factorial a.1 * Nat.factorial (k.1 - a.1) : ℕ) : ℝ)) =
      (Nat.factorial N : ℝ) := by exact_mod_cast hmult
  rw [hfact]
  simp only [rhs_term]
  field_simp [ne_of_gt hfact_pos, ne_of_gt hden1, ne_of_gt hden2]
  rw [← hmult_r]
  ring

/-! ### Part 2: Double-Border Matrix & Tridiagonal Sector Comparison Theorems -/

/-- The `(q + 2) × (q + 2)` double-border matrix built from `S`, vectors `x₁, x₂`, and `r ∈ [0, 1)`. -/
noncomputable def doubleBorderMat {q : ℕ} (S : Matrix (Fin q) (Fin q) ℂ)
    (x₁ x₂ : Fin q → ℂ) (r : ℝ) : Matrix (Fin (q + 2)) (Fin (q + 2)) ℂ :=
  let c : ℝ := (1 + r) / 2
  let s : ℝ := (1 - r) / 2
  Matrix.of fun i j =>
    if hi : i.1 < q then
      if hj : j.1 < q then
        S ⟨i.1, hi⟩ ⟨j.1, hj⟩ + x₁ ⟨i.1, hi⟩ * star (x₁ ⟨j.1, hj⟩) + x₂ ⟨i.1, hi⟩ * star (x₂ ⟨j.1, hj⟩)
      else if j.1 = q then
        x₁ ⟨i.1, hi⟩ * (Real.sqrt c : ℂ) + x₂ ⟨i.1, hi⟩ * (Real.sqrt s : ℂ)
      else
        x₁ ⟨i.1, hi⟩ * (Real.sqrt c : ℂ) - x₂ ⟨i.1, hi⟩ * (Real.sqrt s : ℂ)
    else if i.1 = q then
      if hj : j.1 < q then
        star (x₁ ⟨j.1, hj⟩) * (Real.sqrt c : ℂ) + star (x₂ ⟨j.1, hj⟩) * (Real.sqrt s : ℂ)
      else if j.1 = q then 1 else (r : ℂ)
    else
      if hj : j.1 < q then
        star (x₁ ⟨j.1, hj⟩) * (Real.sqrt c : ℂ) - star (x₂ ⟨j.1, hj⟩) * (Real.sqrt s : ℂ)
      else if j.1 = q then (r : ℂ) else 1

/-- 2-column double-border Gram extension appending `[0, √((1+r)/2), √((1-r)/2)]ᵀ` and
`[0, √((1+r)/2), -√((1-r)/2)]ᵀ` to `U`. -/
private noncomputable def doubleBorderGramUext {m : Type*} {q : ℕ}
    (U : Matrix (m ⊕ Fin 2) (Fin q) ℂ) (r : ℝ) : Matrix (m ⊕ Fin 2) (Fin (q + 2)) ℂ :=
  Matrix.of fun k j =>
    if h : j.1 < q then U k ⟨j.1, h⟩
    else if j.1 = q then
      match k with
      | Sum.inl _ => 0
      | Sum.inr 0 => (Real.sqrt ((1 + r) / 2) : ℂ)
      | Sum.inr 1 => (Real.sqrt ((1 - r) / 2) : ℂ)
    else
      match k with
      | Sum.inl _ => 0
      | Sum.inr 0 => (Real.sqrt ((1 + r) / 2) : ℂ)
      | Sum.inr 1 => -(Real.sqrt ((1 - r) / 2) : ℂ)

/-- Amplitude identity for the 2-column double-border extension `U_ext` using the transposition
involution `sw = swap q (q+1)` that cancels cross-terms `(0, 1)` and `(1, 0)` identically! -/
private lemma gramSymSum_doubleBorder_canon {m : Type*} [DecidableEq m] {q : ℕ}
    (U : Matrix (m ⊕ Fin 2) (Fin q) ℂ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let c : ℝ := (1 + r) / 2
    let s : ℝ := (1 - r) / 2
    (∀ (k n₀ : ℕ) (hk : k ≤ q + 2) (hn₀ : n₀ ≤ k) (h : Fin (q + 2 - k) → m),
      k < 2 → gramSymSum (doubleBorderGramUext U r) (canonFun (q + 2) k n₀ hk hn₀ h) = 0) ∧
    (∀ (k n₀ : ℕ) (hk : k ≤ q) (hn₀ : n₀ ≤ k + 2) (h : Fin (q - k) → m),
      gramSymSum (doubleBorderGramUext U r) (canonFun (q + 2) (k + 2) n₀ (by omega) hn₀ (fun t => h ⟨t.1, by omega⟩)) =
        (if h2 : 2 ≤ n₀ then
          (c : ℂ) * ((n₀ * (n₀ - 1) : ℕ) : ℂ) *
            gramSymSum U (canonFun q k (n₀ - 2) hk (by omega) h)
        else 0) -
        (if h2 : n₀ ≤ k then
          (s : ℂ) * (((k + 2 - n₀) * (k + 1 - n₀) : ℕ) : ℂ) *
            gramSymSum U (canonFun q k n₀ hk h2 h)
        else 0)) := by
  intro c s
  let Uext := doubleBorderGramUext U r
  have hc_nn : 0 ≤ c := by simp only [c]; linarith
  have hs_nn : 0 ≤ s := by simp only [s]; linarith
  have hsc : (Real.sqrt ((1 + r) / 2) : ℂ) * (Real.sqrt ((1 + r) / 2) : ℂ) = (c : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hc_nn
  have hss : (Real.sqrt ((1 - r) / 2) : ℂ) * (Real.sqrt ((1 - r) / 2) : ℂ) = (s : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hs_nn
  -- Step 1: Involution `sw = swap ⟨q, _⟩ ⟨q+1, _⟩` cancels `(0,1)` and `(1,0)` for EVERY `f`!
  let iq : Fin (q + 2) := ⟨q, by omega⟩
  let iq1 : Fin (q + 2) := ⟨q + 1, by omega⟩
  have hiq_ne : iq ≠ iq1 := by simp [iq, iq1, Fin.ext_iff]
  let sw : Equiv.Perm (Fin (q + 2)) := Equiv.swap iq iq1
  have hcancel : ∀ f : Fin (q + 2) → m ⊕ Fin 2,
      gramSymSum Uext f =
        ∑ τ : Equiv.Perm (Fin (q + 2)),
          (∏ i : Fin q, U (f (τ (Fin.castLE (by omega) i))) i) *
          (if f (τ iq) = Sum.inr 0 ∧ f (τ iq1) = Sum.inr 0 then (c : ℂ)
           else if f (τ iq) = Sum.inr 1 ∧ f (τ iq1) = Sum.inr 1 then -(s : ℂ)
           else 0) := by
    intro f
    have h2eq : (2 : ℂ) * gramSymSum Uext f =
        ∑ τ : Equiv.Perm (Fin (q + 2)),
          ((∏ j : Fin (q + 2), Uext (f (τ j)) j) + (∏ j : Fin (q + 2), Uext (f ((τ * sw) j)) j)) := by
      rw [two_mul, Finset.sum_add_distrib, gramSymSum]
      congr 1
      let mulSw : Equiv.Perm (Fin (q + 2)) ≃ Equiv.Perm (Fin (q + 2)) :=
        { toFun := fun τ => τ * sw
          invFun := fun τ => τ * sw
          left_inv := fun τ => by dsimp only; rw [mul_assoc, Equiv.swap_mul_self, mul_one]
          right_inv := fun τ => by dsimp only; rw [mul_assoc, Equiv.swap_mul_self, mul_one] }
      refine Fintype.sum_equiv mulSw _ _ fun τ => ?_
      change ∏ j : Fin (q + 2), Uext (f (τ j)) j = ∏ j : Fin (q + 2), Uext (f (((τ * sw) * sw) j)) j
      rw [mul_assoc, show sw * sw = 1 from Equiv.swap_mul_self iq iq1, mul_one]
    have hterm : ∀ τ : Equiv.Perm (Fin (q + 2)),
        (∏ j : Fin (q + 2), Uext (f (τ j)) j) + (∏ j : Fin (q + 2), Uext (f ((τ * sw) j)) j) =
        (2 : ℂ) * ((∏ i : Fin q, U (f (τ (Fin.castLE (by omega) i))) i) *
          (if f (τ iq) = Sum.inr 0 ∧ f (τ iq1) = Sum.inr 0 then (c : ℂ)
           else if f (τ iq) = Sum.inr 1 ∧ f (τ iq1) = Sum.inr 1 then -(s : ℂ)
           else 0)) := by
      intro τ
      have hsplit : ∀ ρ : Equiv.Perm (Fin (q + 2)),
          ∏ j : Fin (q + 2), Uext (f (ρ j)) j =
            (∏ i : Fin q, U (f (ρ (Fin.castLE (by omega) i))) i) *
            (Uext (f (ρ iq)) iq * Uext (f (ρ iq1)) iq1) := fun ρ => by
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        have hcast : i.castSucc.castSucc = Fin.castLE (by omega) i := Fin.ext rfl
        simp [Uext, doubleBorderGramUext, i.2, hcast]
      rw [hsplit τ, hsplit (τ * sw)]
      have hsame_q : (∏ i : Fin q, U (f ((τ * sw) (Fin.castLE (by omega) i))) i) =
          ∏ i : Fin q, U (f (τ (Fin.castLE (by omega) i))) i := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have h1 : Fin.castLE (by omega : q ≤ q + 2) i ≠ iq := by simp [iq, Fin.ext_iff]; omega
        have h2 : Fin.castLE (by omega : q ≤ q + 2) i ≠ iq1 := by simp [iq1, Fin.ext_iff]; omega
        simp [Equiv.Perm.mul_apply, sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hsame_q, ← mul_add]
      have hsw1 : (τ * sw) iq = τ iq1 := by simp [Equiv.Perm.mul_apply, sw]
      have hsw2 : (τ * sw) iq1 = τ iq := by simp [Equiv.Perm.mul_apply, sw]
      rw [hsw1, hsw2]
      have hpair :
          Uext (f (τ iq)) iq * Uext (f (τ iq1)) iq1 + Uext (f (τ iq1)) iq * Uext (f (τ iq)) iq1 =
          2 * (if f (τ iq) = Sum.inr 0 ∧ f (τ iq1) = Sum.inr 0 then (c : ℂ)
               else if f (τ iq) = Sum.inr 1 ∧ f (τ iq1) = Sum.inr 1 then -(s : ℂ)
               else 0) := by
        cases h1 : f (τ iq) with
        | inl a => simp [Uext, doubleBorderGramUext, iq, iq1]
        | inr b1 =>
          cases h2 : f (τ iq1) with
          | inl a => simp [Uext, doubleBorderGramUext, iq, iq1]
          | inr b2 =>
            fin_cases b1 <;> fin_cases b2
            · simp only [Uext, doubleBorderGramUext, Matrix.of_apply, iq, iq1, lt_irrefl, ↓reduceDIte, ↓reduceIte,
                show ¬(q + 1 < q) by omega, show ¬(q + 1 = q) by omega, Fin.zero_eta,
                and_self]
              linear_combination 2 * hsc
            · simp only [Uext, doubleBorderGramUext, Matrix.of_apply, iq, iq1, lt_irrefl, ↓reduceDIte, ↓reduceIte,
                show ¬(q + 1 < q) by omega, show ¬(q + 1 = q) by omega, Fin.zero_eta, Fin.mk_one,
                Sum.inr.injEq, show ¬((0 : Fin 2) = 1) by decide,
                show ¬((1 : Fin 2) = 0) by decide, and_false, false_and]
              ring
            · simp only [Uext, doubleBorderGramUext, Matrix.of_apply, iq, iq1, lt_irrefl, ↓reduceDIte, ↓reduceIte,
                show ¬(q + 1 < q) by omega, show ¬(q + 1 = q) by omega, Fin.zero_eta, Fin.mk_one,
                Sum.inr.injEq, show ¬((0 : Fin 2) = 1) by decide,
                show ¬((1 : Fin 2) = 0) by decide, and_false, false_and]
              ring
            · simp only [Uext, doubleBorderGramUext, Matrix.of_apply, iq, iq1, lt_irrefl, ↓reduceDIte, ↓reduceIte,
                show ¬(q + 1 < q) by omega, show ¬(q + 1 = q) by omega, Fin.mk_one,
                Sum.inr.injEq, show ¬((1 : Fin 2) = 0) by decide, and_self]
              linear_combination -2 * hss
      rw [hpair]; ring
    simp_rw [hterm, ← Finset.mul_sum] at h2eq
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2eq
  -- Helper: summing over `τ` with `f (τ iq) = v ∧ f (τ iq1) = v` for fixed `v ∈ {inr 0, inr 1}`
  -- decomposes via ordered distinct pairs `(y₁, y₂)` in `{y | f y = v}`!
  have hpair_sum : ∀ (f : Fin (q + 2) → m ⊕ Fin 2) (v : m ⊕ Fin 2)
      (g : Fin q → m ⊕ Fin 2),
      (∀ (y₁ y₂ : Fin (q + 2)), y₁ ≠ y₂ → f y₁ = v → f y₂ = v →
        ∃ e : Fin q ≃ {x : Fin (q + 2) // x ≠ y₁ ∧ x ≠ y₂}, ∀ i, f (e i).1 = g i) →
      ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (q + 2)) => f (τ iq) = v ∧ f (τ iq1) = v),
        ∏ i : Fin q, U (f (τ (Fin.castLE (by omega) i))) i =
      (((Finset.univ.filter fun y => f y = v).card *
        ((Finset.univ.filter fun y => f y = v).card - 1) : ℕ) : ℂ) * gramSymSum U g := by
    intro f v g hdrop
    let Sv := Finset.univ.filter fun y : Fin (q + 2) => f y = v
    let Pairs := (Sv ×ˢ Sv).filter fun p => p.1 ≠ p.2
    have hPairs_card : Pairs.card = Sv.card * (Sv.card - 1) := by
      have hmap : Pairs = Finset.map
          ⟨fun p : (Σ _ : Fin (q + 2), Fin (q + 2)) => (p.1, p.2),
           fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
             simp only [Prod.mk.injEq] at h
             exact Sigma.ext h.1 (heq_of_eq h.2)⟩
          (Sv.sigma fun y₁ => Sv.erase y₁) := by
        ext ⟨y₁, y₂⟩
        simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_sigma,
          Finset.mem_erase]
        constructor
        · rintro ⟨⟨h1, h2⟩, hne⟩; exact ⟨⟨y₁, y₂⟩, ⟨h1, hne.symm, h2⟩, rfl⟩
        · rintro ⟨⟨a', b'⟩, ⟨h1, hne, h2⟩, h⟩
          cases h
          exact ⟨⟨h1, h2⟩, hne.symm⟩
      rw [hmap, Finset.card_map, Finset.card_sigma]
      rw [Finset.sum_congr rfl fun y₁ hy₁ => Finset.card_erase_of_mem hy₁, Finset.sum_const, smul_eq_mul]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun τ : Equiv.Perm (Fin (q + 2)) => f (τ iq) = v ∧ f (τ iq1) = v)
      (t := Pairs) (g := fun τ => (τ iq, τ iq1))
      (f := fun τ => ∏ i : Fin q, U (f (τ (Fin.castLE (by omega) i))) i)
      (fun τ hτ => by
        have h := (Finset.mem_filter.mp hτ).2
        simp [Pairs, Sv, h.1, h.2, τ.injective.ne hiq_ne])
    rw [← hfib]
    have hconst_p : ∀ p ∈ Pairs,
        ∑ τ ∈ (Finset.univ.filter fun τ : Equiv.Perm (Fin (q + 2)) => f (τ iq) = v ∧ f (τ iq1) = v).filter
          (fun τ => (τ iq, τ iq1) = p),
          ∏ i : Fin q, U (f (τ (Fin.castLE (by omega) i))) i = gramSymSum U g := by
      rintro ⟨y₁, y₂⟩ hp
      simp only [Pairs, Sv, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨hy₁, hy₂⟩, hne⟩ := hp
      obtain ⟨e, he⟩ := hdrop y₁ y₂ hne hy₁ hy₂
      rw [gramSymSum]
      refine Finset.sum_bij
        (fun τ hτ =>
          have hpair : τ iq = y₁ ∧ τ iq1 = y₂ := Prod.mk.inj (Finset.mem_filter.mp hτ).2
          { toFun := fun i => e.symm ⟨τ (Fin.castLE (by omega) i),
              ⟨fun hc => by
                have := τ.injective (hc.trans hpair.1.symm)
                simp [iq, Fin.ext_iff] at this; omega,
               fun hc => by
                have := τ.injective (hc.trans hpair.2.symm)
                simp [iq1, Fin.ext_iff] at this; omega⟩⟩
            invFun := fun i =>
              let w := τ.symm (e i).1
              have hw1 : w ≠ iq := fun hc => (e i).2.1 (by
                have := congr_arg τ hc; simpa [w, hpair.1] using this)
              have hw2 : w ≠ iq1 := fun hc => (e i).2.2 (by
                have := congr_arg τ hc; simpa [w, hpair.2] using this)
              ⟨w.1, by
                have := w.2
                have hn1 : w.1 ≠ q := fun hv => hw1 (Fin.ext hv)
                have hn2 : w.1 ≠ q + 1 := fun hv => hw2 (Fin.ext hv)
                omega⟩
            left_inv := fun i => by ext; simp [Fin.castLE]
            right_inv := fun i => by
              have hcast : Fin.castLE (by omega : q ≤ q + 2) ⟨(τ.symm (e i).1).1, by
                have hw1 : τ.symm (e i).1 ≠ iq := fun hc => (e i).2.1 (by
                  have := congr_arg τ hc; simpa [hpair.1] using this)
                have hw2 : τ.symm (e i).1 ≠ iq1 := fun hc => (e i).2.2 (by
                  have := congr_arg τ hc; simpa [hpair.2] using this)
                have := (τ.symm (e i).1).2
                have hn1 : (τ.symm (e i).1).1 ≠ q := fun hv => hw1 (Fin.ext hv)
                have hn2 : (τ.symm (e i).1).1 ≠ q + 1 := fun hv => hw2 (Fin.ext hv)
                omega⟩ = τ.symm (e i).1 := Fin.ext rfl
              simp only [hcast, Equiv.apply_symm_apply, Subtype.coe_eta, Equiv.symm_apply_apply] })
        (fun _ _ => Finset.mem_univ _)
        (fun τ₁ hτ₁ τ₂ hτ₂ hσ => by
          have hp1 : τ₁ iq = y₁ ∧ τ₁ iq1 = y₂ := Prod.mk.inj (Finset.mem_filter.mp hτ₁).2
          have hp2 : τ₂ iq = y₁ ∧ τ₂ iq1 = y₂ := Prod.mk.inj (Finset.mem_filter.mp hτ₂).2
          refine Equiv.ext fun x => ?_
          by_cases hx : x.1 < q
          · have h1 := congr_arg (fun σ => (e (σ ⟨x.1, hx⟩)).1) hσ
            simpa [Fin.castLE] using h1
          · rcases (show x = iq ∨ x = iq1 by
              rcases (show x.1 = q ∨ x.1 = q + 1 by omega) with h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext h)) with rfl | rfl
            · rw [hp1.1, hp2.1]
            · rw [hp1.2, hp2.2])
        (fun σ _ => by
          let τ : Equiv.Perm (Fin (q + 2)) :=
            { toFun := fun x =>
                if hx : x.1 < q then (e (σ ⟨x.1, hx⟩)).1
                else if x.1 = q then y₁ else y₂
              invFun := fun y =>
                if hy1 : y = y₁ then iq
                else if hy2 : y = y₂ then iq1
                else Fin.castLE (by omega) (σ.symm (e.symm ⟨y, ⟨hy1, hy2⟩⟩))
              left_inv := fun x => by
                by_cases hx : x.1 < q
                · simp only [dif_pos hx, dif_neg (e _).2.1, dif_neg (e _).2.2,
                    Subtype.coe_eta, Equiv.symm_apply_apply]
                  ext; rfl
                · by_cases hxq : x.1 = q
                  · simp only [dif_neg hx, if_pos hxq, ↓reduceDIte]; exact Fin.ext hxq.symm
                  · have hx1 : x.1 = q + 1 := by omega
                    simp only [dif_neg hx, if_neg hxq, dif_neg hne.symm, ↓reduceDIte]
                    exact Fin.ext hx1.symm
              right_inv := fun y => by
                by_cases hy1 : y = y₁
                · subst hy1; simp [iq]
                · by_cases hy2 : y = y₂
                  · subst hy2; simp [iq1, hne.symm]
                  · simp [hy1, hy2] }
          refine ⟨τ, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨?_, ?_⟩, Prod.ext ?_ ?_⟩ <;> simp [τ, iq, iq1, hy₁, hy₂]
          · ext i; simp [τ, Fin.castLE])
        (fun τ hτ => by
          refine Finset.prod_congr rfl fun i _ => ?_
          dsimp only [Equiv.coe_fn_mk]
          have he' := he (e.symm ⟨τ (Fin.castLE (by omega) i), by
            have hpair : τ iq = y₁ ∧ τ iq1 = y₂ := Prod.mk.inj (Finset.mem_filter.mp hτ).2
            exact ⟨fun hc => by have := τ.injective (hc.trans hpair.1.symm); simp [iq, Fin.ext_iff] at this; omega,
                   fun hc => by have := τ.injective (hc.trans hpair.2.symm); simp [iq1, Fin.ext_iff] at this; omega⟩⟩)
          simp only [Equiv.apply_symm_apply] at he'
          rw [he'])
    rw [Finset.sum_congr rfl hconst_p, Finset.sum_const, hPairs_card, nsmul_eq_mul]
  constructor
  · -- Part (a): if `k < 2`, `gramSymSum Uext (canonFun ...) = 0`
    intro k n₀ hk hn₀ h hk2
    rw [hcancel]
    refine Finset.sum_eq_zero fun τ _ => ?_
    have hfalse0 : ¬(canonFun (q + 2) k n₀ hk hn₀ h (τ iq) = Sum.inr 0 ∧
        canonFun (q + 2) k n₀ hk hn₀ h (τ iq1) = Sum.inr 0) := by
      rintro ⟨h1, h2⟩
      have hge1 : q + 2 - k ≤ (τ iq).1 := by
        by_contra hlt; push Not at hlt; simp [canonFun, hlt] at h1
      have hge2 : q + 2 - k ≤ (τ iq1).1 := by
        by_contra hlt; push Not at hlt; simp [canonFun, hlt] at h2
      have hne : (τ iq).1 ≠ (τ iq1).1 := fun hv => hiq_ne (τ.injective (Fin.ext hv))
      have := (τ iq).2; have := (τ iq1).2; omega
    have hfalse1 : ¬(canonFun (q + 2) k n₀ hk hn₀ h (τ iq) = Sum.inr 1 ∧
        canonFun (q + 2) k n₀ hk hn₀ h (τ iq1) = Sum.inr 1) := by
      rintro ⟨h1, h2⟩
      have hge1 : q + 2 - k ≤ (τ iq).1 := by
        by_contra hlt; push Not at hlt; simp [canonFun, hlt] at h1
      have hge2 : q + 2 - k ≤ (τ iq1).1 := by
        by_contra hlt; push Not at hlt; simp [canonFun, hlt] at h2
      have hne : (τ iq).1 ≠ (τ iq1).1 := fun hv => hiq_ne (τ.injective (Fin.ext hv))
      have := (τ iq).2; have := (τ iq1).2; omega
    simp [hfalse0, hfalse1]
  · -- Part (b): `k + 2` formula!
    intro k n₀ hk hn₀ h
    let f := canonFun (q + 2) (k + 2) n₀ (by omega) hn₀ (fun t => h ⟨t.1, by omega⟩)
    rw [hcancel f]
    -- Split sum into `(0, 0)` and `(1, 1)` terms
    have hsplit_sum :
        ∑ τ : Equiv.Perm (Fin (q + 2)),
          (∏ i : Fin q, U (f (τ (Fin.castLE (by omega) i))) i) *
          (if f (τ iq) = Sum.inr 0 ∧ f (τ iq1) = Sum.inr 0 then (c : ℂ)
           else if f (τ iq) = Sum.inr 1 ∧ f (τ iq1) = Sum.inr 1 then -(s : ℂ) else 0) =
        (c : ℂ) * (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (q + 2)) =>
            f (τ iq) = Sum.inr 0 ∧ f (τ iq1) = Sum.inr 0),
            ∏ i : Fin q, U (f (τ (Fin.castLE (by omega) i))) i) -
        (s : ℂ) * (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (q + 2)) =>
            f (τ iq) = Sum.inr 1 ∧ f (τ iq1) = Sum.inr 1),
            ∏ i : Fin q, U (f (τ (Fin.castLE (by omega) i))) i) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h00 : f (τ iq) = Sum.inr 0 ∧ f (τ iq1) = Sum.inr 0
      · have h11 : ¬(f (τ iq) = Sum.inr 1 ∧ f (τ iq1) = Sum.inr 1) := by
          intro hc; rw [h00.1] at hc; exact absurd (Sum.inr.inj hc.1) (by decide)
        simp only [if_pos h00, if_neg h11, sub_zero]; ring
      · by_cases h11 : f (τ iq) = Sum.inr 1 ∧ f (τ iq1) = Sum.inr 1
        · simp only [if_neg h00, if_pos h11, zero_sub]; ring
        · simp [h00, h11]
    rw [hsplit_sum]
    have hcard_lt : ∀ {n : ℕ} (i : Fin n), (Finset.univ.filter fun j : Fin n => j < i).card = i.1 := by
      intro n i
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin i.1)))
        (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congr_arg Fin.val h))
        (fun t _ => ⟨⟨t.1, lt_trans t.2 i.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (⟨t.1, lt_trans t.2 i.2⟩ : Fin n) < i from t.2⟩,
          by ext; rfl⟩)).trans (by simp)
    have hcard0 : (Finset.univ.filter fun y : Fin (q + 2) => f y = Sum.inr 0).card = n₀ := by
      have hset : (Finset.univ.filter fun y : Fin (q + 2) => f y = Sum.inr 0) =
          Finset.univ.filter fun y : Fin (q + 2) => q - k ≤ y.1 ∧ y.1 < q - k + n₀ := by
        have hsub : q + 2 - (k + 2) = q - k := by omega
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, canonFun, hsub]
        by_cases h1 : y.1 < q - k
        · simp only [dif_pos h1, reduceCtorEq, false_iff]; omega
        · by_cases h2 : y.1 < q - k + n₀
          · simp only [dif_neg h1, if_pos h2, true_iff]; omega
          · simp only [dif_neg h1, if_neg h2, Sum.inr.injEq, show ¬((1 : Fin 2) = 0) by decide,
              false_iff]; omega
      rw [hset]
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin n₀)))
        (fun y hy => ⟨y.1 - (q - k), by have := (Finset.mem_filter.mp hy).2; omega⟩) ?_ ?_ ?_).trans (by simp)
      · intro _ _; exact Finset.mem_univ _
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 := (Finset.mem_filter.mp hy₁).2; have h2 := (Finset.mem_filter.mp hy₂).2
        exact Fin.ext (by have := congr_arg Fin.val heq; simp at this; omega)
      · intro t _
        refine ⟨⟨q - k + t.1, by omega⟩, ?_, by ext; dsimp only; omega⟩
        simp; omega
    have hcard1 : (Finset.univ.filter fun y : Fin (q + 2) => f y = Sum.inr 1).card = k + 2 - n₀ := by
      have hset : (Finset.univ.filter fun y : Fin (q + 2) => f y = Sum.inr 1) =
          Finset.univ.filter fun y : Fin (q + 2) => q - k + n₀ ≤ y.1 := by
        have hsub : q + 2 - (k + 2) = q - k := by omega
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, canonFun, hsub]
        by_cases h1 : y.1 < q - k
        · simp only [dif_pos h1, reduceCtorEq, false_iff]; omega
        · by_cases h2 : y.1 < q - k + n₀
          · simp only [dif_neg h1, if_pos h2, Sum.inr.injEq, show ¬((0 : Fin 2) = 1) by decide,
              false_iff]; omega
          · simp only [dif_neg h1, if_neg h2, true_iff]; omega
      rw [hset]
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (k + 2 - n₀))))
        (fun y hy => ⟨y.1 - (q - k + n₀), by
          have := (Finset.mem_filter.mp hy).2; have := y.2; omega⟩) ?_ ?_ ?_).trans (by simp)
      · intro _ _; exact Finset.mem_univ _
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 := (Finset.mem_filter.mp hy₁).2; have h2 := (Finset.mem_filter.mp hy₂).2
        exact Fin.ext (by have := congr_arg Fin.val heq; simp at this; omega)
      · intro t _
        refine ⟨⟨q - k + n₀ + t.1, by omega⟩, ?_, by ext; dsimp only; omega⟩
        simp
    congr 1
    · -- First term: `inr 0` pairs
      by_cases h2 : 2 ≤ n₀
      · rw [dif_pos h2]
        rw [hpair_sum f (Sum.inr 0) (canonFun q k (n₀ - 2) hk (by omega) h) ?_, hcard0, mul_assoc]
        intro y₁ y₂ hne hy₁ hy₂
        let rest := (Finset.univ.erase y₁).erase y₂
        have hrest_card : rest.card = q := by
          have hy₂_in : y₂ ∈ Finset.univ.erase y₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hy₂_in, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]; omega
        let eOrd := rest.orderIsoOfFin hrest_card
        refine ⟨{ toFun := fun i => ⟨(eOrd i).1, by
                    have hm := (eOrd i).2; simp only [rest, Finset.mem_erase] at hm
                    exact ⟨hm.2.1, hm.1⟩⟩
                  invFun := fun ⟨x, hx⟩ => eOrd.symm ⟨x, by simp [rest, hx.1, hx.2]⟩
                  left_inv := fun i => by simp
                  right_inv := fun ⟨x, hx⟩ => by simp }, ?_⟩
        intro i
        -- Since `y₁, y₂` both lie in `[q - k, q - k + n₀)`, removing them from `[0, q+2)` in order
        -- preserves `[0, q - k)` identically, shifts `[q - k, q - k + n₀)` to length `n₀ - 2`,
        -- and shifts `[q - k + n₀, q + 2)` to `[q - k + (n₀ - 2), q)`!
        have hy1_range : q - k ≤ y₁.1 ∧ y₁.1 < q - k + n₀ := by
          have hsub : q + 2 - (k + 2) = q - k := by omega
          simp only [f, canonFun, hsub] at hy₁
          by_cases h1' : y₁.1 < q - k
          · simp [h1'] at hy₁
          · by_cases h2' : y₁.1 < q - k + n₀
            · omega
            · simp [h1', h2'] at hy₁
        have hy2_range : q - k ≤ y₂.1 ∧ y₂.1 < q - k + n₀ := by
          have hsub : q + 2 - (k + 2) = q - k := by omega
          simp only [f, canonFun, hsub] at hy₂
          by_cases h1' : y₂.1 < q - k
          · simp [h1'] at hy₂
          · by_cases h2' : y₂.1 < q - k + n₀
            · omega
            · simp [h1', h2'] at hy₂
        -- Exact explicit formula for `(eOrd i).1` based on `i.1 < q - k`, `< q - k + (n₀ - 2)`, `≥`:
        let val := (eOrd i).1
        have hlt_count : (rest.filter fun x => x < val).card = i.1 := by
          -- Directly count elements of `rest` strictly less than `val` via `eOrd`!
          have hbij : (rest.filter fun x => x < val).card = (Finset.univ.filter fun j : Fin q => j < i).card := by
            refine Finset.card_bij (fun x hx => eOrd.symm ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hlt : (⟨x, (Finset.mem_filter.mp hx).1⟩ : ↥rest) < eOrd i := (Finset.mem_filter.mp hx).2
              exact (eOrd.symm.lt_iff_lt).mpr hlt |>.trans_eq (eOrd.symm_apply_apply i)
            · intro x₁ hx₁ x₂ hx₂ h
              have := congr_arg (fun j => (eOrd j).1) h
              simpa using this
            · intro j hj
              have hji : j < i := (Finset.mem_filter.mp hj).2
              refine ⟨(eOrd j).1, Finset.mem_filter.mpr ⟨(eOrd j).2, eOrd.strictMono hji⟩, by simp⟩
          rw [hbij]
          exact hcard_lt i
        have hval_ne1 : val ≠ y₁ := by
          have hm := (eOrd i).2; simp only [rest, Finset.mem_erase] at hm; exact hm.2.1
        have hval_ne2 : val ≠ y₂ := by
          have hm := (eOrd i).2; simp only [rest, Finset.mem_erase] at hm; exact hm.1
        have hlt_univ : (Finset.univ.filter fun x : Fin (q + 2) => x < val).card = val.1 :=
          hcard_lt val
        have hcard_rel : i.1 + (if y₁ < val then 1 else 0) + (if y₂ < val then 1 else 0) = val.1 := by
          rw [← hlt_count, ← hlt_univ]
          have hfilter_eq : rest.filter (fun x => x < val) =
              ((Finset.univ.filter (fun x : Fin (q + 2) => x < val)).erase y₁).erase y₂ := by
            ext x; simp only [rest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
          rw [hfilter_eq]
          by_cases h1 : y₁ < val <;> by_cases h2' : y₂ < val
          · have hm1 : y₁ ∈ Finset.univ.filter (fun x : Fin (q + 2) => x < val) := by simp [h1]
            have hm2 : y₂ ∈ (Finset.univ.filter (fun x : Fin (q + 2) => x < val)).erase y₁ :=
              Finset.mem_erase.mpr ⟨hne.symm, by simp [h2']⟩
            rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1]
            have hge2' : 2 ≤ (Finset.univ.filter (fun x : Fin (q + 2) => x < val)).card := by
              rw [hlt_univ]; have : y₁.1 ≠ y₂.1 := fun h => hne (Fin.ext h)
              have : y₁.1 < val.1 := h1; have : y₂.1 < val.1 := h2'; omega
            simp only [if_pos h1, if_pos h2']; omega
          · have hm1 : y₁ ∈ Finset.univ.filter (fun x : Fin (q + 2) => x < val) := by simp [h1]
            have hm2 : y₂ ∉ (Finset.univ.filter (fun x : Fin (q + 2) => x < val)).erase y₁ := by simp [h2']
            rw [Finset.erase_eq_of_notMem hm2, Finset.card_erase_of_mem hm1]
            have hge1' : 1 ≤ (Finset.univ.filter (fun x : Fin (q + 2) => x < val)).card := by
              rw [hlt_univ]; have : y₁.1 < val.1 := h1; omega
            simp only [if_pos h1, if_neg h2']; omega
          · have hm1 : y₁ ∉ Finset.univ.filter (fun x : Fin (q + 2) => x < val) := by simp [h1]
            have hm2 : y₂ ∈ Finset.univ.filter (fun x : Fin (q + 2) => x < val) := by simp [h2']
            rw [Finset.erase_eq_of_notMem hm1, Finset.card_erase_of_mem hm2]
            have hge1' : 1 ≤ (Finset.univ.filter (fun x : Fin (q + 2) => x < val)).card := by
              rw [hlt_univ]; have : y₂.1 < val.1 := h2'; omega
            simp only [if_neg h1, if_pos h2']; omega
          · have hm1 : y₁ ∉ Finset.univ.filter (fun x : Fin (q + 2) => x < val) := by simp [h1]
            have hm2 : y₂ ∉ Finset.univ.filter (fun x : Fin (q + 2) => x < val) := by simp [h2']
            rw [Finset.erase_eq_of_notMem hm1, Finset.erase_eq_of_notMem hm2]
            simp only [if_neg h1, if_neg h2']; omega
        have hsub : q + 2 - (k + 2) = q - k := by omega
        change f val = canonFun q k (n₀ - 2) hk (by omega) h i
        simp only [f, canonFun, hsub]
        have hne1' : val.1 ≠ y₁.1 := fun hv => hval_ne1 (Fin.ext hv)
        have hne2' : val.1 ≠ y₂.1 := fun hv => hval_ne2 (Fin.ext hv)
        by_cases hi1 : i.1 < q - k
        · have hv1 : val.1 < q - k := by
            by_contra hge; push Not at hge
            by_cases c1 : y₁ < val <;> by_cases c2 : y₂ < val
            · simp [c1, c2] at hcard_rel
              have : y₁.1 < val.1 := c1; have : y₂.1 < val.1 := c2
              have : y₁.1 ≠ y₂.1 := fun h => hne (Fin.ext h); omega
            · simp [c1, c2] at hcard_rel; have : y₁.1 < val.1 := c1; omega
            · simp [c1, c2] at hcard_rel; have : y₂.1 < val.1 := c2; omega
            · simp [c1, c2] at hcard_rel; omega
          have hval_eq : val.1 = i.1 := by
            have c1 : ¬(y₁ < val) := Fin.lt_def.not.mpr (by omega)
            have c2 : ¬(y₂ < val) := Fin.lt_def.not.mpr (by omega)
            simp [c1, c2] at hcard_rel; omega
          simp only [dif_pos hv1, dif_pos hi1]
          congr 2; ext; exact hval_eq
        · have hv_ge : ¬(val.1 < q - k) := by
            intro hlt
            have c1 : ¬(y₁ < val) := Fin.lt_def.not.mpr (by omega)
            have c2 : ¬(y₂ < val) := Fin.lt_def.not.mpr (by omega)
            simp [c1, c2] at hcard_rel; omega
          simp only [dif_neg hv_ge, dif_neg hi1]
          by_cases hi2 : i.1 < q - k + (n₀ - 2)
          · have hv2 : val.1 < q - k + n₀ := by
              by_cases c1 : y₁ < val <;> by_cases c2 : y₂ < val <;> simp [c1, c2] at hcard_rel <;> omega
            simp [hi2, hv2]
          · have hv2 : ¬(val.1 < q - k + n₀) := by
              intro hlt
              by_cases c1 : y₁ < val <;> by_cases c2 : y₂ < val <;> simp [c1, c2] at hcard_rel
              · omega
              · have : val.1 ≤ y₂.1 := Fin.le_iff_val_le_val.mp (not_lt.mp c2)
                omega
              · have : val.1 ≤ y₁.1 := Fin.le_iff_val_le_val.mp (not_lt.mp c1)
                omega
              · have : val.1 ≤ y₁.1 := Fin.le_iff_val_le_val.mp (not_lt.mp c1)
                have : val.1 ≤ y₂.1 := Fin.le_iff_val_le_val.mp (not_lt.mp c2)
                have : y₁.1 ≠ y₂.1 := fun h => hne (Fin.ext h); omega
            simp [hi2, hv2]
      · rw [dif_neg h2]
        have hzero : (Finset.univ.filter fun τ : Equiv.Perm (Fin (q + 2)) =>
            f (τ iq) = Sum.inr 0 ∧ f (τ iq1) = Sum.inr 0) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro τ hτ
          have h := (Finset.mem_filter.mp hτ).2
          have hsub : ({τ iq, τ iq1} : Finset (Fin (q + 2))) ⊆
              Finset.univ.filter fun y => f y = Sum.inr 0 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [h.1, h.2]
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair (τ.injective.ne hiq_ne), hcard0] at hc; omega
        rw [hzero, Finset.sum_empty, mul_zero]
    · -- Second term: `inr 1` pairs
      by_cases h2 : n₀ ≤ k
      · rw [dif_pos h2]
        have hsub1 : k + 2 - n₀ - 1 = k + 1 - n₀ := by omega
        rw [hpair_sum f (Sum.inr 1) (canonFun q k n₀ hk h2 h) ?_, hcard1, hsub1, mul_assoc]
        intro y₁ y₂ hne hy₁ hy₂
        let rest := (Finset.univ.erase y₁).erase y₂
        have hrest_card : rest.card = q := by
          have hy₂_in : y₂ ∈ Finset.univ.erase y₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hy₂_in, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]; omega
        let eOrd := rest.orderIsoOfFin hrest_card
        refine ⟨{ toFun := fun i => ⟨(eOrd i).1, by
                    have hm := (eOrd i).2; simp only [rest, Finset.mem_erase] at hm
                    exact ⟨hm.2.1, hm.1⟩⟩
                  invFun := fun ⟨x, hx⟩ => eOrd.symm ⟨x, by simp [rest, hx.1, hx.2]⟩
                  left_inv := fun i => by simp
                  right_inv := fun ⟨x, hx⟩ => by simp }, ?_⟩
        intro i
        have hy1_ge : q - k + n₀ ≤ y₁.1 := by
          have hsub : q + 2 - (k + 2) = q - k := by omega
          simp only [f, canonFun, hsub] at hy₁
          by_cases h1' : y₁.1 < q - k
          · simp [h1'] at hy₁
          · by_cases h2' : y₁.1 < q - k + n₀
            · simp [h1', h2'] at hy₁
            · omega
        have hy2_ge : q - k + n₀ ≤ y₂.1 := by
          have hsub : q + 2 - (k + 2) = q - k := by omega
          simp only [f, canonFun, hsub] at hy₂
          by_cases h1' : y₂.1 < q - k
          · simp [h1'] at hy₂
          · by_cases h2' : y₂.1 < q - k + n₀
            · simp [h1', h2'] at hy₂
            · omega
        let val := (eOrd i).1
        have hlt_count : (rest.filter fun x => x < val).card = i.1 := by
          have hbij : (rest.filter fun x => x < val).card = (Finset.univ.filter fun j : Fin q => j < i).card := by
            refine Finset.card_bij (fun x hx => eOrd.symm ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hlt : (⟨x, (Finset.mem_filter.mp hx).1⟩ : ↥rest) < eOrd i := (Finset.mem_filter.mp hx).2
              exact (eOrd.symm.lt_iff_lt).mpr hlt |>.trans_eq (eOrd.symm_apply_apply i)
            · intro x₁ hx₁ x₂ hx₂ h
              have := congr_arg (fun j => (eOrd j).1) h; simpa using this
            · intro j hj
              have hji : j < i := (Finset.mem_filter.mp hj).2
              refine ⟨(eOrd j).1, Finset.mem_filter.mpr ⟨(eOrd j).2, eOrd.strictMono hji⟩, by simp⟩
          rw [hbij]
          exact hcard_lt i
        have hlt_univ : (Finset.univ.filter fun x : Fin (q + 2) => x < val).card = val.1 :=
          hcard_lt val
        have hcard_rel : i.1 + (if y₁ < val then 1 else 0) + (if y₂ < val then 1 else 0) = val.1 := by
          rw [← hlt_count, ← hlt_univ]
          have hfilter_eq : rest.filter (fun x => x < val) =
              ((Finset.univ.filter (fun x : Fin (q + 2) => x < val)).erase y₁).erase y₂ := by
            ext x; simp only [rest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
          rw [hfilter_eq]
          by_cases h1 : y₁ < val <;> by_cases h2' : y₂ < val
          · have hm1 : y₁ ∈ Finset.univ.filter (fun x : Fin (q + 2) => x < val) := by simp [h1]
            have hm2 : y₂ ∈ (Finset.univ.filter (fun x : Fin (q + 2) => x < val)).erase y₁ :=
              Finset.mem_erase.mpr ⟨hne.symm, by simp [h2']⟩
            rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1]
            have : (Finset.univ.filter (fun x : Fin (q + 2) => x < val)).card = val.1 := hlt_univ
            have : y₁.1 ≠ y₂.1 := fun h => hne (Fin.ext h)
            have : y₁.1 < val.1 := h1; have : y₂.1 < val.1 := h2'
            simp only [if_pos h1, if_pos h2']; omega
          · have hm1 : y₁ ∈ Finset.univ.filter (fun x : Fin (q + 2) => x < val) := by simp [h1]
            have hm2 : y₂ ∉ (Finset.univ.filter (fun x : Fin (q + 2) => x < val)).erase y₁ := by simp [h2']
            rw [Finset.erase_eq_of_notMem hm2, Finset.card_erase_of_mem hm1]
            have : (Finset.univ.filter (fun x : Fin (q + 2) => x < val)).card = val.1 := hlt_univ
            have : y₁.1 < val.1 := h1
            simp only [if_pos h1, if_neg h2']; omega
          · have hm1 : y₁ ∉ Finset.univ.filter (fun x : Fin (q + 2) => x < val) := by simp [h1]
            have hm2 : y₂ ∈ Finset.univ.filter (fun x : Fin (q + 2) => x < val) := by simp [h2']
            rw [Finset.erase_eq_of_notMem hm1, Finset.card_erase_of_mem hm2]
            have : (Finset.univ.filter (fun x : Fin (q + 2) => x < val)).card = val.1 := hlt_univ
            have : y₂.1 < val.1 := h2'
            simp only [if_neg h1, if_pos h2']; omega
          · have hm1 : y₁ ∉ Finset.univ.filter (fun x : Fin (q + 2) => x < val) := by simp [h1]
            have hm2 : y₂ ∉ Finset.univ.filter (fun x : Fin (q + 2) => x < val) := by simp [h2']
            rw [Finset.erase_eq_of_notMem hm1, Finset.erase_eq_of_notMem hm2]
            simp only [if_neg h1, if_neg h2']; omega
        have hsub : q + 2 - (k + 2) = q - k := by omega
        change f val = canonFun q k n₀ hk h2 h i
        simp only [f, canonFun, hsub]
        by_cases hi1 : i.1 < q - k
        · have hv_eq : val.1 = i.1 := by
            by_cases c1 : y₁ < val <;> by_cases c2 : y₂ < val <;> simp [c1, c2] at hcard_rel
            · have : y₁.1 < val.1 := c1; have : y₂.1 < val.1 := c2; omega
            · have : y₁.1 < val.1 := c1; omega
            · have : y₂.1 < val.1 := c2; omega
            · omega
          have hv1 : val.1 < q - k := by omega
          simp only [dif_pos hv1, dif_pos hi1]; congr 2; ext; exact hv_eq
        · have hv_ge : ¬(val.1 < q - k) := by
            intro hlt
            have c1 : ¬(y₁ < val) := Fin.lt_def.not.mpr (by omega)
            have c2 : ¬(y₂ < val) := Fin.lt_def.not.mpr (by omega)
            simp [c1, c2] at hcard_rel; omega
          simp only [dif_neg hv_ge, dif_neg hi1]
          by_cases hi2 : i.1 < q - k + n₀
          · have hv2 : val.1 < q - k + n₀ := by
              by_cases c1 : y₁ < val <;> by_cases c2 : y₂ < val <;> simp [c1, c2] at hcard_rel
              · have : y₁.1 < val.1 := c1; omega
              · have : y₁.1 < val.1 := c1; omega
              · have : y₂.1 < val.1 := c2; omega
              · omega
            simp [hi2, hv2]
          · have hv2 : ¬(val.1 < q - k + n₀) := by
              intro hlt
              have c1 : ¬(y₁ < val) := Fin.lt_def.not.mpr (by omega)
              have c2 : ¬(y₂ < val) := Fin.lt_def.not.mpr (by omega)
              simp [c1, c2] at hcard_rel; omega
            simp [hi2, hv2]
      · rw [dif_neg h2]
        have hzero : (Finset.univ.filter fun τ : Equiv.Perm (Fin (q + 2)) =>
            f (τ iq) = Sum.inr 1 ∧ f (τ iq1) = Sum.inr 1) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro τ hτ
          have h := (Finset.mem_filter.mp hτ).2
          have hsub : ({τ iq, τ iq1} : Finset (Fin (q + 2))) ⊆
              Finset.univ.filter fun y => f y = Sum.inr 1 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [h.1, h.2]
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair (τ.injective.ne hiq_ne), hcard1] at hc; omega
        rw [hzero, Finset.sum_empty, mul_zero]

/-- Exact algebraic expansion of a sector's tridiagonal quadratic form on `α : Fin (k + 1) → ℂ`
splitting into even-`a` and odd-`a` tridiagonal blocks! -/
private lemma sector_normSq_sum_eq_even_odd_tridiag (k : ℕ) (c s : ℝ) (α : ℕ → ℂ) :
    ∑ n₀ ∈ Finset.range (k + 3),
      Complex.normSq
        ((if 2 ≤ n₀ then ((c * Real.sqrt ((n₀ * (n₀ - 1) : ℕ) : ℝ) : ℝ) : ℂ) * α (n₀ - 2) else 0) -
         (if n₀ ≤ k then ((s * Real.sqrt (((k + 2 - n₀) * (k + 1 - n₀) : ℕ) : ℝ) : ℝ) : ℂ) * α n₀ else 0)) =
    ∑ parity ∈ ({0, 1} : Finset ℕ),
      (let m := blockLen k parity
       let d (i : ℕ) : ℝ :=
         let a := 2 * i + parity
         c ^ 2 * (((a + 2) * (a + 1) : ℕ) : ℝ) + s ^ 2 * (((k - a + 2) * (k - a + 1) : ℕ) : ℝ)
       let e (i : ℕ) : ℝ :=
         let a := 2 * i + parity;
         -(c * s * Real.sqrt ((((a + 2) * (a + 1) * (k - a) * (k - a - 1) : ℕ) : ℝ)))
       let z : Fin m → ℂ := fun i => α (2 * i.1 + parity)
       (star z ⬝ᵥ (((tridiagMatrix m d e).map Complex.ofReal) *ᵥ z)).re) := by
  -- Expand LHS: `normSq (A - B) = normSq A + normSq B - 2 (A * star B).re`
  have hnorm_sub : ∀ u v : ℂ, Complex.normSq (u - v) =
      Complex.normSq u + Complex.normSq v - 2 * (u * star v).re := fun u v => by
    simp [Complex.normSq_apply]; ring
  have h1 :
      ∑ n₀ ∈ Finset.range (k + 3),
        Complex.normSq
          ((if 2 ≤ n₀ then ((c * Real.sqrt ((n₀ * (n₀ - 1) : ℕ) : ℝ) : ℝ) : ℂ) * α (n₀ - 2) else 0) -
           (if n₀ ≤ k then ((s * Real.sqrt (((k + 2 - n₀) * (k + 1 - n₀) : ℕ) : ℝ) : ℝ) : ℂ) * α n₀ else 0)) =
      (∑ a ∈ Finset.range (k + 1),
        (c ^ 2 * (((a + 2) * (a + 1) : ℕ) : ℝ) + s ^ 2 * (((k - a + 2) * (k - a + 1) : ℕ) : ℝ)) *
          Complex.normSq (α a)) -
      2 * (∑ a ∈ Finset.range (k - 1),
        (c * s * Real.sqrt ((((a + 2) * (a + 1) * (k - a) * (k - a - 1) : ℕ) : ℝ))) *
          (star (α a) * α (a + 2)).re) := by
    simp_rw [hnorm_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    -- First sum: shift `n₀ = a + 2` for `a ∈ range (k + 1)`
    have hA :
        ∑ n₀ ∈ Finset.range (k + 3),
          Complex.normSq (if 2 ≤ n₀ then ((c * Real.sqrt ((n₀ * (n₀ - 1) : ℕ) : ℝ) : ℝ) : ℂ) * α (n₀ - 2) else 0) =
        ∑ a ∈ Finset.range (k + 1), c ^ 2 * (((a + 2) * (a + 1) : ℕ) : ℝ) * Complex.normSq (α a) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [show ¬(2 ≤ 0) by omega, show ¬(2 ≤ 1) by omega, ↓reduceIte, map_zero, add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha2 : a + 1 + 1 = a + 2 := by omega
      have ha1 : a + 2 - 1 = a + 1 := by omega
      simp only [ha2, ha1, show 2 ≤ a + 2 by omega, ↓reduceIte, Nat.add_sub_cancel, map_mul,
        Complex.normSq_ofReal, ← sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    -- Second sum: `n₀ ≤ k` gives `a ∈ range (k + 1)`
    have hB :
        ∑ n₀ ∈ Finset.range (k + 3),
          Complex.normSq (if n₀ ≤ k then ((s * Real.sqrt (((k + 2 - n₀) * (k + 1 - n₀) : ℕ) : ℝ) : ℝ) : ℂ) * α n₀ else 0) =
        ∑ a ∈ Finset.range (k + 1), s ^ 2 * (((k - a + 2) * (k - a + 1) : ℕ) : ℝ) * Complex.normSq (α a) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [show ¬(k + 2 ≤ k) by omega, show ¬(k + 1 ≤ k) by omega, ↓reduceIte, map_zero, add_zero]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have h1' : k + 2 - a = k - a + 2 := by omega
      have h2' : k + 1 - a = k - a + 1 := by omega
      simp only [if_pos hak, h1', h2', map_mul, Complex.normSq_ofReal, ← sq, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    -- Cross sum: nonzero only when `2 ≤ n₀ ∧ n₀ ≤ k`, i.e., `n₀ = a + 2` for `a ∈ range (k - 1)`
    have hC :
        ∑ n₀ ∈ Finset.range (k + 3),
          2 * ((if 2 ≤ n₀ then ((c * Real.sqrt ((n₀ * (n₀ - 1) : ℕ) : ℝ) : ℝ) : ℂ) * α (n₀ - 2) else 0) *
               star (if n₀ ≤ k then ((s * Real.sqrt (((k + 2 - n₀) * (k + 1 - n₀) : ℕ) : ℝ) : ℝ) : ℂ) * α n₀ else 0)).re =
        2 * ∑ a ∈ Finset.range (k - 1),
          (c * s * Real.sqrt ((((a + 2) * (a + 1) * (k - a) * (k - a - 1) : ℕ) : ℝ))) *
            (star (α a) * α (a + 2)).re := by
      rw [← Finset.mul_sum]
      congr 1
      rcases (show k < 2 ∨ 2 ≤ k by omega) with hk2 | hk2
      · have hkm : k - 1 = 0 := by omega
        rw [hkm, Finset.range_zero, Finset.sum_empty]
        refine Finset.sum_eq_zero fun n₀ _ => ?_
        by_cases h2 : 2 ≤ n₀ <;> by_cases hk' : n₀ ≤ k
        · omega
        · simp [h2, hk']
        · simp [h2, hk']
        · simp [h2, hk']
      · have hk_rew : k + 1 = (k - 1) + 2 := by omega
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [show ¬(k + 2 ≤ k) by omega, show ¬(k + 1 ≤ k) by omega, ↓reduceIte,
          mul_zero, star_zero, Complex.zero_re, add_zero]
        conv_lhs => arg 1; rw [hk_rew]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [show ¬(2 ≤ 0) by omega, show ¬(2 ≤ 1) by omega, ↓reduceIte, zero_mul,
          Complex.zero_re, add_zero]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hak : a + 2 ≤ k := by have := Finset.mem_range.mp ha; omega
        have h1' : a + 1 + 1 = a + 2 := by omega
        have h2' : a + 2 - 1 = a + 1 := by omega
        have h3' : a + 2 - 2 = a := by omega
        have h4' : k + 2 - (a + 2) = k - a := by omega
        have h5' : k + 1 - (a + 2) = k - a - 1 := by omega
        simp only [h1', show 2 ≤ a + 2 by omega, hak, ↓reduceIte, h2', h3', h4', h5', star_mul,
          Complex.star_def, Complex.conj_ofReal]
        have hre_sym : (α a * star (α (a + 2))).re = (star (α a) * α (a + 2)).re := by
          have : α a * star (α (a + 2)) = star (star (α a) * α (a + 2)) := by simp [star_mul, mul_comm]
          rw [this, Complex.star_def, Complex.conj_re]
        have hsq : Real.sqrt (((a + 2) * (a + 1) : ℕ) : ℝ) * Real.sqrt (((k - a) * (k - a - 1) : ℕ) : ℝ) =
            Real.sqrt ((((a + 2) * (a + 1) * (k - a) * (k - a - 1) : ℕ) : ℝ)) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; ring
        have hmul_c :
            (((c * Real.sqrt (((a + 2) * (a + 1) : ℕ) : ℝ) : ℝ) : ℂ) * α a *
              ((starRingEnd ℂ) (α (a + 2)) * ((s * Real.sqrt (((k - a) * (k - a - 1) : ℕ) : ℝ) : ℝ) : ℂ))) =
            (((c * s * Real.sqrt ((((a + 2) * (a + 1) * (k - a) * (k - a - 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
              (α a * star (α (a + 2)))) := by
          rw [← hsq, Complex.star_def]; push_cast; ring
        rw [hmul_c, Complex.re_ofReal_mul, hre_sym]
        rfl
    rw [hA, hB, hC, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [h1]
  -- Now evaluate RHS: expand `star z ⬝ᵥ (tridiagMatrix m d e *ᵥ z)` for `parity ∈ {0, 1}`!
  have htridiag_quad : ∀ (m : ℕ) (d e : ℕ → ℝ) (z : Fin m → ℂ),
      (star z ⬝ᵥ (((tridiagMatrix m d e).map Complex.ofReal) *ᵥ z)).re =
        (∑ i : Fin m, d i.1 * Complex.normSq (z i)) +
        2 * (∑ i : Fin (m - 1),
          e i.1 * (star (z ⟨i.1, by omega⟩) * z ⟨i.1 + 1, by omega⟩).re) := by
    intro m d e z
    -- Expand `∑ i j : Fin m, (star (z i) * (tridiagMatrix m d e i j : ℂ) * z j).re`
    simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
    have hentry : ∀ i j : Fin m,
        (star (z i) * ((tridiagMatrix m d e i j : ℂ) * z j)).re =
          if i.1 = j.1 then d i.1 * Complex.normSq (z i)
          else if i.1 + 1 = j.1 then e i.1 * (star (z i) * z j).re
          else if j.1 + 1 = i.1 then e j.1 * (star (z j) * z i).re
          else 0 := fun i j => by
      simp only [tridiagMatrix, Matrix.of_apply]
      by_cases h1 : i.1 = j.1
      · have hij : i = j := Fin.ext h1; subst hij
        simp only [↓reduceIte]
        have : star (z i) * ((d i.1 : ℂ) * z i) = ((d i.1 * Complex.normSq (z i) : ℝ) : ℂ) := by
          rw [← mul_assoc, mul_comm (star (z i)), mul_assoc, star_mul_eq_normSq]; push_cast; ring
        rw [this, Complex.ofReal_re]
      · by_cases h2 : i.1 + 1 = j.1
        · simp only [if_neg h1, if_pos h2]
          have : star (z i) * ((e i.1 : ℂ) * z j) = (e i.1 : ℂ) * (star (z i) * z j) := by ring
          rw [this, Complex.re_ofReal_mul]
        · by_cases h3 : j.1 + 1 = i.1
          · simp only [if_neg h1, if_neg h2, if_pos h3]
            have : star (z i) * ((e j.1 : ℂ) * z j) = (e j.1 : ℂ) * (star (z i) * z j) := by ring
            have hconj : (star (z i) * z j).re = (star (z j) * z i).re := by
              have : star (z i) * z j = star (star (z j) * z i) := by simp [star_mul, mul_comm]
              rw [this, Complex.star_def, Complex.conj_re]
            rw [this, Complex.re_ofReal_mul, hconj]
          · simp [h1, h2, h3]
    simp_rw [hentry]
    -- Split the 3 disjoint conditions: diagonal `i = j`, superdiagonal `j = i + 1`, subdiagonal `i = j + 1`
    have hsplit_j : ∀ i : Fin m,
        ∑ j : Fin m,
          (if i.1 = j.1 then d i.1 * Complex.normSq (z i)
           else if i.1 + 1 = j.1 then e i.1 * (star (z i) * z j).re
           else if j.1 + 1 = i.1 then e j.1 * (star (z j) * z i).re else 0) =
        d i.1 * Complex.normSq (z i) +
        (if hi : i.1 + 1 < m then e i.1 * (star (z i) * z ⟨i.1 + 1, hi⟩).re else 0) +
        (if hi : 0 < i.1 then e (i.1 - 1) * (star (z ⟨i.1 - 1, by omega⟩) * z i).re else 0) := by
      intro i
      -- Rewrite as sum of 3 indicator sums
      have h3 : ∀ j : Fin m,
          (if i.1 = j.1 then d i.1 * Complex.normSq (z i)
           else if i.1 + 1 = j.1 then e i.1 * (star (z i) * z j).re
           else if j.1 + 1 = i.1 then e j.1 * (star (z j) * z i).re else 0) =
          (if i = j then d i.1 * Complex.normSq (z i) else 0) +
          (if i.1 + 1 = j.1 then e i.1 * (star (z i) * z j).re else 0) +
          (if j.1 + 1 = i.1 then e j.1 * (star (z j) * z i).re else 0) := fun j => by
        by_cases h1 : i.1 = j.1
        · have hij : i = j := Fin.ext h1; subst hij
          simp
        · have hij : i ≠ j := fun h => h1 (congr_arg Fin.val h)
          by_cases h2 : i.1 + 1 = j.1
          · have h3' : ¬(j.1 + 1 = i.1) := by omega
            simp [h1, hij, h2, h3']
          · by_cases h3' : j.1 + 1 = i.1 <;> simp [h1, hij, h2, h3']
      simp_rw [h3, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · simp
        · by_cases hi : i.1 + 1 < m
          · rw [dif_pos hi, Finset.sum_eq_single (⟨i.1 + 1, hi⟩ : Fin m)]
            · simp
            · intro j _ hj; simp [show ¬(i.1 + 1 = j.1) from fun h => hj (Fin.ext h.symm)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [dif_neg hi]
            refine Finset.sum_eq_zero fun j _ => ?_
            have : ¬(i.1 + 1 = j.1) := by have := j.2; omega
            simp [this]
      · by_cases hi : 0 < i.1
        · rw [dif_pos hi, Finset.sum_eq_single (⟨i.1 - 1, by omega⟩ : Fin m)]
          · simp [Nat.sub_add_cancel hi]
          · intro j _ hj; simp [show ¬(j.1 + 1 = i.1) from fun h => hj (Fin.ext (by dsimp only; omega))]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [dif_neg hi]
          refine Finset.sum_eq_zero fun j _ => ?_
          have : ¬(j.1 + 1 = i.1) := by omega
          simp [this]
    simp_rw [hsplit_j, Finset.sum_add_distrib]
    have hsup : ∑ i : Fin m, (if hi : i.1 + 1 < m then e i.1 * (star (z i) * z ⟨i.1 + 1, hi⟩).re else 0) =
        ∑ i : Fin (m - 1), e i.1 * (star (z ⟨i.1, by omega⟩) * z ⟨i.1 + 1, by omega⟩).re := by
      rcases m with _ | m'
      · simp
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, add_zero, Fin.val_castSucc]
        refine Finset.sum_congr rfl fun i _ => ?_
        have him : i.1 + 1 < m' + 1 := by omega
        simp only [dif_pos him]; rfl
    have hsub : ∑ i : Fin m, (if hi : 0 < i.1 then e (i.1 - 1) * (star (z ⟨i.1 - 1, by omega⟩) * z i).re else 0) =
        ∑ i : Fin (m - 1), e i.1 * (star (z ⟨i.1, by omega⟩) * z ⟨i.1 + 1, by omega⟩).re := by
      rcases m with _ | m'
      · simp
      · rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, zero_add, Fin.val_succ,
          Nat.succ_pos, Nat.add_sub_cancel]
        rfl
    rw [hsup, hsub]
    simp only [← Finset.mul_sum]
    ring
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  dsimp only
  rw [htridiag_quad, htridiag_quad]
  have hoff_fin0 :
      (∑ i : Fin (blockLen k 0 - 1),
        -(c * s * Real.sqrt ((((2 * i.1 + 0 + 2) * (2 * i.1 + 0 + 1) * (k - (2 * i.1 + 0)) * (k - (2 * i.1 + 0) - 1) : ℕ) : ℝ))) *
          (star (α (2 * i.1 + 0)) * α (2 * (i.1 + 1) + 0)).re) =
      ∑ i ∈ Finset.range (blockLen k 0 - 1),
        -(c * s * Real.sqrt ((((2 * i + 0 + 2) * (2 * i + 0 + 1) * (k - (2 * i + 0)) * (k - (2 * i + 0) - 1) : ℕ) : ℝ))) *
          (star (α (2 * i + 0)) * α (2 * (i + 1) + 0)).re :=
    Fin.sum_univ_eq_sum_range (fun i =>
      -(c * s * Real.sqrt ((((2 * i + 0 + 2) * (2 * i + 0 + 1) * (k - (2 * i + 0)) * (k - (2 * i + 0) - 1) : ℕ) : ℝ))) *
        (star (α (2 * i + 0)) * α (2 * (i + 1) + 0)).re) (blockLen k 0 - 1)
  have hoff_fin1 :
      (∑ i : Fin (blockLen k 1 - 1),
        -(c * s * Real.sqrt ((((2 * i.1 + 1 + 2) * (2 * i.1 + 1 + 1) * (k - (2 * i.1 + 1)) * (k - (2 * i.1 + 1) - 1) : ℕ) : ℝ))) *
          (star (α (2 * i.1 + 1)) * α (2 * (i.1 + 1) + 1)).re) =
      ∑ i ∈ Finset.range (blockLen k 1 - 1),
        -(c * s * Real.sqrt ((((2 * i + 1 + 2) * (2 * i + 1 + 1) * (k - (2 * i + 1)) * (k - (2 * i + 1) - 1) : ℕ) : ℝ))) *
          (star (α (2 * i + 1)) * α (2 * (i + 1) + 1)).re :=
    Fin.sum_univ_eq_sum_range (fun i =>
      -(c * s * Real.sqrt ((((2 * i + 1 + 2) * (2 * i + 1 + 1) * (k - (2 * i + 1)) * (k - (2 * i + 1) - 1) : ℕ) : ℝ))) *
        (star (α (2 * i + 1)) * α (2 * (i + 1) + 1)).re) (blockLen k 1 - 1)
  rw [hoff_fin0, hoff_fin1]
  -- Recombine even and odd diagonal sums into `range (k + 1)` and off-diagonal sums into `range (k - 1)`!
  have hdiag_split :
      (∑ i : Fin (blockLen k 0),
        (c ^ 2 * (((2 * i.1 + 0 + 2) * (2 * i.1 + 0 + 1) : ℕ) : ℝ) +
         s ^ 2 * (((k - (2 * i.1 + 0) + 2) * (k - (2 * i.1 + 0) + 1) : ℕ) : ℝ)) *
        Complex.normSq (α (2 * i.1 + 0))) +
      (∑ i : Fin (blockLen k 1),
        (c ^ 2 * (((2 * i.1 + 1 + 2) * (2 * i.1 + 1 + 1) : ℕ) : ℝ) +
         s ^ 2 * (((k - (2 * i.1 + 1) + 2) * (k - (2 * i.1 + 1) + 1) : ℕ) : ℝ)) *
        Complex.normSq (α (2 * i.1 + 1))) =
      ∑ a ∈ Finset.range (k + 1),
        (c ^ 2 * (((a + 2) * (a + 1) : ℕ) : ℝ) + s ^ 2 * (((k - a + 2) * (k - a + 1) : ℕ) : ℝ)) *
          Complex.normSq (α a) := by
    let F (a : ℕ) : ℝ :=
      (c ^ 2 * (((a + 2) * (a + 1) : ℕ) : ℝ) + s ^ 2 * (((k - a + 2) * (k - a + 1) : ℕ) : ℝ)) *
        Complex.normSq (α a)
    change (∑ i : Fin (blockLen k 0), F (2 * i.1 + 0)) + (∑ i : Fin (blockLen k 1), F (2 * i.1 + 1)) =
      ∑ a ∈ Finset.range (k + 1), F a
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun a => a % 2 = 0)]
    congr 1
    · refine Finset.sum_bij (fun i _ => 2 * i.1) ?_ ?_ ?_ (fun _ _ => by simp)
      · intro i _; simp only [Finset.mem_filter, Finset.mem_range]
        have := i.2; simp [blockLen] at this; omega
      · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
      · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha
        exact ⟨⟨a / 2, by simp [blockLen]; omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · refine Finset.sum_bij (fun i _ => 2 * i.1 + 1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i _; simp only [Finset.mem_filter, Finset.mem_range]
        have := i.2; simp [blockLen] at this; omega
      · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
      · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha
        exact ⟨⟨a / 2, by simp [blockLen]; omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  have hoff_split :
      (∑ i ∈ Finset.range (blockLen k 0 - 1),
        -(c * s * Real.sqrt ((((2 * i + 0 + 2) * (2 * i + 0 + 1) * (k - (2 * i + 0)) * (k - (2 * i + 0) - 1) : ℕ) : ℝ))) *
          (star (α (2 * i + 0)) * α (2 * (i + 1) + 0)).re) +
      (∑ i ∈ Finset.range (blockLen k 1 - 1),
        -(c * s * Real.sqrt ((((2 * i + 1 + 2) * (2 * i + 1 + 1) * (k - (2 * i + 1)) * (k - (2 * i + 1) - 1) : ℕ) : ℝ))) *
          (star (α (2 * i + 1)) * α (2 * (i + 1) + 1)).re) =
      -(∑ a ∈ Finset.range (k - 1),
        (c * s * Real.sqrt ((((a + 2) * (a + 1) * (k - a) * (k - a - 1) : ℕ) : ℝ))) *
          (star (α a) * α (a + 2)).re) := by
    let G (a : ℕ) : ℝ :=
      (c * s * Real.sqrt ((((a + 2) * (a + 1) * (k - a) * (k - a - 1) : ℕ) : ℝ))) *
        (star (α a) * α (a + 2)).re
    have hL0 : ∑ i ∈ Finset.range (blockLen k 0 - 1), -(G (2 * i)) =
        -(∑ i ∈ Finset.range (blockLen k 0 - 1), G (2 * i)) := by rw [Finset.sum_neg_distrib]
    have hL1 : ∑ i ∈ Finset.range (blockLen k 1 - 1), -(G (2 * i + 1)) =
        -(∑ i ∈ Finset.range (blockLen k 1 - 1), G (2 * i + 1)) := by rw [Finset.sum_neg_distrib]
    have heqG :
        (∑ i ∈ Finset.range (blockLen k 0 - 1), G (2 * i)) +
        (∑ i ∈ Finset.range (blockLen k 1 - 1), G (2 * i + 1)) =
        ∑ a ∈ Finset.range (k - 1), G a := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k - 1)) (fun a => a % 2 = 0)]
      congr 1
      · refine Finset.sum_bij (fun i _ => 2 * i) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          simp [blockLen] at hi; omega
        · intro i₁ _ i₂ _ h; omega
        · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha
          exact ⟨a / 2, Finset.mem_range.mpr (by simp [blockLen]; omega), by omega⟩
      · refine Finset.sum_bij (fun i _ => 2 * i + 1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          simp [blockLen] at hi; omega
        · intro i₁ _ i₂ _ h; omega
        · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha
          exact ⟨a / 2, Finset.mem_range.mpr (by simp [blockLen]; omega), by omega⟩
    have hrewrite0 :
        ∑ i ∈ Finset.range (blockLen k 0 - 1),
          -(c * s * Real.sqrt ((((2 * i + 0 + 2) * (2 * i + 0 + 1) * (k - (2 * i + 0)) * (k - (2 * i + 0) - 1) : ℕ) : ℝ))) *
            (star (α (2 * i + 0)) * α (2 * (i + 1) + 0)).re =
        ∑ i ∈ Finset.range (blockLen k 0 - 1), -(G (2 * i)) := by
      refine Finset.sum_congr rfl fun i _ => by simp only [G, add_zero, mul_add, mul_one]; ring
    have hrewrite1 :
        ∑ i ∈ Finset.range (blockLen k 1 - 1),
          -(c * s * Real.sqrt ((((2 * i + 1 + 2) * (2 * i + 1 + 1) * (k - (2 * i + 1)) * (k - (2 * i + 1) - 1) : ℕ) : ℝ))) *
            (star (α (2 * i + 1)) * α (2 * (i + 1) + 1)).re =
        ∑ i ∈ Finset.range (blockLen k 1 - 1), -(G (2 * i + 1)) := by
      refine Finset.sum_congr rfl fun i _ => by
        have h1 : 2 * (i + 1) + 1 = 2 * i + 1 + 2 := by omega
        simp only [G, h1]; ring
    rw [hrewrite0, hrewrite1, hL0, hL1, ← neg_add, heqG]
  linarith [hdiag_split, hoff_split]

/-- Gram matrix `U = [W; x₁ᴴ; x₂ᴴ]` for `S + x₁ x₁ᴴ + x₂ x₂ᴴ` where `S = Wᴴ W`. -/
private def doubleBorderGramU {q : ℕ} (W : Matrix (Fin q) (Fin q) ℂ) (x₁ x₂ : Fin q → ℂ) :
    Matrix (Fin q ⊕ Fin 2) (Fin q) ℂ :=
  Matrix.of fun k i =>
    match k with
    | Sum.inl a => W a i
    | Sum.inr 0 => star (x₁ i)
    | Sum.inr 1 => star (x₂ i)

/-- Normalized Gram sector amplitudes `α k h a = gramSymSum U (canonFun q k a h) / √(a! (k - a)!)`. -/
private noncomputable def doubleBorderAlpha {q : ℕ} (W : Matrix (Fin q) (Fin q) ℂ)
    (x₁ x₂ : Fin q → ℂ) (k : ℕ) (hk : k ≤ q) (h : Fin (q - k) → Fin q) (a : ℕ) : ℂ :=
  if ha : a ≤ k then
    gramSymSum (doubleBorderGramU W x₁ x₂) (canonFun q k a hk ha h) /
      ((Real.sqrt ((Nat.factorial a * Nat.factorial (k - a) : ℕ) : ℝ) : ℝ) : ℂ)
  else 0

/-- Exact sector expansion of `per(Wᴴ W + t₁ x₁ x₁ᴴ + t₂ x₂ x₂ᴴ).re` in terms of `doubleBorderAlpha`. -/
private lemma double_border_Bt_perm_eq {q : ℕ}
    (W : Matrix (Fin q) (Fin q) ℂ) (x₁ x₂ : Fin q → ℂ)
    (t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (((Wᴴ * W + (t₁ : ℂ) • vecMulVec x₁ (star x₁) + (t₂ : ℂ) • vecMulVec x₂ (star x₂)).permanent).re) =
      ∑ k : Fin (q + 1),
        (1 / ((Nat.factorial (q - k.1) : ℕ) : ℝ)) *
        ∑ h : Fin (q - k.1) → Fin q,
          ∑ parity ∈ ({0, 1} : Finset ℕ),
            let m := blockLen k.1 parity
            let z : Fin m → ℂ := fun i =>
              doubleBorderAlpha W x₁ x₂ k.1 (Nat.lt_succ_iff.mp k.2) h (2 * i.1 + parity)
            ∑ i : Fin m, (t₁ ^ (2 * i.1 + parity) * t₂ ^ (k.1 - (2 * i.1 + parity))) * Complex.normSq (z i) := by
  let U := doubleBorderGramU W x₁ x₂
  let Ut : Matrix (Fin q ⊕ Fin 2) (Fin q) ℂ := Matrix.of fun k i =>
    match k with
    | Sum.inl a => W a i
    | Sum.inr 0 => (Real.sqrt t₁ : ℂ) * star (x₁ i)
    | Sum.inr 1 => (Real.sqrt t₂ : ℂ) * star (x₂ i)
  have hUt_eq : Utᴴ * Ut = Wᴴ * W + (t₁ : ℂ) • vecMulVec x₁ (star x₁) + (t₂ : ℂ) • vecMulVec x₂ (star x₂) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, Ut, Matrix.of_apply, vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, star_mul, star_star]
    have hsr1 : star (Real.sqrt t₁ : ℂ) = (Real.sqrt t₁ : ℂ) := Complex.conj_ofReal _
    have hsr2 : star (Real.sqrt t₂ : ℂ) = (Real.sqrt t₂ : ℂ) := Complex.conj_ofReal _
    have h1 : (Real.sqrt t₁ : ℂ) * (Real.sqrt t₁ : ℂ) = (t₁ : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (le_of_lt ht₁)
    have h2 : (Real.sqrt t₂ : ℂ) * (Real.sqrt t₂ : ℂ) = (t₂ : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (le_of_lt ht₂)
    rw [hsr1, hsr2]
    linear_combination (x₁ i * star (x₁ j)) * h1 + (x₂ i * star (x₂ j)) * h2
  rw [← hUt_eq, permanent_conjTranspose_mul_self_re_eq, sum_normSq_gramSymSum_split Ut]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk_le : k.1 ≤ q := Nat.lt_succ_iff.mp k.2
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  have hUt_amp : ∀ (a : ℕ) (ha : a ≤ k.1),
      (1 / ((Nat.factorial a * Nat.factorial (k.1 - a) : ℕ) : ℝ)) *
        Complex.normSq (gramSymSum Ut (canonFun q k.1 a hk_le ha h)) =
      (t₁ ^ a * t₂ ^ (k.1 - a)) * Complex.normSq (doubleBorderAlpha W x₁ x₂ k.1 hk_le h a) := by
    intro a ha
    have hscale : gramSymSum Ut (canonFun q k.1 a hk_le ha h) =
        (Real.sqrt t₁ : ℂ) ^ a * (Real.sqrt t₂ : ℂ) ^ (k.1 - a) *
          gramSymSum U (canonFun q k.1 a hk_le ha h) := by
      rw [gramSymSum, gramSymSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hf0 : (Finset.univ.filter fun i : Fin q => canonFun q k.1 a hk_le ha h (τ i) = Sum.inr 0).card = a := by
        have hbij : (Finset.univ.filter fun i : Fin q => canonFun q k.1 a hk_le ha h (τ i) = Sum.inr 0).card =
            (Finset.univ.filter fun j : Fin q => q - k.1 ≤ j.1 ∧ j.1 < q - k.1 + a).card := by
          refine Finset.card_bij (fun i _ => τ i)
            (fun i hi => by
              have hfi := (Finset.mem_filter.mp hi).2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              simp only [canonFun] at hfi
              by_cases h1 : (τ i).1 < q - k.1
              · simp [h1] at hfi
              · by_cases h2 : (τ i).1 < q - k.1 + a
                · omega
                · simp [h1, h2] at hfi)
            (fun _ _ _ _ he => τ.injective he)
            (fun j hj => ⟨τ.symm j,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have h2 := (Finset.mem_filter.mp hj).2
                rw [Equiv.apply_symm_apply, canonFun, dif_neg (by omega), if_pos h2.2]⟩,
              by simp⟩)
        rw [hbij]
        exact (Finset.card_bij (t := (Finset.univ : Finset (Fin a)))
          (fun j hj => ⟨j.1 - (q - k.1), by have := (Finset.mem_filter.mp hj).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ he => Fin.ext (by have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; have := congr_arg Fin.val he; simp at this; omega))
          (fun t _ => ⟨⟨q - k.1 + t.1, by omega⟩, by simp; omega, by ext; dsimp only; omega⟩)).trans (by simp)
      have hf1 : (Finset.univ.filter fun i : Fin q => canonFun q k.1 a hk_le ha h (τ i) = Sum.inr 1).card = k.1 - a := by
        have hbij : (Finset.univ.filter fun i : Fin q => canonFun q k.1 a hk_le ha h (τ i) = Sum.inr 1).card =
            (Finset.univ.filter fun j : Fin q => q - k.1 + a ≤ j.1).card := by
          refine Finset.card_bij (fun i _ => τ i)
            (fun i hi => by
              have hfi := (Finset.mem_filter.mp hi).2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              simp only [canonFun] at hfi
              by_cases h1 : (τ i).1 < q - k.1
              · simp [h1] at hfi
              · by_cases h2 : (τ i).1 < q - k.1 + a
                · simp [h1, h2] at hfi
                · omega)
            (fun _ _ _ _ he => τ.injective he)
            (fun j hj => ⟨τ.symm j,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have h2 := (Finset.mem_filter.mp hj).2
                rw [Equiv.apply_symm_apply, canonFun, dif_neg (by omega), if_neg (by omega)]⟩,
              by simp⟩)
        rw [hbij]
        exact (Finset.card_bij (t := (Finset.univ : Finset (Fin (k.1 - a))))
          (fun j hj => ⟨j.1 - (q - k.1 + a), by have := (Finset.mem_filter.mp hj).2; have := j.2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ he => Fin.ext (by have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; have := congr_arg Fin.val he; simp at this; omega))
          (fun t _ => ⟨⟨q - k.1 + a + t.1, by omega⟩, by simp, by ext; dsimp only; omega⟩)).trans (by simp)
      have hfactor : ∀ i : Fin q,
          Ut (canonFun q k.1 a hk_le ha h (τ i)) i =
            (match canonFun q k.1 a hk_le ha h (τ i) with
             | Sum.inl _ => (1 : ℂ) | Sum.inr 0 => (Real.sqrt t₁ : ℂ) | Sum.inr 1 => (Real.sqrt t₂ : ℂ)) *
            U (canonFun q k.1 a hk_le ha h (τ i)) i := fun i => by
        cases canonFun q k.1 a hk_le ha h (τ i) with
        | inl _ => simp [Ut, U, doubleBorderGramU]
        | inr b => fin_cases b <;> simp [Ut, U, doubleBorderGramU]
      simp_rw [hfactor, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin q => canonFun q k.1 a hk_le ha h (τ i) = Sum.inr 0)]
      have hP0 : ∏ i ∈ Finset.univ.filter (fun i : Fin q => canonFun q k.1 a hk_le ha h (τ i) = Sum.inr 0),
          (match canonFun q k.1 a hk_le ha h (τ i) with
           | Sum.inl _ => (1 : ℂ) | Sum.inr 0 => (Real.sqrt t₁ : ℂ) | Sum.inr 1 => (Real.sqrt t₂ : ℂ)) =
          (Real.sqrt t₁ : ℂ) ^ a := by
        conv_rhs => rw [← hf0]
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [hP0]; congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not
        (Finset.univ.filter (fun i : Fin q => ¬canonFun q k.1 a hk_le ha h (τ i) = Sum.inr 0))
        (fun i : Fin q => canonFun q k.1 a hk_le ha h (τ i) = Sum.inr 1)]
      have hP1_set : (Finset.univ.filter (fun i : Fin q => ¬canonFun q k.1 a hk_le ha h (τ i) = Sum.inr 0)).filter
          (fun i : Fin q => canonFun q k.1 a hk_le ha h (τ i) = Sum.inr 1) =
          Finset.univ.filter (fun i : Fin q => canonFun q k.1 a hk_le ha h (τ i) = Sum.inr 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro h1 h0; rw [h1] at h0; exact absurd (Sum.inr.inj h0) (by decide)
      have hP1 : ∏ i ∈ Finset.univ.filter (fun i : Fin q => canonFun q k.1 a hk_le ha h (τ i) = Sum.inr 1),
          (match canonFun q k.1 a hk_le ha h (τ i) with
           | Sum.inl _ => (1 : ℂ) | Sum.inr 0 => (Real.sqrt t₁ : ℂ) | Sum.inr 1 => (Real.sqrt t₂ : ℂ)) =
          (Real.sqrt t₂ : ℂ) ^ (k.1 - a) := by
        conv_rhs => rw [← hf1]
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      have hPL : ∏ i ∈ (Finset.univ.filter (fun i : Fin q => ¬canonFun q k.1 a hk_le ha h (τ i) = Sum.inr 0)).filter
          (fun i : Fin q => ¬canonFun q k.1 a hk_le ha h (τ i) = Sum.inr 1),
          (match canonFun q k.1 a hk_le ha h (τ i) with
           | Sum.inl _ => (1 : ℂ) | Sum.inr 0 => (Real.sqrt t₁ : ℂ) | Sum.inr 1 => (Real.sqrt t₂ : ℂ)) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases hf : canonFun q k.1 a hk_le ha h (τ i) with
        | inl _ => rfl
        | inr b => fin_cases b <;> simp [hf] at hi
      rw [hP1_set, hP1, hPL, mul_one]
    rw [hscale]
    simp only [doubleBorderAlpha, dif_pos ha, map_div₀, map_mul, map_pow, Complex.normSq_ofReal, ← sq,
      Real.sq_sqrt (le_of_lt ht₁), Real.sq_sqrt (le_of_lt ht₂), Real.sq_sqrt (Nat.cast_nonneg _), U]
    ring
  have hsum_rew :
      ∑ a : Fin (k.1 + 1),
        (1 / ((Nat.factorial a.1 * Nat.factorial (k.1 - a.1) : ℕ) : ℝ)) *
          Complex.normSq (gramSymSum Ut (canonFun q k.1 a.1 hk_le (Nat.lt_succ_iff.mp a.2) h)) =
      ∑ a ∈ Finset.range (k.1 + 1), (t₁ ^ a * t₂ ^ (k.1 - a)) * Complex.normSq (doubleBorderAlpha W x₁ x₂ k.1 hk_le h a) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => hUt_amp a.1 (Nat.lt_succ_iff.mp a.2)
  rw [hsum_rew, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k.1 + 1)) (fun a => a % 2 = 0)]
  congr 1
  · refine (Finset.sum_bij (fun i _ => 2 * i.1) ?_ ?_ ?_ (fun _ _ => by simp)).symm
    · intro i _; simp only [Finset.mem_filter, Finset.mem_range]
      have := i.2; simp [blockLen] at this; omega
    · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha
      exact ⟨⟨a / 2, by simp [blockLen]; omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · refine (Finset.sum_bij (fun i _ => 2 * i.1 + 1) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro i _; simp only [Finset.mem_filter, Finset.mem_range]
      have := i.2; simp [blockLen] at this; omega
    · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha
      exact ⟨⟨a / 2, by simp [blockLen]; omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

/-- Gram factorization `(doubleBorderGramUext U r)ᴴ * (doubleBorderGramUext U r) = doubleBorderMat (Wᴴ W) x₁ x₂ r`. -/
private lemma double_border_Uext_conjTranspose_mul_self {q : ℕ}
    (W : Matrix (Fin q) (Fin q) ℂ) (x₁ x₂ : Fin q → ℂ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (doubleBorderGramUext (doubleBorderGramU W x₁ x₂) r)ᴴ *
      doubleBorderGramUext (doubleBorderGramU W x₁ x₂) r =
    doubleBorderMat (Wᴴ * W) x₁ x₂ r := by
  have hc_nn : 0 ≤ (1 + r) / 2 := by linarith
  have hs_nn : 0 ≤ (1 - r) / 2 := by linarith
  ext i j
  have hsc : (Real.sqrt ((1 + r) / 2) : ℂ) * (Real.sqrt ((1 + r) / 2) : ℂ) = (((1 + r) / 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hc_nn
  have hss : (Real.sqrt ((1 - r) / 2) : ℂ) * (Real.sqrt ((1 - r) / 2) : ℂ) = (((1 - r) / 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hs_nn
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
    doubleBorderGramUext, doubleBorderGramU, doubleBorderMat, Matrix.of_apply]
  by_cases hi : i.1 < q <;> by_cases hj : j.1 < q
  · simp only [dif_pos hi, dif_pos hj, star_star]; ring
  · by_cases hjq : j.1 = q
    · simp only [dif_pos hi, dif_neg hj, if_pos hjq, mul_zero, Finset.sum_const_zero, zero_add,
        star_star]
    · simp only [dif_pos hi, dif_neg hj, if_neg hjq, mul_zero, Finset.sum_const_zero, zero_add,
        star_star]; ring
  · by_cases hiq : i.1 = q
    · simp only [dif_neg hi, if_pos hiq, dif_pos hj, star_zero, zero_mul, Finset.sum_const_zero,
        zero_add, Complex.star_def, Complex.conj_ofReal]; ring
    · simp only [dif_neg hi, if_neg hiq, dif_pos hj, star_zero, zero_mul, Finset.sum_const_zero,
        zero_add, star_neg, Complex.star_def, Complex.conj_ofReal]; ring
  · by_cases hiq : i.1 = q <;> by_cases hjq : j.1 = q
    · simp only [dif_neg hi, dif_neg hj, if_pos hiq, if_pos hjq, star_zero, zero_mul,
        Finset.sum_const_zero, zero_add, Complex.star_def, Complex.conj_ofReal]
      rw [hsc, hss]; push_cast; ring
    · simp only [dif_neg hi, dif_neg hj, if_pos hiq, if_neg hjq, star_zero, zero_mul,
        Finset.sum_const_zero, zero_add, Complex.star_def, Complex.conj_ofReal, mul_neg]
      rw [hsc, hss]; push_cast; ring
    · simp only [dif_neg hi, dif_neg hj, if_neg hiq, if_pos hjq, star_zero, zero_mul,
        Finset.sum_const_zero, zero_add, star_neg, Complex.star_def, Complex.conj_ofReal, neg_mul]
      rw [hsc, hss]; push_cast; ring
    · simp only [dif_neg hi, dif_neg hj, if_neg hiq, if_neg hjq, star_zero, zero_mul,
        Finset.sum_const_zero, zero_add, star_neg, Complex.star_def, Complex.conj_ofReal, neg_mul,
        mul_neg, neg_neg]
      rw [hsc, hss]; push_cast; ring

/-- Exact tridiagonal sector expansion of `per(doubleBorderMat (Wᴴ W) x₁ x₂ r).re` in terms of `doubleBorderAlpha`. -/
private lemma double_border_mat_perm_eq {q : ℕ}
    (W : Matrix (Fin q) (Fin q) ℂ) (x₁ x₂ : Fin q → ℂ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let c : ℝ := (1 + r) / 2
    let s : ℝ := (1 - r) / 2
    ((doubleBorderMat (Wᴴ * W) x₁ x₂ r).permanent).re =
      ∑ k : Fin (q + 1),
        (1 / ((Nat.factorial (q - k.1) : ℕ) : ℝ)) *
        ∑ h : Fin (q - k.1) → Fin q,
          ∑ parity ∈ ({0, 1} : Finset ℕ),
            let m := blockLen k.1 parity
            let d (i : ℕ) : ℝ :=
              let a := 2 * i + parity
              c ^ 2 * (((a + 2) * (a + 1) : ℕ) : ℝ) + s ^ 2 * (((k.1 - a + 2) * (k.1 - a + 1) : ℕ) : ℝ)
            let e (i : ℕ) : ℝ :=
              let a := 2 * i + parity;
              -(c * s * Real.sqrt ((((a + 2) * (a + 1) * (k.1 - a) * (k.1 - a - 1) : ℕ) : ℝ)))
            let z : Fin m → ℂ := fun i =>
              doubleBorderAlpha W x₁ x₂ k.1 (Nat.lt_succ_iff.mp k.2) h (2 * i.1 + parity)
            (star z ⬝ᵥ (((tridiagMatrix m d e).map Complex.ofReal) *ᵥ z)).re := by
  intro c s
  let U := doubleBorderGramU W x₁ x₂
  let Uext := doubleBorderGramUext U r
  have hUext_eq : Uextᴴ * Uext = doubleBorderMat (Wᴴ * W) x₁ x₂ r :=
    double_border_Uext_conjTranspose_mul_self W x₁ x₂ r hr0 hr1
  rw [← hUext_eq, permanent_conjTranspose_mul_self_re_eq, sum_normSq_gramSymSum_split Uext]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hgram := gramSymSum_doubleBorder_canon U r hr0 hr1
  have hz0 : (1 / ((Nat.factorial (q + 2 - (0 : Fin (q + 3)).1) : ℕ) : ℝ)) *
      ∑ h : Fin (q + 2 - (0 : Fin (q + 3)).1) → Fin q, ∑ a : Fin ((0 : Fin (q + 3)).1 + 1),
        (1 / ((Nat.factorial a.1 * Nat.factorial ((0 : Fin (q + 3)).1 - a.1) : ℕ) : ℝ)) *
        Complex.normSq (gramSymSum Uext (canonFun (q + 2) (0 : Fin (q + 3)).1 a.1
          (Nat.lt_succ_iff.mp (0 : Fin (q + 3)).2) (Nat.lt_succ_iff.mp a.2) h)) = 0 := by
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun a _ => ?_)
    rw [hgram.1 (0 : Fin (q + 3)).1 a.1 (Nat.lt_succ_iff.mp (0 : Fin (q + 3)).2)
      (Nat.lt_succ_iff.mp a.2) h (by simp), map_zero, mul_zero]
  have hz1 : (1 / ((Nat.factorial (q + 2 - ((0 : Fin (q + 2)).succ : Fin (q + 3)).1) : ℕ) : ℝ)) *
      ∑ h : Fin (q + 2 - ((0 : Fin (q + 2)).succ : Fin (q + 3)).1) → Fin q,
        ∑ a : Fin (((0 : Fin (q + 2)).succ : Fin (q + 3)).1 + 1),
        (1 / ((Nat.factorial a.1 * Nat.factorial (((0 : Fin (q + 2)).succ : Fin (q + 3)).1 - a.1) : ℕ) : ℝ)) *
        Complex.normSq (gramSymSum Uext (canonFun (q + 2) ((0 : Fin (q + 2)).succ : Fin (q + 3)).1 a.1
          (Nat.lt_succ_iff.mp ((0 : Fin (q + 2)).succ : Fin (q + 3)).2) (Nat.lt_succ_iff.mp a.2) h)) = 0 := by
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun a _ => ?_)
    rw [hgram.1 ((0 : Fin (q + 2)).succ : Fin (q + 3)).1 a.1
      (Nat.lt_succ_iff.mp ((0 : Fin (q + 2)).succ : Fin (q + 3)).2)
      (Nat.lt_succ_iff.mp a.2) h (by simp), map_zero, mul_zero]
  rw [hz0, hz1, zero_add, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk_le : k.1 ≤ q := Nat.lt_succ_iff.mp k.2
  have hsub_eq : q + 2 - (k.succ.succ : Fin (q + 3)).1 = q - k.1 := by simp
  let eH : (Fin (q - k.1) → Fin q) ≃ (Fin (q + 2 - (k.succ.succ : Fin (q + 3)).1) → Fin q) :=
    { toFun := fun h t => h ⟨t.1, by omega⟩
      invFun := fun h t => h ⟨t.1, by omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  congr 1
  · rw [hsub_eq]
  · rw [← Fintype.sum_equiv eH _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← sector_normSq_sum_eq_even_odd_tridiag k.1 c s (doubleBorderAlpha W x₁ x₂ k.1 hk_le h),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun n₀ _ => ?_
    have hn₀_le : n₀.1 ≤ k.1 + 2 := Nat.lt_succ_iff.mp n₀.2
    have hamp : gramSymSum Uext (canonFun (q + 2) (k.1 + 2) n₀.1 (by omega) hn₀_le (fun t => h ⟨t.1, by omega⟩)) =
        (if h2 : 2 ≤ n₀.1 then (c : ℂ) * ((n₀.1 * (n₀.1 - 1) : ℕ) : ℂ) *
            gramSymSum U (canonFun q k.1 (n₀.1 - 2) hk_le (by omega) h) else 0) -
        (if h2 : n₀.1 ≤ k.1 then (s : ℂ) * (((k.1 + 2 - n₀.1) * (k.1 + 1 - n₀.1) : ℕ) : ℂ) *
            gramSymSum U (canonFun q k.1 n₀.1 hk_le h2 h) else 0) :=
      hgram.2 k.1 n₀.1 hk_le hn₀_le h
    have hpos_fact : (0 : ℝ) < ((Nat.factorial n₀.1 * Nat.factorial (k.1 + 2 - n₀.1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    have hdiv_eq :
        gramSymSum Uext (canonFun (q + 2) (k.1 + 2) n₀.1 (by omega) hn₀_le (fun t => h ⟨t.1, by omega⟩)) /
          ((Real.sqrt ((Nat.factorial n₀.1 * Nat.factorial (k.1 + 2 - n₀.1) : ℕ) : ℝ) : ℝ) : ℂ) =
        (if 2 ≤ n₀.1 then ((c * Real.sqrt ((n₀.1 * (n₀.1 - 1) : ℕ) : ℝ) : ℝ) : ℂ) *
            doubleBorderAlpha W x₁ x₂ k.1 hk_le h (n₀.1 - 2) else 0) -
        (if n₀.1 ≤ k.1 then ((s * Real.sqrt (((k.1 + 2 - n₀.1) * (k.1 + 1 - n₀.1) : ℕ) : ℝ) : ℝ) : ℂ) *
            doubleBorderAlpha W x₁ x₂ k.1 hk_le h n₀.1 else 0) := by
      rw [hamp, sub_div]
      congr 1
      · by_cases h2 : 2 ≤ n₀.1
        · have hle_k : n₀.1 - 2 ≤ k.1 := by omega
          simp only [dif_pos h2, if_pos h2, doubleBorderAlpha, dif_pos hle_k, U]
          have hfact_id : Nat.factorial n₀.1 * Nat.factorial (k.1 + 2 - n₀.1) =
              (n₀.1 * (n₀.1 - 1)) * (Nat.factorial (n₀.1 - 2) * Nat.factorial (k.1 - (n₀.1 - 2))) := by
            have hsub2 : k.1 + 2 - n₀.1 = k.1 - (n₀.1 - 2) := by omega
            have hn0_id : Nat.factorial n₀.1 = n₀.1 * (n₀.1 - 1) * Nat.factorial (n₀.1 - 2) := by
              obtain ⟨m, hm⟩ : ∃ m, n₀.1 = m + 2 := ⟨n₀.1 - 2, by omega⟩
              rw [hm, Nat.factorial_succ, Nat.factorial_succ]
              have hm1 : m + 2 - 1 = m + 1 := by omega
              have hm2 : m + 2 - 2 = m := by omega
              rw [hm1, hm2]; ring
            rw [hsub2, hn0_id]; ring
          have hsqrt_id : Real.sqrt ((Nat.factorial n₀.1 * Nat.factorial (k.1 + 2 - n₀.1) : ℕ) : ℝ) =
              Real.sqrt ((n₀.1 * (n₀.1 - 1) : ℕ) : ℝ) *
                Real.sqrt ((Nat.factorial (n₀.1 - 2) * Nat.factorial (k.1 - (n₀.1 - 2)) : ℕ) : ℝ) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, ← hfact_id]
          have hpos1 : (Real.sqrt ((n₀.1 * (n₀.1 - 1) : ℕ) : ℝ) : ℂ) ≠ 0 := by
            have : 0 < n₀.1 * (n₀.1 - 1) := Nat.mul_pos (by omega) (by omega)
            exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr this)))
          have hsq1 : ((n₀.1 * (n₀.1 - 1) : ℕ) : ℂ) =
              (Real.sqrt ((n₀.1 * (n₀.1 - 1) : ℕ) : ℝ) : ℂ) * (Real.sqrt ((n₀.1 * (n₀.1 - 1) : ℕ) : ℝ) : ℂ) := by
            exact_mod_cast (Real.mul_self_sqrt (Nat.cast_nonneg (n₀.1 * (n₀.1 - 1)))).symm
          rw [hsqrt_id, hsq1, Complex.ofReal_mul, Complex.ofReal_mul]
          have hnum : (c : ℂ) * ((Real.sqrt ((n₀.1 * (n₀.1 - 1) : ℕ) : ℝ) : ℂ) *
                (Real.sqrt ((n₀.1 * (n₀.1 - 1) : ℕ) : ℝ) : ℂ)) *
                gramSymSum (doubleBorderGramU W x₁ x₂) (canonFun q k.1 (n₀.1 - 2) hk_le hle_k h) =
              (Real.sqrt ((n₀.1 * (n₀.1 - 1) : ℕ) : ℝ) : ℂ) *
                (((c : ℂ) * (Real.sqrt ((n₀.1 * (n₀.1 - 1) : ℕ) : ℝ) : ℂ)) *
                  gramSymSum (doubleBorderGramU W x₁ x₂) (canonFun q k.1 (n₀.1 - 2) hk_le hle_k h)) := by ring
          rw [hnum, mul_div_mul_left _ _ hpos1, mul_div_assoc]
        · simp [h2]
      · by_cases h2 : n₀.1 ≤ k.1
        · simp only [dif_pos h2, if_pos h2, doubleBorderAlpha, U]
          have hfact_id : Nat.factorial n₀.1 * Nat.factorial (k.1 + 2 - n₀.1) =
              ((k.1 + 2 - n₀.1) * (k.1 + 1 - n₀.1)) * (Nat.factorial n₀.1 * Nat.factorial (k.1 - n₀.1)) := by
            have hk_id : Nat.factorial (k.1 + 2 - n₀.1) =
                (k.1 + 2 - n₀.1) * (k.1 + 1 - n₀.1) * Nat.factorial (k.1 - n₀.1) := by
              have h1 : k.1 + 2 - n₀.1 = (k.1 - n₀.1) + 1 + 1 := by omega
              have h2' : k.1 + 1 - n₀.1 = (k.1 - n₀.1) + 1 := by omega
              rw [h1, h2', Nat.factorial_succ, Nat.factorial_succ]; ring
            rw [hk_id]; ring
          have hsqrt_id : Real.sqrt ((Nat.factorial n₀.1 * Nat.factorial (k.1 + 2 - n₀.1) : ℕ) : ℝ) =
              Real.sqrt (((k.1 + 2 - n₀.1) * (k.1 + 1 - n₀.1) : ℕ) : ℝ) *
                Real.sqrt ((Nat.factorial n₀.1 * Nat.factorial (k.1 - n₀.1) : ℕ) : ℝ) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, ← hfact_id]
          have hpos1 : (Real.sqrt (((k.1 + 2 - n₀.1) * (k.1 + 1 - n₀.1) : ℕ) : ℝ) : ℂ) ≠ 0 := by
            have : 0 < (k.1 + 2 - n₀.1) * (k.1 + 1 - n₀.1) := Nat.mul_pos (by omega) (by omega)
            exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr this)))
          have hsq1 : (((k.1 + 2 - n₀.1) * (k.1 + 1 - n₀.1) : ℕ) : ℂ) =
              (Real.sqrt (((k.1 + 2 - n₀.1) * (k.1 + 1 - n₀.1) : ℕ) : ℝ) : ℂ) *
              (Real.sqrt (((k.1 + 2 - n₀.1) * (k.1 + 1 - n₀.1) : ℕ) : ℝ) : ℂ) := by
            exact_mod_cast (Real.mul_self_sqrt (Nat.cast_nonneg ((k.1 + 2 - n₀.1) * (k.1 + 1 - n₀.1)))).symm
          rw [hsqrt_id, hsq1, Complex.ofReal_mul, Complex.ofReal_mul]
          have hnum : (s : ℂ) * ((Real.sqrt (((k.1 + 2 - n₀.1) * (k.1 + 1 - n₀.1) : ℕ) : ℝ) : ℂ) *
                (Real.sqrt (((k.1 + 2 - n₀.1) * (k.1 + 1 - n₀.1) : ℕ) : ℝ) : ℂ)) *
                gramSymSum (doubleBorderGramU W x₁ x₂) (canonFun q k.1 n₀.1 hk_le h2 h) =
              (Real.sqrt (((k.1 + 2 - n₀.1) * (k.1 + 1 - n₀.1) : ℕ) : ℝ) : ℂ) *
                (((s : ℂ) * (Real.sqrt (((k.1 + 2 - n₀.1) * (k.1 + 1 - n₀.1) : ℕ) : ℝ) : ℂ)) *
                  gramSymSum (doubleBorderGramU W x₁ x₂) (canonFun q k.1 n₀.1 hk_le h2 h)) := by ring
          rw [hnum, mul_div_mul_left _ _ hpos1, mul_div_assoc]
        · simp [h2]
    have hnorm_div :
        (1 / ((Nat.factorial n₀.1 * Nat.factorial (k.1 + 2 - n₀.1) : ℕ) : ℝ)) *
          Complex.normSq (gramSymSum Uext (canonFun (q + 2) (k.1 + 2) n₀.1 (by omega) hn₀_le (fun t => h ⟨t.1, by omega⟩))) =
        Complex.normSq (gramSymSum Uext (canonFun (q + 2) (k.1 + 2) n₀.1 (by omega) hn₀_le (fun t => h ⟨t.1, by omega⟩)) /
          ((Real.sqrt ((Nat.factorial n₀.1 * Nat.factorial (k.1 + 2 - n₀.1) : ℕ) : ℝ) : ℝ) : ℂ)) := by
      rw [map_div₀, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (le_of_lt hpos_fact)]
      ring
    have hcanon_eq : canonFun (q + 2) (k.succ.succ : Fin (q + 3)).1 n₀.1
        (Nat.lt_succ_iff.mp k.succ.succ.2) (Nat.lt_succ_iff.mp n₀.2) (eH h) =
        canonFun (q + 2) (k.1 + 2) n₀.1 (by omega) hn₀_le (fun t => h ⟨t.1, by omega⟩) := rfl
    rw [hcanon_eq]
    change (1 / ((Nat.factorial n₀.1 * Nat.factorial (k.1 + 2 - n₀.1) : ℕ) : ℝ)) * _ = _
    rw [hnorm_div, hdiv_eq]

/-- **Unified Sector Comparison Theorem for Double-Border Matrices (Lower AND Upper!):**
for `S ≥ 0`, `x₁, x₂ : Fin q → ℂ`, `r ∈ [0, 1)`, `t₁, t₂ > 0`, `μ > 0`:
1. If every tridiagonal Lower block `L_{k,r} - μ D_k(t₁, t₂)²` (`0 ≤ k ≤ q`, `parity ∈ {0,1}`) is PSD,
   then `μ * per(S + t₁ x₁ x₁ᴴ + t₂ x₂ x₂ᴴ).re ≤ per(doubleBorderMat S x₁ x₂ r).re`.
2. If every tridiagonal Upper block `μ² D_k(t₁, t₂)² - L_{k,r}` (`0 ≤ k ≤ q`, `parity ∈ {0,1}`) is PSD,
   then `per(doubleBorderMat S x₁ x₂ r).re ≤ μ² * per(S + t₁ x₁ x₁ᴴ + t₂ x₂ x₂ᴴ).re`. -/
theorem double_border_sector_comparison {q : ℕ}
    {S : Matrix (Fin q) (Fin q) ℂ} (hS : S.PosSemidef) (x₁ x₂ : Fin q → ℂ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (scale : ℝ) :
    let c : ℝ := (1 + r) / 2
    let s : ℝ := (1 - r) / 2
    let Bt : Matrix (Fin q) (Fin q) ℂ :=
      S + (t₁ : ℂ) • vecMulVec x₁ (star x₁) + (t₂ : ℂ) • vecMulVec x₂ (star x₂)
    ((∀ k ≤ q, ∀ parity ≤ 1,
        (tridiagMatrix (blockLen k parity)
          (fun i =>
            let a := 2 * i + parity
            c ^ 2 * (((a + 2) * (a + 1) : ℕ) : ℝ) + s ^ 2 * (((k - a + 2) * (k - a + 1) : ℕ) : ℝ) -
              scale * (t₁ ^ a * t₂ ^ (k - a)))
          (fun i =>
            let a := 2 * i + parity;
            -(c * s * Real.sqrt ((((a + 2) * (a + 1) * (k - a) * (k - a - 1) : ℕ) : ℝ))))).PosSemidef) →
      scale * (Bt.permanent).re ≤ ((doubleBorderMat S x₁ x₂ r).permanent).re) ∧
    ((∀ k ≤ q, ∀ parity ≤ 1,
        (tridiagMatrix (blockLen k parity)
          (fun i =>
            let a := 2 * i + parity
            scale * (t₁ ^ a * t₂ ^ (k - a)) -
              (c ^ 2 * (((a + 2) * (a + 1) : ℕ) : ℝ) + s ^ 2 * (((k - a + 2) * (k - a + 1) : ℕ) : ℝ)))
          (fun i =>
            let a := 2 * i + parity
            c * s * Real.sqrt ((((a + 2) * (a + 1) * (k - a) * (k - a - 1) : ℕ) : ℝ)))).PosSemidef) →
      ((doubleBorderMat S x₁ x₂ r).permanent).re ≤ scale * (Bt.permanent).re) := by
  intro c s Bt
  obtain ⟨W, rfl⟩ := exists_conjTranspose_mul_self hS
  have hBt_eq := double_border_Bt_perm_eq W x₁ x₂ t₁ t₂ ht₁ ht₂
  have hDB_eq := double_border_mat_perm_eq W x₁ x₂ r hr0 hr1
  have hdiag_quad : ∀ (m : ℕ) (diag : ℕ → ℝ) (z : Fin m → ℂ),
      (star z ⬝ᵥ (((diagonal fun i : Fin m => diag i.1).map Complex.ofReal) *ᵥ z)).re =
        ∑ i : Fin m, diag i.1 * Complex.normSq (z i) := fun m diag z => by
    simp only [dotProduct, mulVec, Matrix.map_apply, Matrix.diagonal_apply, Pi.star_apply,
      Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      have : star (z i) * ((diag i.1 : ℂ) * z i) = ((diag i.1 * Complex.normSq (z i) : ℝ) : ℂ) := by
        rw [← mul_assoc, mul_comm (star (z i)), mul_assoc, star_mul_eq_normSq]; push_cast; ring
      rw [this, Complex.ofReal_re]
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact (h (Finset.mem_univ _)).elim
  constructor
  · -- (1) Lower bound
    intro hpsd
    rw [hBt_eq, hDB_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk_le : k.1 ≤ q := Nat.lt_succ_iff.mp k.2
    rw [← mul_assoc, mul_comm scale, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun parity hpar => ?_
    have hp1 : parity ≤ 1 := by
      rcases Finset.mem_insert.mp hpar with rfl | h1
      · omega
      · rw [Finset.mem_singleton.mp h1]
    let m := blockLen k.1 parity
    let dL (i : ℕ) : ℝ :=
      let a := 2 * i + parity
      c ^ 2 * (((a + 2) * (a + 1) : ℕ) : ℝ) + s ^ 2 * (((k.1 - a + 2) * (k.1 - a + 1) : ℕ) : ℝ)
    let dD (i : ℕ) : ℝ :=
      let a := 2 * i + parity
      scale * (t₁ ^ a * t₂ ^ (k.1 - a))
    let eL (i : ℕ) : ℝ :=
      let a := 2 * i + parity;
      -(c * s * Real.sqrt ((((a + 2) * (a + 1) * (k.1 - a) * (k.1 - a - 1) : ℕ) : ℝ)))
    let z : Fin m → ℂ := fun i => doubleBorderAlpha W x₁ x₂ k.1 hk_le h (2 * i.1 + parity)
    have hM_eq : tridiagMatrix m (fun i => dL i - dD i) eL =
        tridiagMatrix m dL eL - diagonal (fun i : Fin m => dD i.1) := by
      ext i j
      simp only [tridiagMatrix, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
      by_cases h1 : i.1 = j.1
      · have hij : i = j := Fin.ext h1; simp [hij]
      · have hij : i ≠ j := fun hc => h1 (congr_arg Fin.val hc)
        by_cases h2 : i.1 + 1 = j.1 <;> by_cases h3 : j.1 + 1 = i.1 <;> simp [h1, hij, h2, h3]
    have hnn := (hpsd k.1 hk_le parity hp1).real_to_complex_quadForm_nonneg z
    rw [hM_eq] at hnn
    have hsub_quad :
        (star z ⬝ᵥ (((tridiagMatrix m dL eL - diagonal (fun i : Fin m => dD i.1)).map Complex.ofReal) *ᵥ z)).re =
        (star z ⬝ᵥ (((tridiagMatrix m dL eL).map Complex.ofReal) *ᵥ z)).re -
        (star z ⬝ᵥ (((diagonal (fun i : Fin m => dD i.1)).map Complex.ofReal) *ᵥ z)).re := by
      have hms : (tridiagMatrix m dL eL - diagonal (fun i : Fin m => dD i.1)).map Complex.ofReal =
          (tridiagMatrix m dL eL).map Complex.ofReal - (diagonal (fun i : Fin m => dD i.1)).map Complex.ofReal := by
        ext i j; simp only [Matrix.map_apply, Matrix.sub_apply, Complex.ofReal_sub]
      rw [hms, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    rw [hsub_quad, hdiag_quad] at hnn
    have hscale_sum : scale * ∑ i : Fin m, (t₁ ^ (2 * i.1 + parity) * t₂ ^ (k.1 - (2 * i.1 + parity))) * Complex.normSq (z i) =
        ∑ i : Fin m, dD i.1 * Complex.normSq (z i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp only [dD]; ring
    linarith
  · -- (2) Upper bound
    intro hpsd
    rw [hBt_eq, hDB_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk_le : k.1 ≤ q := Nat.lt_succ_iff.mp k.2
    rw [← mul_assoc, mul_comm scale, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun parity hpar => ?_
    have hp1 : parity ≤ 1 := by
      rcases Finset.mem_insert.mp hpar with rfl | h1
      · omega
      · rw [Finset.mem_singleton.mp h1]
    let m := blockLen k.1 parity
    let dL (i : ℕ) : ℝ :=
      let a := 2 * i + parity
      c ^ 2 * (((a + 2) * (a + 1) : ℕ) : ℝ) + s ^ 2 * (((k.1 - a + 2) * (k.1 - a + 1) : ℕ) : ℝ)
    let dD (i : ℕ) : ℝ :=
      let a := 2 * i + parity
      scale * (t₁ ^ a * t₂ ^ (k.1 - a))
    let eL (i : ℕ) : ℝ :=
      let a := 2 * i + parity;
      -(c * s * Real.sqrt ((((a + 2) * (a + 1) * (k.1 - a) * (k.1 - a - 1) : ℕ) : ℝ)))
    let z : Fin m → ℂ := fun i => doubleBorderAlpha W x₁ x₂ k.1 hk_le h (2 * i.1 + parity)
    have hM_eq : tridiagMatrix m (fun i => dD i - dL i) (fun i => -(eL i)) =
        diagonal (fun i : Fin m => dD i.1) - tridiagMatrix m dL eL := by
      ext i j
      simp only [tridiagMatrix, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
      by_cases h1 : i.1 = j.1
      · have hij : i = j := Fin.ext h1; simp [hij]
      · have hij : i ≠ j := fun hc => h1 (congr_arg Fin.val hc)
        by_cases h2 : i.1 + 1 = j.1 <;> by_cases h3 : j.1 + 1 = i.1 <;> simp [h1, hij, h2, h3]
    have hnn := (hpsd k.1 hk_le parity hp1).real_to_complex_quadForm_nonneg z
    have hneg_eL : (fun i => -(eL i)) = (fun i => let a := 2 * i + parity
        c * s * Real.sqrt ((((a + 2) * (a + 1) * (k.1 - a) * (k.1 - a - 1) : ℕ) : ℝ))) := by
      funext i; simp [eL]
    rw [← hneg_eL, hM_eq] at hnn
    have hsub_quad :
        (star z ⬝ᵥ (((diagonal (fun i : Fin m => dD i.1) - tridiagMatrix m dL eL).map Complex.ofReal) *ᵥ z)).re =
        (star z ⬝ᵥ (((diagonal (fun i : Fin m => dD i.1)).map Complex.ofReal) *ᵥ z)).re -
        (star z ⬝ᵥ (((tridiagMatrix m dL eL).map Complex.ofReal) *ᵥ z)).re := by
      have hms : (diagonal (fun i : Fin m => dD i.1) - tridiagMatrix m dL eL).map Complex.ofReal =
          (diagonal (fun i : Fin m => dD i.1)).map Complex.ofReal - (tridiagMatrix m dL eL).map Complex.ofReal := by
        ext i j; simp only [Matrix.map_apply, Matrix.sub_apply, Complex.ofReal_sub]
      rw [hms, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    rw [hsub_quad, hdiag_quad] at hnn
    have hscale_sum : scale * ∑ i : Fin m, (t₁ ^ (2 * i.1 + parity) * t₂ ^ (k.1 - (2 * i.1 + parity))) * Complex.normSq (z i) =
        ∑ i : Fin m, dD i.1 * Complex.normSq (z i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp only [dD]; ring
    linarith

/-! ### Part 3: Master Double-Border Step (`Theorem 4.1`, `q → q + 2`) -/

/-- A `2 × 2` real symmetric matrix with zero determinant and positive trace is PSD. -/
private lemma posSemidef_two_by_two_of_det_zero_tr_pos (a b d : ℝ)
    (hdet : a * d - b ^ 2 = 0) (htr : 0 < a + d) :
    (Matrix.of ![![a, b], ![b, d]]).PosSemidef := by
  have had : a * d = b ^ 2 := sub_eq_zero.mp hdet
  have ha0 : 0 ≤ a := by nlinarith [sq_nonneg b]
  have hd0 : 0 ≤ d := by nlinarith [sq_nonneg b]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun x => ?_
  have hval : star x ⬝ᵥ (Matrix.of ![![a, b], ![b, d]] *ᵥ x) =
      a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [hval]
  have hmul : (a + d) * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2) =
      (a * x 0 + b * x 1) ^ 2 + (b * x 0 + d * x 1) ^ 2 := by
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * hdet
  nlinarith [sq_nonneg (a * x 0 + b * x 1), sq_nonneg (b * x 0 + d * x 1)]

/-- Diagonal congruence preserves positive semidefiniteness for positive weights. -/
private lemma tridiag_posSemidef_of_scaled_posDef (m : ℕ) (d e : ℕ → ℝ) (w : ℕ → ℝ)
    (hw : ∀ i, 0 < w i)
    (hpd : (tridiagMatrix m (fun i => w i ^ 2 * d i) (fun i => w i * w (i + 1) * e i)).PosDef) :
    (tridiagMatrix m d e).PosSemidef := by
  let Dinv : Matrix (Fin m) (Fin m) ℝ := diagonal fun i => (w i.1)⁻¹
  have hcongr : Dinvᴴ * tridiagMatrix m (fun i => w i ^ 2 * d i) (fun i => w i * w (i + 1) * e i) * Dinv =
      tridiagMatrix m d e := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Dinv, Matrix.diagonal_apply,
      star_trivial, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    simp only [tridiagMatrix, Matrix.of_apply]
    have hwi : w i.1 ≠ 0 := ne_of_gt (hw i.1)
    have hwj : w j.1 ≠ 0 := ne_of_gt (hw j.1)
    by_cases h1 : i.1 = j.1
    · rw [if_pos h1, if_pos h1, h1]; field_simp [hwj]
    · by_cases h2 : i.1 + 1 = j.1
      · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2, ← h2]; field_simp [hwi, ne_of_gt (hw (i.1 + 1))]
      · by_cases h3 : j.1 + 1 = i.1
        · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, if_pos h3, if_pos h3, ← h3]
          field_simp [hwj, ne_of_gt (hw (j.1 + 1))]
        · simp [h1, h2, h3]
  rw [← hcongr]
  exact hpd.posSemidef.conjTranspose_mul_mul_same Dinv

/-- A real symmetric PSD matrix remains PSD after entrywise coercion to `ℂ`. -/
private lemma posSemidef_map_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosSemidef) : (H.map Complex.ofReal).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    have := congr_fun (congr_fun hH.isHermitian.eq i) j
    simpa using this
  · rw [Complex.nonneg_iff]
    refine ⟨hH.real_to_complex_quadForm_nonneg z, ?_⟩
    have him : (star z ⬝ᵥ ((H.map Complex.ofReal) *ᵥ z)).im = 0 := by
      have hconj : star (star z ⬝ᵥ ((H.map Complex.ofReal) *ᵥ z)) =
          star z ⬝ᵥ ((H.map Complex.ofReal) *ᵥ z) := by
        simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, star_sum, star_mul',
          Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij : H j i = H i j := by
          have := congr_fun (congr_fun hH.isHermitian.eq i) j
          simpa using this
        rw [hij]
        simp only [← Complex.star_def, star_star]
        ring
      have := congr_arg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    exact him.symm

/-- **Step 1–2 (Double-Border Schur Complement & Canonical Representation):**
Every `(q + 2) × (q + 2)` correlation matrix `A` with `A ⟨q, _⟩ ⟨q + 1, _⟩ = r ∈ [0, 1)`
admits a PSD Schur complement `Smat` and border vectors `x1, x2 : Fin q → ℂ` with
`A = doubleBorderMat Smat x1 x2 r`. -/
private lemma double_border_schur_and_repr {q : ℕ}
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (A : Matrix (Fin (q + 2)) (Fin (q + 2)) ℂ) (hA : IsCorrMatrix A)
    (hAr : A ⟨q, by omega⟩ ⟨q + 1, by omega⟩ = (r : ℂ)) :
    ∃ (Smat : Matrix (Fin q) (Fin q) ℂ) (x1 x2 : Fin q → ℂ),
      Smat.PosSemidef ∧ A = doubleBorderMat Smat x1 x2 r := by
  let c : ℝ := (1 + r) / 2
  let s : ℝ := (1 - r) / 2
  have hc_pos : 0 < c := by simp only [c]; linarith
  have hs_pos : 0 < s := by simp only [s]; linarith
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  let iq : Fin (q + 2) := ⟨q, by omega⟩
  let iq1 : Fin (q + 2) := ⟨q + 1, by omega⟩
  have hAr_iq : A iq iq1 = (r : ℂ) := hAr
  have hAr' : A iq1 iq = (r : ℂ) := by
    have := (hA.1.isHermitian.apply iq1 iq).symm
    simpa [hAr_iq] using this
  let Bmat : Matrix (Fin q) (Fin q) ℂ :=
    A.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))
  let v1 : Fin q → ℂ := fun i => A (Fin.castLE (by omega) i) iq
  let v2 : Fin q → ℂ := fun i => A (Fin.castLE (by omega) i) iq1
  let x1 : Fin q → ℂ := fun i => (v1 i + v2 i) / ((2 * Real.sqrt c : ℝ) : ℂ)
  let x2 : Fin q → ℂ := fun i => (v1 i - v2 i) / ((2 * Real.sqrt s : ℝ) : ℂ)
  let R1 : Matrix (Fin q) (Fin q) ℂ := vecMulVec x1 (star x1)
  let R2 : Matrix (Fin q) (Fin q) ℂ := vecMulVec x2 (star x2)
  let Smat : Matrix (Fin q) (Fin q) ℂ := Bmat - R1 - R2
  refine ⟨Smat, x1, x2, ?_, ?_⟩
  · -- Prove `Smat.PosSemidef` via block Schur complement of `Cmat = [[1, r], [r, 1]]`
    let Cmat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, (r : ℂ)], ![(r : ℂ), 1]]
    have hC_pd : Cmat.PosDef := by
      refine PosDef.of_dotProduct_mulVec_pos
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Cmat]) fun z hz => ?_
      have hquad_eq : star z ⬝ᵥ (Cmat *ᵥ z) =
          ((c * Complex.normSq (z 0 + z 1) + s * Complex.normSq (z 0 - z 1) : ℝ) : ℂ) := by
        simp only [dotProduct, mulVec, Cmat, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.star_apply]
        have h1 : ((Complex.normSq (z 0 + z 1) : ℝ) : ℂ) = (z 0 + z 1) * star (z 0 + z 1) :=
          (mul_star_eq_normSq _).symm
        have h2 : ((Complex.normSq (z 0 - z 1) : ℝ) : ℂ) = (z 0 - z 1) * star (z 0 - z 1) :=
          (mul_star_eq_normSq _).symm
        push_cast; rw [h1, h2, star_add, star_sub]
        simp only [c, s]; push_cast; ring
      rw [hquad_eq, Complex.pos_iff]
      simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
      have hne : z 0 + z 1 ≠ 0 ∨ z 0 - z 1 ≠ 0 := by
        by_contra hboth; push Not at hboth
        apply hz; funext i; fin_cases i
        · have : 2 * z 0 = 0 := by linear_combination hboth.1 + hboth.2
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        · have : 2 * z 1 = 0 := by linear_combination hboth.1 - hboth.2
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      rcases hne with h | h
      · have hpos : 0 < Complex.normSq (z 0 + z 1) := Complex.normSq_pos.mpr h
        nlinarith [Complex.normSq_nonneg (z 0 - z 1)]
      · have hpos : 0 < Complex.normSq (z 0 - z 1) := Complex.normSq_pos.mpr h
        nlinarith [Complex.normSq_nonneg (z 0 + z 1)]
    let Cinv : Matrix (Fin 2) (Fin 2) ℂ :=
      ((1 / (1 - r ^ 2) : ℝ) : ℂ) • Matrix.of ![![1, -(r : ℂ)], ![-(r : ℂ), 1]]
    have h1r2_ne : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by exact_mod_cast ne_of_gt h1mr2_pos
    have hCCinv : Cmat * Cinv = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Cmat, Cinv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h1r2_ne] <;> ring
    have hCinvC : Cinv * Cmat = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Cmat, Cinv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h1r2_ne] <;> ring
    have hCinv_eq : Cmat⁻¹ = Cinv := Matrix.inv_eq_right_inv hCCinv
    let e : Fin q ⊕ Fin 2 ≃ Fin (q + 2) :=
      { toFun := Sum.elim (Fin.castLE (by omega)) (fun t => if t = 0 then iq else iq1)
        invFun := fun i =>
          if h : i.1 < q then Sum.inl ⟨i.1, h⟩
          else if i.1 = q then Sum.inr 0 else Sum.inr 1
        left_inv := by
          rintro (i | t)
          · simp [i.2]
          · fin_cases t <;> simp [iq, iq1]
        right_inv := fun i => by
          by_cases h : i.1 < q
          · simp only [dif_pos h, Sum.elim_inl]
            exact Fin.ext rfl
          · by_cases hq' : i.1 = q
            · simp only [dif_neg h, if_pos hq', Sum.elim_inr]
              exact Fin.ext hq'.symm
            · simp only [dif_neg h, if_neg hq', Sum.elim_inr, if_neg (by decide : (1 : Fin 2) ≠ 0)]
              exact Fin.ext (by have := i.2; simp only [iq1]; omega) }
    let Vmat : Matrix (Fin q) (Fin 2) ℂ := Matrix.of fun i t => if t = 0 then v1 i else v2 i
    have hblocks : A.submatrix e e = Matrix.fromBlocks Bmat Vmat Vmatᴴ Cmat := by
      ext (i | t) (j | u)
      · rfl
      · fin_cases u <;> rfl
      · fin_cases t
        · exact (hA.1.isHermitian.apply iq (Fin.castLE (by omega) j)).symm
        · exact (hA.1.isHermitian.apply iq1 (Fin.castLE (by omega) j)).symm
      · fin_cases t <;> fin_cases u <;> simp [e, Cmat, hA.2, hAr_iq, hAr']
    have hpsd : (Matrix.fromBlocks Bmat Vmat Vmatᴴ Cmat).PosSemidef := hblocks ▸ hA.1.submatrix e
    let : Invertible Cmat := ⟨Cinv, hCinvC, hCCinv⟩
    have hschur := (PosDef.fromBlocks₂₂ Bmat Vmat hC_pd).mp hpsd
    have hVCV : Vmat * Cmat⁻¹ * Vmatᴴ = R1 + R2 := by
      rw [hCinv_eq]
      ext i j
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Vmat, Cinv, R1, R2, x1, x2, vecMulVec_apply, Pi.star_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        if_neg (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, star_div₀, star_add, star_sub,
        Complex.star_def, Complex.conj_ofReal]
      have hsc_ne : ((Real.sqrt c : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hc_pos))
      have hss_ne : ((Real.sqrt s : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hs_pos))
      have hsc2 : (Real.sqrt c : ℂ) ^ 2 = (c : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hc_pos)
      have hss2 : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hs_pos)
      push_cast
      field_simp [hsc_ne, hss_ne, h1r2_ne]
      ring_nf
      simp only [hsc2, hss2, c, s]
      push_cast
      ring
    have hsub_eq : Smat = Bmat - Vmat * Cmat⁻¹ * Vmatᴴ := by
      rw [hVCV, sub_add_eq_sub_sub]
    rwa [hsub_eq]
  · -- Identify `A = doubleBorderMat Smat x1 x2 r`
    have hsc_ne : ((Real.sqrt c : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hc_pos))
    have hss_ne : ((Real.sqrt s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hs_pos))
    ext i j
    simp only [doubleBorderMat, Matrix.of_apply]
    by_cases hi : i.1 < q <;> by_cases hj : j.1 < q
    · have hi' : Fin.castLE (by omega : q ≤ q + 2) ⟨i.1, hi⟩ = i := Fin.ext rfl
      have hj' : Fin.castLE (by omega : q ≤ q + 2) ⟨j.1, hj⟩ = j := Fin.ext rfl
      simp only [dif_pos hi, dif_pos hj, Smat, Bmat, R1, R2, Matrix.sub_apply, Matrix.submatrix_apply,
        vecMulVec_apply, Pi.star_apply, hi', hj']
      ring
    · have hi' : Fin.castLE (by omega : q ≤ q + 2) ⟨i.1, hi⟩ = i := Fin.ext rfl
      by_cases hjq : j.1 = q
      · have hj' : j = iq := Fin.ext hjq
        simp only [dif_pos hi, dif_neg hj, if_pos hjq]
        rw [show (1 + r) / 2 = c from rfl, show (1 - r) / 2 = s from rfl]
        simp only [x1, x2, v1, v2, hi', hj']
        push_cast; field_simp [hsc_ne, hss_ne]; ring
      · have hj' : j = iq1 := Fin.ext (by have := j.2; simp only [iq1]; omega)
        simp only [dif_pos hi, dif_neg hj, if_neg hjq]
        rw [show (1 + r) / 2 = c from rfl, show (1 - r) / 2 = s from rfl]
        simp only [x1, x2, v1, v2, hi', hj']
        push_cast; field_simp [hsc_ne, hss_ne]; ring
    · have hj' : Fin.castLE (by omega : q ≤ q + 2) ⟨j.1, hj⟩ = j := Fin.ext rfl
      by_cases hiq : i.1 = q
      · have hi' : i = iq := Fin.ext hiq
        simp only [dif_neg hi, if_pos hiq, dif_pos hj]
        rw [show (1 + r) / 2 = c from rfl, show (1 - r) / 2 = s from rfl,
          hi', (hA.1.isHermitian.apply iq j).symm]
        simp only [x1, x2, v1, v2, hj', star_div₀, star_add, star_sub, Complex.star_def,
          Complex.conj_ofReal]
        push_cast; field_simp [hsc_ne, hss_ne]; ring
      · have hi' : i = iq1 := Fin.ext (by have := i.2; simp only [iq1]; omega)
        simp only [dif_neg hi, if_neg hiq, dif_pos hj]
        rw [show (1 + r) / 2 = c from rfl, show (1 - r) / 2 = s from rfl,
          hi', (hA.1.isHermitian.apply iq1 j).symm]
        simp only [x1, x2, v1, v2, hj', star_div₀, star_add, star_sub, Complex.star_def,
          Complex.conj_ofReal]
        push_cast; field_simp [hsc_ne, hss_ne]; ring
    · by_cases hiq : i.1 = q <;> by_cases hjq : j.1 = q
      · have hi' : i = iq := Fin.ext hiq; have hj' : j = iq := Fin.ext hjq
        simp only [dif_neg hi, dif_neg hj, if_pos hiq, if_pos hjq]
        rw [hi', hj']; exact hA.2 iq
      · have hi' : i = iq := Fin.ext hiq
        have hj' : j = iq1 := Fin.ext (by have := j.2; simp only [iq1]; omega)
        simp only [dif_neg hi, dif_neg hj, if_pos hiq, if_neg hjq]
        rw [hi', hj']; exact hAr_iq
      · have hi' : i = iq1 := Fin.ext (by have := i.2; simp only [iq1]; omega)
        have hj' : j = iq := Fin.ext hjq
        simp only [dif_neg hi, dif_neg hj, if_neg hiq, if_pos hjq]
        rw [hi', hj']; exact hAr'
      · have hi' : i = iq1 := Fin.ext (by have := i.2; simp only [iq1]; omega)
        have hj' : j = iq1 := Fin.ext (by have := j.2; simp only [iq1]; omega)
        simp only [dif_neg hi, dif_neg hj, if_neg hiq, if_neg hjq]
        rw [hi', hj']; exact hA.2 iq1

/-- **Step 3 (Exact Hadamard Double-Border Identity):**
if `A = doubleBorderMat Smat x1 x2 r` is Hermitian, then `A ⊙ Aᵀ = doubleBorderMat T0 y1 y2 (r ^ 2)`. -/
private lemma double_border_hadamard_repr {q : ℕ}
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (A : Matrix (Fin (q + 2)) (Fin (q + 2)) ℂ) (hA : A.IsHermitian)
    (Smat : Matrix (Fin q) (Fin q) ℂ) (x1 x2 : Fin q → ℂ)
    (hA_db : A = doubleBorderMat Smat x1 x2 r) :
    let c : ℝ := (1 + r) / 2
    let s : ℝ := (1 - r) / 2
    let c2 : ℝ := (1 + r ^ 2) / 2
    let a : Fin q → ℝ := fun i => Complex.normSq (x1 i)
    let b : Fin q → ℝ := fun i => Complex.normSq (x2 i)
    let u : Fin q → ℂ := fun i => x1 i * star (x2 i)
    let y1 : Fin q → ℂ := fun i => (((c * a i + s * b i) / Real.sqrt c2 : ℝ) : ℂ)
    let y2 : Fin q → ℂ := fun i => ((Real.sqrt 2 * (u i).re : ℝ) : ℂ)
    let e1 : Fin q → ℂ := fun i => (((s * a i - c * b i) / Real.sqrt c2 : ℝ) : ℂ)
    let e2 : Fin q → ℂ := fun i => ((Real.sqrt 2 * (u i).im : ℝ) : ℂ)
    let R1 : Matrix (Fin q) (Fin q) ℂ := vecMulVec x1 (star x1)
    let R2 : Matrix (Fin q) (Fin q) ℂ := vecMulVec x2 (star x2)
    let MSp : Matrix (Fin q) (Fin q) ℂ := (Smat ⊙ R1ᵀ) + (Smatᵀ ⊙ R1)
    let MSm : Matrix (Fin q) (Fin q) ℂ := (Smat ⊙ R2ᵀ) + (Smatᵀ ⊙ R2)
    let Ep : Matrix (Fin q) (Fin q) ℂ := vecMulVec e1 (star e1)
    let Em : Matrix (Fin q) (Fin q) ℂ := vecMulVec e2 (star e2)
    let T0 : Matrix (Fin q) (Fin q) ℂ := (Smat ⊙ Smatᵀ) + MSp + MSm + Ep + Em
    A ⊙ Aᵀ = doubleBorderMat T0 y1 y2 (r ^ 2) := by
  intro c s c2 a b u y1 y2 e1 e2 R1 R2 MSp MSm Ep Em T0
  let s2 : ℝ := (1 - r ^ 2) / 2
  have hc_pos : 0 < c := by simp only [c]; linarith
  have hs_pos : 0 < s := by simp only [s]; linarith
  have hc2_pos : 0 < c2 := by simp only [c2]; nlinarith
  have hs2_pos : 0 < s2 := by simp only [s2]; nlinarith
  have hc2_eq : c ^ 2 + s ^ 2 = c2 := by simp only [c, s, c2]; ring
  have hsq_c2 : Real.sqrt c2 ^ 2 = c2 := Real.sq_sqrt (le_of_lt hc2_pos)
  have hsq_2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcs_sqrt : 2 * Real.sqrt c * Real.sqrt s = Real.sqrt 2 * Real.sqrt s2 := by
    have hl : 0 ≤ 2 * Real.sqrt c * Real.sqrt s := by positivity
    have hr : 0 ≤ Real.sqrt 2 * Real.sqrt s2 := by positivity
    have hsq : (2 * Real.sqrt c * Real.sqrt s) ^ 2 = (Real.sqrt 2 * Real.sqrt s2) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hc_pos), Real.sq_sqrt (le_of_lt hs_pos),
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (le_of_lt hs2_pos)]
      simp only [c, s, s2]; ring
    nlinarith
  have hnorm_pm : ∀ (k : Fin q) (sgn : ℝ), sgn ^ 2 = 1 →
      Complex.normSq (x1 k * (Real.sqrt c : ℂ) + (sgn : ℂ) * (x2 k * (Real.sqrt s : ℂ))) =
      ((c * a k + s * b k) / Real.sqrt c2) * Real.sqrt c2 +
        sgn * (Real.sqrt 2 * (u k).re) * Real.sqrt s2 := fun k sgn hsgn => by
    have hsc2_ne : Real.sqrt c2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc2_pos)
    rw [div_mul_cancel₀ _ hsc2_ne]
    have h1 : Complex.normSq (x1 k * (Real.sqrt c : ℂ) + (sgn : ℂ) * (x2 k * (Real.sqrt s : ℂ))) =
        c * a k + s * b k + sgn * (2 * Real.sqrt c * Real.sqrt s) * (u k).re := by
      have hsc := Real.sq_sqrt (le_of_lt hc_pos)
      have hss := Real.sq_sqrt (le_of_lt hs_pos)
      simp only [Complex.normSq_apply, a, b, u, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring_nf
      rw [hsc, hss, hsgn]
      ring
    rw [h1, hcs_sqrt]; ring
  ext i j
  rw [hA.hadamard_transpose_apply]
  have hAij : A i j = doubleBorderMat Smat x1 x2 r i j := congr_fun (congr_fun hA_db i) j
  have hAji : A j i = star (A i j) := (hA.apply j i).symm
  have hmul_normSq : ((Complex.normSq (A i j) : ℝ) : ℂ) = A i j * A j i := by
    rw [hAji, mul_star_eq_normSq]
  simp only [doubleBorderMat, Matrix.of_apply] at hAij ⊢
  by_cases hi : i.1 < q <;> by_cases hj : j.1 < q
  · rw [dif_pos hi, dif_pos hj]
    let ii : Fin q := ⟨i.1, hi⟩
    let jj : Fin q := ⟨j.1, hj⟩
    have h1 : A i j = Smat ii jj + R1 ii jj + R2 ii jj := by
      simpa [hi, hj, R1, R2, vecMulVec_apply, ii, jj] using hAij
    have h2 : A j i = Smat jj ii + R1 jj ii + R2 jj ii := by
      have hAji' : A j i = doubleBorderMat Smat x1 x2 r j i := congr_fun (congr_fun hA_db j) i
      simpa [doubleBorderMat, hi, hj, R1, R2, vecMulVec_apply, ii, jj] using hAji'
    rw [hmul_normSq, h1, h2]
    change (Smat ii jj + R1 ii jj + R2 ii jj) * (Smat jj ii + R1 jj ii + R2 jj ii) =
      T0 ii jj + y1 ii * star (y1 jj) + y2 ii * star (y2 jj)
    have hR11 : R1 ii jj * R1 jj ii = (a ii : ℂ) * (a jj : ℂ) := by
      simp only [R1, vecMulVec_apply, Pi.star_apply, a]
      rw [← mul_star_eq_normSq (x1 ii), ← mul_star_eq_normSq (x1 jj)]; ring
    have hR22 : R2 ii jj * R2 jj ii = (b ii : ℂ) * (b jj : ℂ) := by
      simp only [R2, vecMulVec_apply, Pi.star_apply, b]
      rw [← mul_star_eq_normSq (x2 ii), ← mul_star_eq_normSq (x2 jj)]; ring
    have hR12 : R1 ii jj * R2 jj ii + R2 ii jj * R1 jj ii =
        ((2 * ((u ii).re * (u jj).re + (u ii).im * (u jj).im) : ℝ) : ℂ) := by
      have hux : R1 ii jj * R2 jj ii = u ii * star (u jj) := by
        simp [R1, R2, u, vecMulVec_apply, star_mul]; ring
      have huy : R2 ii jj * R1 jj ii = star (u ii) * u jj := by
        simp [R1, R2, u, vecMulVec_apply, star_mul]; ring
      rw [hux, huy]
      apply Complex.ext <;> simp <;> ring
    have hEp_id : (a ii : ℂ) * (a jj : ℂ) + (b ii : ℂ) * (b jj : ℂ) = Ep ii jj + y1 ii * star (y1 jj) := by
      simp only [Ep, e1, y1, vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      have hreal : a ii * a jj + b ii * b jj =
          ((s * a ii - c * b ii) / Real.sqrt c2) * ((s * a jj - c * b jj) / Real.sqrt c2) +
          ((c * a ii + s * b ii) / Real.sqrt c2) * ((c * a jj + s * b jj) / Real.sqrt c2) := by
        rw [div_mul_div_comm, div_mul_div_comm, ← sq, hsq_c2, ← add_div, eq_div_iff (ne_of_gt hc2_pos),
          ← hc2_eq]
        ring
      exact_mod_cast hreal
    have hEm_id : ((2 * ((u ii).re * (u jj).re + (u ii).im * (u jj).im) : ℝ) : ℂ) =
        Em ii jj + y2 ii * star (y2 jj) := by
      simp only [Em, e2, y2, vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      have hreal : 2 * ((u ii).re * (u jj).re + (u ii).im * (u jj).im) =
          (Real.sqrt 2 * (u ii).im) * (Real.sqrt 2 * (u jj).im) +
          (Real.sqrt 2 * (u ii).re) * (Real.sqrt 2 * (u jj).re) := by
        linear_combination -((u ii).im * (u jj).im + (u ii).re * (u jj).re) * hsq_2
      exact_mod_cast hreal
    simp only [T0, MSp, MSm, Matrix.add_apply, Matrix.hadamard_apply, Matrix.transpose_apply]
    linear_combination hR11 + hR22 + hR12 + hEp_id + hEm_id
  · rw [dif_pos hi, dif_neg hj]
    simp only [dif_pos hi, dif_neg hj] at hAij
    by_cases hjq : j.1 = q
    · rw [if_pos hjq] at hAij ⊢
      rw [show (1 + r) / 2 = c from rfl, show (1 - r) / 2 = s from rfl] at hAij
      rw [show (1 + r ^ 2) / 2 = c2 from rfl, show (1 - r ^ 2) / 2 = s2 from rfl]
      have := hnorm_pm ⟨i.1, hi⟩ 1 (by norm_num)
      rw [hAij]
      have heq : x1 ⟨i.1, hi⟩ * (Real.sqrt c : ℂ) + x2 ⟨i.1, hi⟩ * (Real.sqrt s : ℂ) =
          x1 ⟨i.1, hi⟩ * (Real.sqrt c : ℂ) + ((1 : ℝ) : ℂ) * (x2 ⟨i.1, hi⟩ * (Real.sqrt s : ℂ)) := by
        push_cast; ring
      rw [heq]
      have hcast : ((Complex.normSq (x1 ⟨i.1, hi⟩ * (Real.sqrt c : ℂ) +
          ((1 : ℝ) : ℂ) * (x2 ⟨i.1, hi⟩ * (Real.sqrt s : ℂ))) : ℝ) : ℂ) =
          ((((c * a ⟨i.1, hi⟩ + s * b ⟨i.1, hi⟩) / Real.sqrt c2) * Real.sqrt c2 +
            (1 : ℝ) * (Real.sqrt 2 * (u ⟨i.1, hi⟩).re) * Real.sqrt s2 : ℝ) : ℂ) := by
        exact_mod_cast this
      rw [hcast]; simp only [y1, y2]; push_cast; ring
    · rw [if_neg hjq] at hAij ⊢
      rw [show (1 + r) / 2 = c from rfl, show (1 - r) / 2 = s from rfl] at hAij
      rw [show (1 + r ^ 2) / 2 = c2 from rfl, show (1 - r ^ 2) / 2 = s2 from rfl]
      have := hnorm_pm ⟨i.1, hi⟩ (-1) (by norm_num)
      rw [hAij]
      have heq : x1 ⟨i.1, hi⟩ * (Real.sqrt c : ℂ) - x2 ⟨i.1, hi⟩ * (Real.sqrt s : ℂ) =
          x1 ⟨i.1, hi⟩ * (Real.sqrt c : ℂ) + ((-1 : ℝ) : ℂ) * (x2 ⟨i.1, hi⟩ * (Real.sqrt s : ℂ)) := by
        push_cast; ring
      rw [heq]
      have hcast : ((Complex.normSq (x1 ⟨i.1, hi⟩ * (Real.sqrt c : ℂ) +
          ((-1 : ℝ) : ℂ) * (x2 ⟨i.1, hi⟩ * (Real.sqrt s : ℂ))) : ℝ) : ℂ) =
          ((((c * a ⟨i.1, hi⟩ + s * b ⟨i.1, hi⟩) / Real.sqrt c2) * Real.sqrt c2 +
            (-1 : ℝ) * (Real.sqrt 2 * (u ⟨i.1, hi⟩).re) * Real.sqrt s2 : ℝ) : ℂ) := by
        exact_mod_cast this
      rw [hcast]; simp only [y1, y2]; push_cast; ring
  · rw [dif_neg hi]
    have hconj_eq : Complex.normSq (A i j) = Complex.normSq (A j i) := by rw [hAji]; simp
    rw [hconj_eq]
    have hAji' : A j i = doubleBorderMat Smat x1 x2 r j i := congr_fun (congr_fun hA_db j) i
    simp only [doubleBorderMat, Matrix.of_apply, dif_pos hj, dif_neg hi] at hAji'
    by_cases hiq : i.1 = q
    · rw [if_pos hiq, dif_pos hj]
      rw [if_pos hiq] at hAji'
      rw [show (1 + r) / 2 = c from rfl, show (1 - r) / 2 = s from rfl] at hAji'
      rw [show (1 + r ^ 2) / 2 = c2 from rfl, show (1 - r ^ 2) / 2 = s2 from rfl]
      have := hnorm_pm ⟨j.1, hj⟩ 1 (by norm_num)
      rw [hAji']
      have heq : x1 ⟨j.1, hj⟩ * (Real.sqrt c : ℂ) + x2 ⟨j.1, hj⟩ * (Real.sqrt s : ℂ) =
          x1 ⟨j.1, hj⟩ * (Real.sqrt c : ℂ) + ((1 : ℝ) : ℂ) * (x2 ⟨j.1, hj⟩ * (Real.sqrt s : ℂ)) := by
        push_cast; ring
      rw [heq]
      have hcast : ((Complex.normSq (x1 ⟨j.1, hj⟩ * (Real.sqrt c : ℂ) +
          ((1 : ℝ) : ℂ) * (x2 ⟨j.1, hj⟩ * (Real.sqrt s : ℂ))) : ℝ) : ℂ) =
          ((((c * a ⟨j.1, hj⟩ + s * b ⟨j.1, hj⟩) / Real.sqrt c2) * Real.sqrt c2 +
            (1 : ℝ) * (Real.sqrt 2 * (u ⟨j.1, hj⟩).re) * Real.sqrt s2 : ℝ) : ℂ) := by
        exact_mod_cast this
      rw [hcast]; simp only [y1, y2, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    · rw [if_neg hiq, dif_pos hj]
      rw [if_neg hiq] at hAji'
      rw [show (1 + r) / 2 = c from rfl, show (1 - r) / 2 = s from rfl] at hAji'
      rw [show (1 + r ^ 2) / 2 = c2 from rfl, show (1 - r ^ 2) / 2 = s2 from rfl]
      have := hnorm_pm ⟨j.1, hj⟩ (-1) (by norm_num)
      rw [hAji']
      have heq : x1 ⟨j.1, hj⟩ * (Real.sqrt c : ℂ) - x2 ⟨j.1, hj⟩ * (Real.sqrt s : ℂ) =
          x1 ⟨j.1, hj⟩ * (Real.sqrt c : ℂ) + ((-1 : ℝ) : ℂ) * (x2 ⟨j.1, hj⟩ * (Real.sqrt s : ℂ)) := by
        push_cast; ring
      rw [heq]
      have hcast : ((Complex.normSq (x1 ⟨j.1, hj⟩ * (Real.sqrt c : ℂ) +
          ((-1 : ℝ) : ℂ) * (x2 ⟨j.1, hj⟩ * (Real.sqrt s : ℂ))) : ℝ) : ℂ) =
          ((((c * a ⟨j.1, hj⟩ + s * b ⟨j.1, hj⟩) / Real.sqrt c2) * Real.sqrt c2 +
            (-1 : ℝ) * (Real.sqrt 2 * (u ⟨j.1, hj⟩).re) * Real.sqrt s2 : ℝ) : ℂ) := by
        exact_mod_cast this
      rw [hcast]; simp only [y1, y2, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  · by_cases hiq : i.1 = q <;> by_cases hjq : j.1 = q
    · simp only [dif_neg hi, dif_neg hj, if_pos hiq, if_pos hjq] at hAij ⊢
      simp [hAij]
    · simp only [dif_neg hi, dif_neg hj, if_pos hiq, if_neg hjq] at hAij ⊢
      simp [hAij, sq]
    · simp only [dif_neg hi, dif_neg hj, if_neg hiq, if_pos hjq] at hAij ⊢
      simp [hAij, sq]
    · simp only [dif_neg hi, dif_neg hj, if_neg hiq, if_neg hjq] at hAij ⊢
      simp [hAij]

/-- **Step 4 (Exact Loewner Domination `B(t₁, t₂) ⊙ B(t₁, t₂)ᵀ ≽ T₀ + w₁ R₂⁺ + w₂ R₂⁻`):**
follows from `det(Λ) = 0`, `tr(Λ) > 0`, and `t₁, t₂ > 1`. -/
private lemma double_border_loewner_dom {q : ℕ}
    (S : RealSchedule) (r : ℝ)
    (hparams :
      0 < (S.t1 - 1).eval r ∧ 0 < (S.t2 - 1).eval r ∧ 0 < c2Poly.eval r ∧
      0 < (d00Poly S).eval r ∧ 0 < (detDPoly S).eval r ∧ 0 < (quadPoly S).eval r ∧
      0 < (trLamPoly S).eval r)
    (Smat : Matrix (Fin q) (Fin q) ℂ) (hSmat : Smat.PosSemidef)
    (x1 x2 : Fin q → ℂ) :
    let c : ℝ := (1 + r) / 2
    let s : ℝ := (1 - r) / 2
    let c2 : ℝ := (1 + r ^ 2) / 2
    let t1 : ℝ := S.t1.eval r
    let t2 : ℝ := S.t2.eval r
    let w1 : ℝ := (detDPoly S).eval r / (quadPoly S).eval r
    let w2 : ℝ := t1 * t2
    let a : Fin q → ℝ := fun i => Complex.normSq (x1 i)
    let b : Fin q → ℝ := fun i => Complex.normSq (x2 i)
    let u : Fin q → ℂ := fun i => x1 i * star (x2 i)
    let y1 : Fin q → ℂ := fun i => (((c * a i + s * b i) / Real.sqrt c2 : ℝ) : ℂ)
    let y2 : Fin q → ℂ := fun i => ((Real.sqrt 2 * (u i).re : ℝ) : ℂ)
    let e1 : Fin q → ℂ := fun i => (((s * a i - c * b i) / Real.sqrt c2 : ℝ) : ℂ)
    let e2 : Fin q → ℂ := fun i => ((Real.sqrt 2 * (u i).im : ℝ) : ℂ)
    let R1 : Matrix (Fin q) (Fin q) ℂ := vecMulVec x1 (star x1)
    let R2 : Matrix (Fin q) (Fin q) ℂ := vecMulVec x2 (star x2)
    let R2p : Matrix (Fin q) (Fin q) ℂ := vecMulVec y1 (star y1)
    let R2m : Matrix (Fin q) (Fin q) ℂ := vecMulVec y2 (star y2)
    let MSp : Matrix (Fin q) (Fin q) ℂ := (Smat ⊙ R1ᵀ) + (Smatᵀ ⊙ R1)
    let MSm : Matrix (Fin q) (Fin q) ℂ := (Smat ⊙ R2ᵀ) + (Smatᵀ ⊙ R2)
    let Ep : Matrix (Fin q) (Fin q) ℂ := vecMulVec e1 (star e1)
    let Em : Matrix (Fin q) (Fin q) ℂ := vecMulVec e2 (star e2)
    let T0 : Matrix (Fin q) (Fin q) ℂ := (Smat ⊙ Smatᵀ) + MSp + MSm + Ep + Em
    let Bt : Matrix (Fin q) (Fin q) ℂ := Smat + (t1 : ℂ) • R1 + (t2 : ℂ) • R2
    let Mmid : Matrix (Fin q) (Fin q) ℂ := T0 + (w1 : ℂ) • R2p + (w2 : ℂ) • R2m
    (Bt ⊙ Btᵀ - Mmid).PosSemidef := by
  intro c s c2 t1 t2 w1 w2 a b u y1 y2 e1 e2 R1 R2 R2p R2m MSp MSm Ep Em T0 Bt Mmid
  let d00 : ℝ := (d00Poly S).eval r
  let d11 : ℝ := (d11Poly S).eval r
  let d01 : ℝ := d01Poly.eval r
  let detD : ℝ := (detDPoly S).eval r
  let quad : ℝ := (quadPoly S).eval r
  let trLam : ℝ := (trLamPoly S).eval r
  have hc_eval : cPoly.eval r = c := by simp [cPoly, c]; ring
  have hs_eval : sPoly.eval r = s := by simp [sPoly, s]; ring
  have hc2_eval : c2Poly.eval r = c2 := by simp [c2Poly, c2]; ring
  have hc2_pos : 0 < c2 := by simp only [c2]; nlinarith
  have ht1_gt1 : 1 < t1 := by
    have := hparams.1; simp only [Polynomial.eval_sub, Polynomial.eval_one] at this; linarith
  have ht2_gt1 : 1 < t2 := by
    have := hparams.2.1; simp only [Polynomial.eval_sub, Polynomial.eval_one] at this; linarith
  have hquad_pos : 0 < quad := hparams.2.2.2.2.2.1
  have htrLam_pos : 0 < trLam := hparams.2.2.2.2.2.2
  have hR1 : R1.PosSemidef := posSemidef_vecMulVec_self_star x1
  have hR2 : R2.PosSemidef := posSemidef_vecMulVec_self_star x2
  have hMSp : MSp.PosSemidef := (hSmat.hadamard hR1.transpose).add (hSmat.transpose.hadamard hR1)
  have hMSm : MSm.PosSemidef := (hSmat.hadamard hR2.transpose).add (hSmat.transpose.hadamard hR2)
  have hEm : Em.PosSemidef := posSemidef_vecMulVec_self_star e2
  let lam00 : ℝ := (d00 * quad - detD * c ^ 2) / (c2 * quad)
  let lam01 : ℝ := (d01 * quad - detD * (c * s)) / (c2 * quad)
  let lam11 : ℝ := (d11 * quad - detD * s ^ 2) / (c2 * quad)
  have hlam_det : lam00 * lam11 - lam01 ^ 2 = 0 := by
    have hzero := congr_arg (Polynomial.eval r) (lam_det_zero S)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_zero,
      hc_eval, hs_eval] at hzero
    simp only [lam00, lam01, lam11]
    rw [div_mul_div_comm, ← sq, div_pow (d01 * quad - detD * (c * s)), ← sub_div, div_eq_zero_iff]
    exact Or.inl hzero
  have hlam_tr : 0 < lam00 + lam11 := by
    have htr_eq : lam00 + lam11 = trLam / (c2 * quad) := by
      simp only [lam00, lam11, trLam, trLamPoly, d00, d11, detD, quad, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, hc_eval, hs_eval]
      ring
    rw [htr_eq]
    exact div_pos htrLam_pos (mul_pos hc2_pos hquad_pos)
  let Lam : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![lam00, lam01], ![lam01, lam11]]
  have hLam_psd : Lam.PosSemidef := posSemidef_two_by_two_of_det_zero_tr_pos lam00 lam01 lam11 hlam_det hlam_tr
  let AB : Matrix (Fin 2) (Fin q) ℂ := Matrix.of fun k i => if k = 0 then (a i : ℂ) else (b i : ℂ)
  have hQuad_psd : (ABᴴ * Lam.map Complex.ofReal * AB).PosSemidef :=
    (posSemidef_map_ofReal hLam_psd).conjTranspose_mul_mul_same AB
  have hdiff_eq : Bt ⊙ Btᵀ - Mmid =
      (((t1 - 1 : ℝ) : ℂ)) • MSp + (((t2 - 1 : ℝ) : ℂ)) • MSm +
      (ABᴴ * Lam.map Complex.ofReal * AB) + (((t1 * t2 - 1 : ℝ) : ℂ)) • Em := by
    have hc2_ne : c2 ≠ 0 := ne_of_gt hc2_pos
    have hq_ne : quad ≠ 0 := ne_of_gt hquad_pos
    have hlam00_eq : lam00 = t1 ^ 2 - s ^ 2 / c2 - w1 * c ^ 2 / c2 := by
      simp only [lam00, d00, d00Poly, w1, detD, quad, t1, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, hc2_eval, hs_eval]
      have hq_ne' : (quadPoly S).eval r ≠ 0 := hq_ne
      field_simp [hc2_ne, hq_ne']
    have hlam11_eq : lam11 = t2 ^ 2 - c ^ 2 / c2 - w1 * s ^ 2 / c2 := by
      simp only [lam11, d11, d11Poly, w1, detD, quad, t2, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, hc2_eval, hc_eval]
      have hq_ne' : (quadPoly S).eval r ≠ 0 := hq_ne
      field_simp [hc2_ne, hq_ne']
    have hlam01_eq : lam01 = c * s / c2 - w1 * c * s / c2 := by
      simp only [lam01, d01, d01Poly, w1, detD, quad, Polynomial.eval_mul, hc_eval, hs_eval]
      have hq_ne' : (quadPoly S).eval r ≠ 0 := hq_ne
      field_simp [hc2_ne, hq_ne']
    ext i j
    have hR11 : R1 i j * R1 j i = (a i : ℂ) * (a j : ℂ) := by
      simp only [R1, vecMulVec_apply, Pi.star_apply, a]
      rw [← mul_star_eq_normSq (x1 i), ← mul_star_eq_normSq (x1 j)]; ring
    have hR22 : R2 i j * R2 j i = (b i : ℂ) * (b j : ℂ) := by
      simp only [R2, vecMulVec_apply, Pi.star_apply, b]
      rw [← mul_star_eq_normSq (x2 i), ← mul_star_eq_normSq (x2 j)]; ring
    have hR12 : R1 i j * R2 j i + R2 i j * R1 j i =
        (2 : ℂ) * (((u i).re : ℂ) * ((u j).re : ℂ) + ((u i).im : ℂ) * ((u j).im : ℂ)) := by
      have hux : R1 i j * R2 j i = u i * star (u j) := by simp [R1, R2, u, vecMulVec_apply, star_mul]; ring
      have huy : R2 i j * R1 j i = star (u i) * u j := by simp [R1, R2, u, vecMulVec_apply, star_mul]; ring
      rw [hux, huy]; apply Complex.ext <;> simp <;> ring
    have hsq_c2 : Real.sqrt c2 ^ 2 = c2 := Real.sq_sqrt (le_of_lt hc2_pos)
    have hsq_2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hAB_val : (ABᴴ * Lam.map Complex.ofReal * AB) i j =
        ((lam00 * (a i * a j) + lam01 * (a i * b j + b i * a j) + lam11 * (b i * b j) : ℝ) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, AB, Lam,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
        if_neg (by decide : (1 : Fin 2) ≠ 0), Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    have hEp_val : Ep i j = ((((s * a i - c * b i) * (s * a j - c * b j) / c2) : ℝ) : ℂ) := by
      simp only [Ep, e1, vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      have : ((s * a i - c * b i) / Real.sqrt c2) * ((s * a j - c * b j) / Real.sqrt c2) =
          (s * a i - c * b i) * (s * a j - c * b j) / c2 := by
        rw [div_mul_div_comm, ← sq, hsq_c2]
      exact_mod_cast this
    have hR2p_val : R2p i j = ((((c * a i + s * b i) * (c * a j + s * b j) / c2) : ℝ) : ℂ) := by
      simp only [R2p, y1, vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      have : ((c * a i + s * b i) / Real.sqrt c2) * ((c * a j + s * b j) / Real.sqrt c2) =
          (c * a i + s * b i) * (c * a j + s * b j) / c2 := by
        rw [div_mul_div_comm, ← sq, hsq_c2]
      exact_mod_cast this
    have hEm_val : Em i j = (2 : ℂ) * (((u i).im : ℂ) * ((u j).im : ℂ)) := by
      simp only [Em, e2, vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      have : (Real.sqrt 2 * (u i).im) * (Real.sqrt 2 * (u j).im) = 2 * ((u i).im * (u j).im) := by
        linear_combination ((u i).im * (u j).im) * hsq_2
      exact_mod_cast this
    have hR2m_val : R2m i j = (2 : ℂ) * (((u i).re : ℂ) * ((u j).re : ℂ)) := by
      simp only [R2m, y2, vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      have : (Real.sqrt 2 * (u i).re) * (Real.sqrt 2 * (u j).re) = 2 * ((u i).re * (u j).re) := by
        linear_combination ((u i).re * (u j).re) * hsq_2
      exact_mod_cast this
    have hquad_id :
        (t1 ^ 2 * (a i * a j) + t2 ^ 2 * (b i * b j)) -
          ((s * a i - c * b i) * (s * a j - c * b j) / c2 +
           w1 * ((c * a i + s * b i) * (c * a j + s * b j) / c2)) =
        lam00 * (a i * a j) + lam01 * (a i * b j + b i * a j) + lam11 * (b i * b j) := by
      rw [hlam00_eq, hlam11_eq, hlam01_eq]; ring
    have hquad_id_c :
        ((t1 : ℂ) ^ 2 * ((a i : ℂ) * (a j : ℂ)) + (t2 : ℂ) ^ 2 * ((b i : ℂ) * (b j : ℂ))) -
          (Ep i j + (w1 : ℂ) * R2p i j) =
        (ABᴴ * Lam.map Complex.ofReal * AB) i j := by
      rw [hEp_val, hR2p_val, hAB_val]
      exact_mod_cast hquad_id
    simp only [Bt, Mmid, T0, MSp, MSm, Matrix.sub_apply, Matrix.add_apply, Matrix.hadamard_apply,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, w2]
    rw [hEm_val, hR2m_val]
    push_cast
    linear_combination (t1 : ℂ) ^ 2 * hR11 + (t2 : ℂ) ^ 2 * hR22 + ((t1 : ℂ) * (t2 : ℂ)) * hR12 + hquad_id_c
  rw [hdiff_eq]
  have h1 : (((t1 - 1 : ℝ) : ℂ) • MSp).PosSemidef := hMSp.smul (Complex.zero_le_real.mpr (by linarith))
  have h2 : (((t2 - 1 : ℝ) : ℂ) • MSm).PosSemidef := hMSm.smul (Complex.zero_le_real.mpr (by linarith))
  have h3 : (((t1 * t2 - 1 : ℝ) : ℂ) • Em).PosSemidef := hEm.smul (Complex.zero_le_real.mpr (by nlinarith))
  exact ((h1.add h2).add hQuad_psd).add h3

/-- **Theorem 4.1 (Two-Parameter Double-Border Inductive Step `q → q + 2`):**
bridges ANY certified `RealSchedule` (`CertsN7`, `CertsN8`, `CertsN9`, `CertsN10P1..P3`)
directly to `per(A ⊙ Aᵀ).re ≤ per(A).re²` for every `(q + 2) × (q + 2)` normalized
correlation matrix `A` with `A ⟨q, _⟩ ⟨q + 1, _⟩ = r ∈ [0, 1)`. -/
theorem double_border_step {q : ℕ}
    (S : RealSchedule) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hmu_nn : 0 ≤ S.mu.eval r)
    (hparams :
      0 < (S.t1 - 1).eval r ∧ 0 < (S.t2 - 1).eval r ∧ 0 < c2Poly.eval r ∧
      0 < (d00Poly S).eval r ∧ 0 < (detDPoly S).eval r ∧ 0 < (quadPoly S).eval r ∧
      0 < (trLamPoly S).eval r)
    (hk0 : 0 ≤ ((1 + Polynomial.X ^ 2) - S.mu).eval r ∧
           0 ≤ (S.mu ^ 2 - (1 + Polynomial.X ^ 4)).eval r)
    (hminors : ∀ k parity j : ℕ, 1 ≤ k → k ≤ q → parity ≤ 1 →
      1 ≤ j → j ≤ blockLen k parity →
      0 < (lowerMinor S k parity j).eval r ∧ 0 < (upperMinor S k parity j).eval r)
    (ih : ∀ B : Matrix (Fin q) (Fin q) ℂ, B.PosSemidef →
      ((B ⊙ Bᵀ).permanent).re ≤ ((B.permanent).re) ^ 2)
    (A : Matrix (Fin (q + 2)) (Fin (q + 2)) ℂ) (hA : IsCorrMatrix A)
    (hAr : A ⟨q, by omega⟩ ⟨q + 1, by omega⟩ = (r : ℂ)) :
    ((A ⊙ Aᵀ).permanent).re ≤ ((A.permanent).re) ^ 2 := by
  -- Extract all real scalar parameters at `r`
  let c : ℝ := (1 + r) / 2
  let s : ℝ := (1 - r) / 2
  let c2 : ℝ := (1 + r ^ 2) / 2
  let s2 : ℝ := (1 - r ^ 2) / 2
  let t1 : ℝ := S.t1.eval r
  let t2 : ℝ := S.t2.eval r
  let mu : ℝ := S.mu.eval r
  let detD : ℝ := (detDPoly S).eval r
  let quad : ℝ := (quadPoly S).eval r
  have hc_eval : cPoly.eval r = c := by simp [cPoly, c]; ring
  have hs_eval : sPoly.eval r = s := by simp [sPoly, s]; ring
  have hc2_eval : c2Poly.eval r = c2 := by simp [c2Poly, c2]; ring
  have hs2_eval : s2Poly.eval r = s2 := by simp [s2Poly, s2]; ring
  have ht1_gt1 : 1 < t1 := by
    have := hparams.1; simp only [Polynomial.eval_sub, Polynomial.eval_one] at this; linarith
  have ht2_gt1 : 1 < t2 := by
    have := hparams.2.1; simp only [Polynomial.eval_sub, Polynomial.eval_one] at this; linarith
  have ht1_pos : 0 < t1 := by linarith
  have ht2_pos : 0 < t2 := by linarith
  have hdetD_pos : 0 < detD := hparams.2.2.2.2.1
  have hquad_pos : 0 < quad := hparams.2.2.2.2.2.1
  -- Steps 1–2: Schur complement `Smat ≥ 0` and canonical representation `A = doubleBorderMat Smat x1 x2 r`
  obtain ⟨Smat, x1, x2, hSmat, hA_db⟩ := double_border_schur_and_repr r hr0 hr1 A hA hAr
  -- Step 3: Exact Hadamard decomposition `A ⊙ Aᵀ = doubleBorderMat T0 y1 y2 (r ^ 2)`
  let a : Fin q → ℝ := fun i => Complex.normSq (x1 i)
  let b : Fin q → ℝ := fun i => Complex.normSq (x2 i)
  let u : Fin q → ℂ := fun i => x1 i * star (x2 i)
  let y1 : Fin q → ℂ := fun i => (((c * a i + s * b i) / Real.sqrt c2 : ℝ) : ℂ)
  let y2 : Fin q → ℂ := fun i => ((Real.sqrt 2 * (u i).re : ℝ) : ℂ)
  let e1 : Fin q → ℂ := fun i => (((s * a i - c * b i) / Real.sqrt c2 : ℝ) : ℂ)
  let e2 : Fin q → ℂ := fun i => ((Real.sqrt 2 * (u i).im : ℝ) : ℂ)
  let R1 : Matrix (Fin q) (Fin q) ℂ := vecMulVec x1 (star x1)
  let R2 : Matrix (Fin q) (Fin q) ℂ := vecMulVec x2 (star x2)
  let R2p : Matrix (Fin q) (Fin q) ℂ := vecMulVec y1 (star y1)
  let R2m : Matrix (Fin q) (Fin q) ℂ := vecMulVec y2 (star y2)
  let Ep : Matrix (Fin q) (Fin q) ℂ := vecMulVec e1 (star e1)
  let Em : Matrix (Fin q) (Fin q) ℂ := vecMulVec e2 (star e2)
  let MSp : Matrix (Fin q) (Fin q) ℂ := (Smat ⊙ R1ᵀ) + (Smatᵀ ⊙ R1)
  let MSm : Matrix (Fin q) (Fin q) ℂ := (Smat ⊙ R2ᵀ) + (Smatᵀ ⊙ R2)
  let T0 : Matrix (Fin q) (Fin q) ℂ := (Smat ⊙ Smatᵀ) + MSp + MSm + Ep + Em
  have hR1 : R1.PosSemidef := posSemidef_vecMulVec_self_star x1
  have hR2 : R2.PosSemidef := posSemidef_vecMulVec_self_star x2
  have hMSp : MSp.PosSemidef := (hSmat.hadamard hR1.transpose).add (hSmat.transpose.hadamard hR1)
  have hMSm : MSm.PosSemidef := (hSmat.hadamard hR2.transpose).add (hSmat.transpose.hadamard hR2)
  have hEp : Ep.PosSemidef := posSemidef_vecMulVec_self_star e1
  have hEm : Em.PosSemidef := posSemidef_vecMulVec_self_star e2
  have hT0 : T0.PosSemidef := ((((hSmat.hadamard hSmat.transpose).add hMSp).add hMSm).add hEp).add hEm
  have hAA_db : A ⊙ Aᵀ = doubleBorderMat T0 y1 y2 (r ^ 2) :=
    double_border_hadamard_repr r hr0 hr1 A hA.1.isHermitian Smat x1 x2 hA_db
  -- Step 4: Loewner domination `B(t1, t2) ⊙ B(t1, t2)ᵀ ≽ T0 + w1 R2p + w2 R2m`
  let w1 : ℝ := detD / quad
  let w2 : ℝ := t1 * t2
  have hw1_pos : 0 < w1 := div_pos hdetD_pos hquad_pos
  have hw2_pos : 0 < w2 := mul_pos ht1_pos ht2_pos
  let Bt : Matrix (Fin q) (Fin q) ℂ := Smat + (t1 : ℂ) • R1 + (t2 : ℂ) • R2
  have hBt : Bt.PosSemidef :=
    (hSmat.add (hR1.smul (Complex.zero_le_real.mpr (le_of_lt ht1_pos)))).add
      (hR2.smul (Complex.zero_le_real.mpr (le_of_lt ht2_pos)))
  let Mmid : Matrix (Fin q) (Fin q) ℂ := T0 + (w1 : ℂ) • R2p + (w2 : ℂ) • R2m
  have hMmid : Mmid.PosSemidef :=
    (hT0.add ((posSemidef_vecMulVec_self_star y1).smul (Complex.zero_le_real.mpr (le_of_lt hw1_pos)))).add
      ((posSemidef_vecMulVec_self_star y2).smul (Complex.zero_le_real.mpr (le_of_lt hw2_pos)))
  have hloewner_dom : (Bt ⊙ Btᵀ - Mmid).PosSemidef :=
    double_border_loewner_dom S r hparams Smat hSmat x1 x2
  -- Step 5: Lower bound `mu * per(Bt).re ≤ per(A).re` from `hk0.1` and `hminors`
  have hlower : mu * (Bt.permanent).re ≤ (A.permanent).re := by
    rw [hA_db]
    refine (double_border_sector_comparison hSmat x1 x2 r hr0 hr1 t1 t2 ht1_pos ht2_pos mu).1 ?_
    intro k hk parity hpar
    rcases (show k = 0 ∨ 1 ≤ k by omega) with rfl | hk1
    · rcases (show parity = 0 ∨ parity = 1 by omega) with rfl | rfl
      · -- `k = 0, parity = 0`: `1 × 1` matrix with entry `2 c^2 + 2 s^2 - mu = (1 + r^2) - mu ≥ 0`
        have h0 := hk0.1
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
          Polynomial.eval_X] at h0
        refine PosSemidef.of_dotProduct_mulVec_nonneg (tridiagMatrix_isSymm _ _ _).isHermitian fun (z : Fin 1 → ℝ) => ?_
        have hval : star z ⬝ᵥ (tridiagMatrix 1
            (fun i => let a := 2 * i + 0
              c ^ 2 * (((a + 2) * (a + 1) : ℕ) : ℝ) + s ^ 2 * (((0 - a + 2) * (0 - a + 1) : ℕ) : ℝ) -
                mu * (t1 ^ a * t2 ^ (0 - a)))
            (fun i => let a := 2 * i + 0;
              -(c * s * Real.sqrt ((((a + 2) * (a + 1) * (0 - a) * (0 - a - 1) : ℕ) : ℝ)))) *ᵥ z) =
            (1 + r ^ 2 - mu) * (z 0) ^ 2 := by
          simp only [dotProduct, mulVec, Fin.sum_univ_one, tridiagMatrix, Matrix.of_apply,
            star_trivial, Fin.val_zero, mul_zero, add_zero, Nat.sub_zero, pow_zero, mul_one]
          simp only [c, s]; push_cast; ring
        change 0 ≤ star z ⬝ᵥ (tridiagMatrix 1 _ _ *ᵥ z)
        rw [hval]
        exact mul_nonneg (by linarith) (sq_nonneg _)
      · -- `k = 0, parity = 1`: `0 × 0` matrix
        refine PosSemidef.of_dotProduct_mulVec_nonneg (tridiagMatrix_isSymm _ _ _).isHermitian fun (z : Fin 0 → ℝ) => ?_
        change 0 ≤ star z ⬝ᵥ (tridiagMatrix 0 _ _ *ᵥ z)
        simp [dotProduct]
    · refine (tridiag_posDef_of_minors_pos (blockLen k parity) _ _ ?_).posSemidef
      intro j hj1 hjhi
      have hpos := (hminors k parity j hk1 hk hpar hj1 hjhi).1
      rw [lowerMinor, tridiagMinor_eval] at hpos
      have heq_d : (fun i => (lowerDiag S k (2 * i + parity)).eval r) =
          (fun i => let a := 2 * i + parity
            c ^ 2 * (((a + 2) * (a + 1) : ℕ) : ℝ) + s ^ 2 * (((k - a + 2) * (k - a + 1) : ℕ) : ℝ) -
            mu * (t1 ^ a * t2 ^ (k - a))) := by
        funext i
        simp only [lowerDiag, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, hc_eval, hs_eval, mu, t1, t2]
        ring
      have heq_e : (fun i => (lowerOffSq k (2 * i + parity)).eval r) =
          (fun i => (-(c * s * Real.sqrt ((((2 * i + parity + 2) * (2 * i + parity + 1) *
            (k - (2 * i + parity)) * (k - (2 * i + parity) - 1) : ℕ) : ℝ)))) ^ 2) := by
        funext i
        simp only [lowerOffSq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
          hc_eval, hs_eval, neg_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        ring
      rwa [heq_d, heq_e] at hpos
  -- Step 6: Upper bound `per(A ⊙ Aᵀ).re ≤ mu^2 * per(Mmid).re` from `hk0.2` and `hminors`
  have hupper : ((A ⊙ Aᵀ).permanent).re ≤ mu ^ 2 * (Mmid.permanent).re := by
    rw [hAA_db]
    have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
    have hr2_1 : r ^ 2 < 1 := by nlinarith
    refine (double_border_sector_comparison hT0 y1 y2 (r ^ 2) hr2_0 hr2_1 w1 w2 hw1_pos hw2_pos (mu ^ 2)).2 ?_
    intro k hk parity hpar
    rcases (show k = 0 ∨ 1 ≤ k by omega) with rfl | hk1
    · rcases (show parity = 0 ∨ parity = 1 by omega) with rfl | rfl
      · have h0 := hk0.2
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_X] at h0
        refine PosSemidef.of_dotProduct_mulVec_nonneg (tridiagMatrix_isSymm _ _ _).isHermitian fun (z : Fin 1 → ℝ) => ?_
        have hval : star z ⬝ᵥ (tridiagMatrix 1
            (fun i => let a := 2 * i + 0
              mu ^ 2 * (w1 ^ a * w2 ^ (0 - a)) -
                (((1 + r ^ 2) / 2) ^ 2 * (((a + 2) * (a + 1) : ℕ) : ℝ) +
                 ((1 - r ^ 2) / 2) ^ 2 * (((0 - a + 2) * (0 - a + 1) : ℕ) : ℝ)))
            (fun i => let a := 2 * i + 0
              (1 + r ^ 2) / 2 * ((1 - r ^ 2) / 2) *
                Real.sqrt ((((a + 2) * (a + 1) * (0 - a) * (0 - a - 1) : ℕ) : ℝ))) *ᵥ z) =
            (mu ^ 2 - (1 + r ^ 4)) * (z 0) ^ 2 := by
          simp only [dotProduct, mulVec, Fin.sum_univ_one, tridiagMatrix, Matrix.of_apply,
            star_trivial, Fin.val_zero, mul_zero, add_zero, Nat.sub_zero, pow_zero, mul_one]
          push_cast; ring
        change 0 ≤ star z ⬝ᵥ (tridiagMatrix 1 _ _ *ᵥ z)
        rw [hval]
        exact mul_nonneg (by linarith) (sq_nonneg _)
      · refine PosSemidef.of_dotProduct_mulVec_nonneg (tridiagMatrix_isSymm _ _ _).isHermitian fun (z : Fin 0 → ℝ) => ?_
        change 0 ≤ star z ⬝ᵥ (tridiagMatrix 0 _ _ *ᵥ z)
        simp [dotProduct]
    · -- Scale by positive diagonal congruence `w i = (√quad) ^ (2 * i + parity)` to clear denominators!
      let w : ℕ → ℝ := fun i => (Real.sqrt quad) ^ (2 * i + parity)
      have hw : ∀ i, 0 < w i := fun i => pow_pos (Real.sqrt_pos.mpr hquad_pos) _
      refine tridiag_posSemidef_of_scaled_posDef (blockLen k parity) _ _ w hw ?_
      refine tridiag_posDef_of_minors_pos (blockLen k parity) _ _ ?_
      intro j hj1 hjhi
      have hpos := (hminors k parity j hk1 hk hpar hj1 hjhi).2
      rw [upperMinor, tridiagMinor_eval] at hpos
      have hsq_q : Real.sqrt quad ^ 2 = quad := Real.sq_sqrt (le_of_lt hquad_pos)
      have hq_ne : (quadPoly S).eval r ≠ 0 := ne_of_gt hquad_pos
      have heq_d : (fun i => (upperDiag S k (2 * i + parity)).eval r) =
          (fun i => w i ^ 2 *
            (mu ^ 2 * (w1 ^ (2 * i + parity) * w2 ^ (k - (2 * i + parity))) -
             (((1 + r ^ 2) / 2) ^ 2 * (((2 * i + parity + 2) * (2 * i + parity + 1) : ℕ) : ℝ) +
              ((1 - r ^ 2) / 2) ^ 2 * (((k - (2 * i + parity) + 2) * (k - (2 * i + parity) + 1) : ℕ) : ℝ)))) := by
        funext i
        let a := 2 * i + parity
        have hwi2 : w i ^ 2 = quad ^ a := by
          dsimp only [w]
          rw [← pow_mul, mul_comm a 2, pow_mul, hsq_q]
        simp only [upperDiag, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, hc2_eval, hs2_eval, mu, detD, t1, t2,
          hwi2, w1, w2, quad, div_pow, c2, s2, a]
        have hqpow : (quadPoly S).eval r ^ (2 * i + parity) ≠ 0 := pow_ne_zero _ hq_ne
        have hcancel :
            (quadPoly S).eval r ^ (2 * i + parity) *
              ((detDPoly S).eval r ^ (2 * i + parity) / (quadPoly S).eval r ^ (2 * i + parity)) =
            (detDPoly S).eval r ^ (2 * i + parity) := by
          rw [mul_comm, div_mul_cancel₀ _ hqpow]
        rw [mul_sub, mul_left_comm ((quadPoly S).eval r ^ (2 * i + parity)),
          ← mul_assoc ((quadPoly S).eval r ^ (2 * i + parity)), hcancel]
        ring
      have heq_e : (fun i => (upperOffSq S k (2 * i + parity)).eval r) =
          (fun i => (w i * w (i + 1) *
            ((1 + r ^ 2) / 2 * ((1 - r ^ 2) / 2) *
              Real.sqrt ((((2 * i + parity + 2) * (2 * i + parity + 1) *
                (k - (2 * i + parity)) * (k - (2 * i + parity) - 1) : ℕ) : ℝ)))) ^ 2) := by
        funext i
        let a := 2 * i + parity
        have hww : (w i * w (i + 1)) ^ 2 = quad ^ (2 * a + 2) := by
          have h1 : 2 * (i + 1) + parity = a + 2 := by omega
          have h2 : a + (a + 2) = 2 * a + 2 := by omega
          dsimp only [w]
          rw [h1, ← pow_add, h2, ← pow_mul, mul_comm (2 * a + 2) 2, pow_mul, hsq_q]
        simp only [upperOffSq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
          hc2_eval, hs2_eval, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hww, quad, c2, s2, a]
        ring
      rwa [heq_d, heq_e] at hpos
  -- Step 7: Chain `per(A ⊙ Aᵀ) ≤ mu^2 per(Mmid) ≤ mu^2 per(Bt ⊙ Btᵀ) ≤ mu^2 per(Bt)^2 ≤ per(A)^2`!
  have hmon : (Mmid.permanent).re ≤ ((Bt ⊙ Btᵀ).permanent).re := by
    have hsum : Bt ⊙ Btᵀ = Mmid + (Bt ⊙ Btᵀ - Mmid) := by abel
    conv_rhs => rw [hsum]
    exact hMmid.permanent_add_ge hloewner_dom
  have hih := ih Bt hBt
  have hlow_sq : mu ^ 2 * ((Bt.permanent).re) ^ 2 ≤ ((A.permanent).re) ^ 2 := by
    have h1 : (mu * (Bt.permanent).re) ^ 2 ≤ ((A.permanent).re) ^ 2 := by
      nlinarith [mul_nonneg hmu_nn hBt.permanent_re_nonneg, hA.1.permanent_re_nonneg]
    rwa [mul_pow] at h1
  calc
    ((A ⊙ Aᵀ).permanent).re
      ≤ mu ^ 2 * (Mmid.permanent).re := hupper
    _ ≤ mu ^ 2 * ((Bt ⊙ Btᵀ).permanent).re := mul_le_mul_of_nonneg_left hmon (sq_nonneg mu)
    _ ≤ mu ^ 2 * ((Bt.permanent).re) ^ 2 := mul_le_mul_of_nonneg_left hih (sq_nonneg mu)
    _ ≤ ((A.permanent).re) ^ 2 := hlow_sq

/-- Helper extracting `hk0` (`k = 0` nonnegativity) directly from a `minors_pos` theorem covering `k = 0`. -/
lemma hk0_of_minors_pos_zero (S : RealSchedule) (r : ℝ)
    (h0 : 0 < (lowerMinor S 0 0 1).eval r ∧ 0 < (upperMinor S 0 0 1).eval r) :
    0 ≤ ((1 + Polynomial.X ^ 2) - S.mu).eval r ∧
    0 ≤ (S.mu ^ 2 - (1 + Polynomial.X ^ 4)).eval r := by
  have hL : (lowerMinor S 0 0 1).eval r = ((1 + Polynomial.X ^ 2) - S.mu).eval r := by
    simp [lowerMinor, tridiagMinor, lowerDiag, cPoly, sPoly]; ring
  have hU : (upperMinor S 0 0 1).eval r = (S.mu ^ 2 - (1 + Polynomial.X ^ 4)).eval r := by
    simp [upperMinor, tridiagMinor, upperDiag, c2Poly, s2Poly]; ring
  exact ⟨le_of_lt (hL ▸ h0.1), le_of_lt (hU ▸ h0.2)⟩

end CholletOrder10.DoubleBorder
