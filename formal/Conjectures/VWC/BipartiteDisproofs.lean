import Conjectures.VWC.Defs

/-!
# Bipartite Very Well-Covered Disproofs (`α = 694` LC, `α = 704` Unimodality + Exact Global Peaks)

Constructs the connected bipartite VWC (Ravindra) family
  `bipXJoin a c b = (a * K_{c,c}) ∨_X (b * K_2)`
directly on Mathlib's `SimpleGraph`, proves its bipartiteness (`SimpleGraph.IsBipartite`),
connectedness (`SimpleGraph.Connected`), very well-coveredness (`IsVeryWellCovered`), and exact
independence polynomial evaluation identity, and kernel-certifies:

1. `disproof_log_concavity_bip_694` (`a = 122, c = 4, b = 206`, `α = 694`, `|V| = 1388`):
   connected, bipartite, VWC, `¬ IsLogConcave`, exact LC failure set `{351}`, exact peak `{381}`.
2. `disproof_unimodality_bip_704` (`a = 125, c = 4, b = 204`, `α = 704`, `|V| = 1408`):
   connected, bipartite, VWC, `¬ IsUnimodal ∧ ¬ IsLogConcave`, exact global peak set `{370, 375}`,
   exact global dip set `{374}`, and exact LC failure set `{372, 373, 374}`.
-/

namespace Conjectures.VWC

open SimpleGraph Polynomial

/-! ### Bipartite `X`-Join Family `(a * K_{c,c}) ∨_X (b * K_2)` -/

/-- Index set of matching pairs for `bipXJoin a c b`: `a` twin blocks of size `c` plus `b` edges. -/
abbrev BipIndex (a c b : ℕ) := (Fin a × Fin c) ⊕ Fin b

/-- Preorder `D` for `bipXJoin a c b`: equivalence relation identifying vertices in the same `K_{c,c}` block. -/
def bipD {a c b : ℕ} : BipIndex a c b → BipIndex a c b → Prop
  | Sum.inl (p₁, _), Sum.inl (p₂, _) => p₁ = p₂
  | Sum.inr j₁, Sum.inr j₂ => j₁ = j₂
  | _, _ => False

/-- Induced graph `H = G[X]` for `bipXJoin a c b`: complete bipartite join between the `A` and `B` sides. -/
def bipH (a c b : ℕ) : SimpleGraph (BipIndex a c b) where
  Adj u v :=
    match u, v with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm := ⟨by rintro (u | u) (v | v) h <;> exact h⟩
  loopless := ⟨by rintro (u | u) <;> simp⟩

/-- The connected bipartite VWC graph `(a * K_{c,c}) ∨_X (b * K_2)` on `2 * (a * c + b)` vertices. -/
def bipXJoin (a c b : ℕ) : SimpleGraph (BipIndex a c b × Bool) :=
  vwcGraph bipD (bipH a c b)

theorem bipXJoin_card (a c b : ℕ) :
    Fintype.card (BipIndex a c b × Bool) = 2 * (a * c + b) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  ring

theorem bipXJoin_vwc (a c b : ℕ) : IsVeryWellCovered (bipXJoin a c b) := by
  refine vwcGraph_vwc bipD (bipH a c b) ?_ ?_ ?_ ?_
  · rintro (⟨p, q⟩ | j) <;> rfl
  · rintro (⟨p₁, q₁⟩ | j₁) (⟨p₂, q₂⟩ | j₂) (⟨p₃, q₃⟩ | j₃) h1 h2
    · exact h1.trans h2
    · exact h2.elim
    · exact h1.elim
    · exact h1.elim
    · exact h1.elim
    · exact h1.elim
    · exact h2.elim
    · exact h1.trans h2
  · rintro (⟨p₁, q₁⟩ | j₁) (⟨p₂, q₂⟩ | j₂) hD hH
    · exact hH
    · exact hD
    · exact hD
    · exact hH
  · rintro (⟨p₁, q₁⟩ | j₁) (⟨p₂, q₂⟩ | j₂) (⟨p₃, q₃⟩ | j₃) hH hD <;> first | exact hH | exact hD | trivial

theorem bipXJoin_indepNum (a c b : ℕ) : (bipXJoin a c b).indepNum = a * c + b := by
  have h := vwcGraph_indepNum bipD (bipH a c b)
    (by rintro (⟨p, q⟩ | j) <;> rfl)
    (by
      rintro (⟨p₁, q₁⟩ | j₁) (⟨p₂, q₂⟩ | j₂) (⟨p₃, q₃⟩ | j₃) h1 h2 <;>
        first | exact h1.trans h2 | exact h1.elim | exact h2.elim)
    (by rintro (⟨p₁, q₁⟩ | j₁) (⟨p₂, q₂⟩ | j₂) hD hH <;> first | exact hH | exact hD)
    (by
      rintro (⟨p₁, q₁⟩ | j₁) (⟨p₂, q₂⟩ | j₂) (⟨p₃, q₃⟩ | j₃) hH hD <;>
        first | exact hH | exact hD | trivial)
  simpa [bipXJoin, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using h

theorem bipXJoin_bipartite (a c b : ℕ) : (bipXJoin a c b).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun v : BipIndex a c b × Bool =>
      match v with
      | (Sum.inl _, false) => (0 : Fin 2)
      | (Sum.inr _, true)  => (0 : Fin 2)
      | (Sum.inl _, true)  => (1 : Fin 2)
      | (Sum.inr _, false) => (1 : Fin 2)) ?_⟩
  rintro ⟨u | u, bu⟩ ⟨v | v, bv⟩ hadj
  · cases bu <;> cases bv <;> first | exact hadj.elim | (dsimp only; decide)
  · cases bu <;> cases bv <;> first | exact hadj.elim | (dsimp only; decide)
  · cases bu <;> cases bv <;> first | exact hadj.elim | (dsimp only; decide)
  · cases bu <;> cases bv <;> first | exact hadj.elim | (dsimp only; decide)

theorem bipXJoin_connected {a c b : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hb : 1 ≤ b) :
    (bipXJoin a c b).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let u₀ : BipIndex a c b := Sum.inl (⟨0, ha⟩, ⟨0, hc⟩)
  let w₀ : BipIndex a c b := Sum.inr ⟨0, hb⟩
  have h_u0_w0 : (bipXJoin a c b).Adj (u₀, false) (w₀, false) := trivial
  refine ⟨(u₀, false), ?_⟩
  have hX : ∀ u : BipIndex a c b, (bipXJoin a c b).Reachable (u₀, false) (u, false) := by
    rintro (p | j)
    · exact (SimpleGraph.Adj.reachable h_u0_w0).trans
        (SimpleGraph.Adj.reachable (show (bipXJoin a c b).Adj (w₀, false) (Sum.inl p, false) from trivial))
    · exact SimpleGraph.Adj.reachable (show (bipXJoin a c b).Adj (u₀, false) (Sum.inr j, false) from trivial)
  rintro ⟨u, b'⟩
  cases b'
  · exact hX u
  · have hmate : (bipXJoin a c b).Adj (u, false) (u, true) := by
      cases u <;> rfl
    exact (hX u).trans (SimpleGraph.Adj.reachable hmate)

/-! ### Exact Closed-Form Evaluation Identity for `bipXJoin a c b` -/

/-- Helper: sum over all subsets `S` of `Fin a × Fin c` of
    `x^|S| * (1 + x)^(c * (a - |proj₁(S)|))` equals `(2 * (1 + x)^c - 1)^a`. -/
theorem sum_blocks_eval (a c x : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin a × Fin c)).powerset,
      x ^ S.card * (1 + x) ^ (a * c - c * (S.image Prod.fst).card) =
    (2 * (1 + x) ^ c - 1) ^ a := by
  induction a with
  | zero =>
    simp
  | succ a ih =>
    have hsplit : ∀ S : Finset (Fin (a + 1) × Fin c),
        S.card =
          (Finset.univ.filter (fun p : Fin a × Fin c => (p.1.castSucc, p.2) ∈ S)).card +
          (Finset.univ.filter (fun q : Fin c => (Fin.last a, q) ∈ S)).card := by
      intro S
      let e1 : Fin a × Fin c ↪ Fin (a + 1) × Fin c :=
        ⟨fun p => (p.1.castSucc, p.2), fun p₁ p₂ h => by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact Prod.ext (Fin.castSucc_injective a h1) h2⟩
      let e2 : Fin c ↪ Fin (a + 1) × Fin c :=
        ⟨fun q => (Fin.last a, q), fun _ _ h => (Prod.mk.inj h).2⟩
      have he1 : ∀ p, e1 p = (p.1.castSucc, p.2) := fun _ => rfl
      have he2 : ∀ q, e2 q = (Fin.last a, q) := fun _ => rfl
      have hdisj : Disjoint
          ((Finset.univ.filter (fun p : Fin a × Fin c => (p.1.castSucc, p.2) ∈ S)).map e1)
          ((Finset.univ.filter (fun q : Fin c => (Fin.last a, q) ∈ S)).map e2) := by
        rw [Finset.disjoint_left]
        rintro ⟨i, q⟩ h1 h2
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, he1, he2] at h1 h2
        obtain ⟨⟨i', _⟩, _, h1'⟩ := h1
        obtain ⟨_, _, h2'⟩ := h2
        have : i'.castSucc = Fin.last a := (Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm
        exact Fin.castSucc_ne_last i' this
      have hunion :
          (Finset.univ.filter (fun p : Fin a × Fin c => (p.1.castSucc, p.2) ∈ S)).map e1 ∪
          (Finset.univ.filter (fun q : Fin c => (Fin.last a, q) ∈ S)).map e2 = S := by
        ext ⟨i, q⟩
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp [he1, he2, Fin.castSucc_ne_last]
        · simp [he1, he2, (Fin.castSucc_ne_last i').symm]
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_map, Finset.card_map] at hc
      exact hc
    -- Sum over pairs (S_rest : Finset (Fin a × Fin c), T : Finset (Fin c))
    let f1 : Finset (Fin a × Fin c) → ℕ :=
      fun S => x ^ S.card * (1 + x) ^ (a * c - c * (S.image Prod.fst).card)
    let f2 : Finset (Fin c) → ℕ :=
      fun T => x ^ T.card * (1 + x) ^ (if T = ∅ then c else 0)
    have hf2 : ∑ T ∈ (Finset.univ : Finset (Fin c)).powerset, f2 T = 2 * (1 + x) ^ c - 1 := by
      have hemp : (∅ : Finset (Fin c)) ∈ (Finset.univ : Finset (Fin c)).powerset := by simp
      rw [← Finset.add_sum_erase _ _ hemp]
      have hnonempty :
          ∑ T ∈ (Finset.univ : Finset (Fin c)).powerset.erase ∅, f2 T + 1 = (1 + x) ^ c := by
        have hsum_all : ∑ T ∈ (Finset.univ : Finset (Fin c)).powerset, x ^ T.card = (1 + x) ^ c := by
          have := congrArg (Polynomial.eval x) (sum_powerset_X_pow_card (Finset.univ : Finset (Fin c)))
          simpa [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_one, Polynomial.eval_X] using this
        rw [← Finset.add_sum_erase _ _ hemp] at hsum_all
        have hcongr :
            ∑ T ∈ (Finset.univ : Finset (Fin c)).powerset.erase ∅, f2 T =
            ∑ T ∈ (Finset.univ : Finset (Fin c)).powerset.erase ∅, x ^ T.card := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hne : T ≠ ∅ := (Finset.mem_erase.mp hT).1
          simp [f2, hne]
        rw [hcongr]
        simp only [Finset.card_empty, pow_zero] at hsum_all
        omega
      have hf2_emp : f2 ∅ = (1 + x) ^ c := by simp [f2]
      rw [hf2_emp]
      omega
    rw [pow_succ, ← ih, ← hf2, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    let e1 : Fin a × Fin c ↪ Fin (a + 1) × Fin c :=
      ⟨fun p => (p.1.castSucc, p.2), fun p₁ p₂ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (Fin.castSucc_injective a h1) h2⟩
    let e2 : Fin c ↪ Fin (a + 1) × Fin c :=
      ⟨fun q => (Fin.last a, q), fun _ _ h => (Prod.mk.inj h).2⟩
    have he1 : ∀ p, e1 p = (p.1.castSucc, p.2) := fun _ => rfl
    have he2 : ∀ q, e2 q = (Fin.last a, q) := fun _ => rfl
    refine Finset.sum_bij (fun S _ =>
      (Finset.univ.filter (fun p : Fin a × Fin c => (p.1.castSucc, p.2) ∈ S),
       Finset.univ.filter (fun q : Fin c => (Fin.last a, q) ∈ S))) ?_ ?_ ?_ ?_
    · intro S _
      simp
    · intro S₁ _ S₂ _ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      ext ⟨i, q⟩
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa using Finset.ext_iff.mp h2 q
      · simpa using Finset.ext_iff.mp h1 (i', q)
    · rintro ⟨S₁, T⟩ _
      refine ⟨S₁.map e1 ∪ T.map e2, by simp, ?_⟩
      ext x
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, he1, he2, Prod.mk.injEq, Fin.castSucc_inj]
        constructor
        · rintro (⟨p, hp, h1, h2⟩ | ⟨q, _, h1, _⟩)
          · have : p = x := Prod.ext h1 h2; exact this ▸ hp
          · exact (Fin.castSucc_ne_last x.1 h1.symm).elim
        · intro hx; left; exact ⟨x, hx, rfl, rfl⟩
      · simp [he1, he2]
    · intro S _
      set S₁ := Finset.univ.filter (fun p : Fin a × Fin c => (p.1.castSucc, p.2) ∈ S)
      set T := Finset.univ.filter (fun q : Fin c => (Fin.last a, q) ∈ S)
      have hproj : (S.image Prod.fst).card =
          (S₁.image Prod.fst).card + (if T = ∅ then 0 else 1) := by
        let embC : Fin a ↪ Fin (a + 1) := ⟨Fin.castSucc, Fin.castSucc_injective a⟩
        have hpart : S.image Prod.fst =
            (S₁.image Prod.fst).map embC ∪ (if T = ∅ then ∅ else {Fin.last a}) := by
          ext i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · by_cases hT : T = ∅
            · simp only [hT, ↓reduceIte, Finset.union_empty, Finset.mem_image, Finset.mem_map,
                embC, Function.Embedding.coeFn_mk, Prod.exists, Fin.castSucc_ne_last, and_false,
                exists_false, iff_false, not_exists, not_and]
              intro j q hSq hjeq
              have hqT : q ∈ T := by
                simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
                exact hjeq ▸ hSq
              rw [hT] at hqT
              exact Finset.notMem_empty q hqT
            · simp only [hT, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, or_true, iff_true,
                Finset.mem_image, Prod.exists]
              obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hT
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hq
              exact ⟨Fin.last a, q, hq, rfl⟩
          · simp only [Finset.mem_image, Finset.mem_union, Finset.mem_map, embC,
              Function.Embedding.coeFn_mk, Prod.exists]
            have hne_last : i'.castSucc ∉ (if T = ∅ then (∅ : Finset (Fin (a + 1))) else {Fin.last a}) := by
              split_ifs <;> simp [Fin.castSucc_ne_last]
            simp only [hne_last, or_false]
            constructor
            · rintro ⟨j, q, hSq, hj⟩
              exact ⟨i', ⟨i', q, by
                simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
                exact hj ▸ hSq, rfl⟩, rfl⟩
            · rintro ⟨j, ⟨j', q, hS1, rfl⟩, hj⟩
              simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hS1
              exact ⟨j'.castSucc, q, hS1, hj⟩
        have hdisj : Disjoint ((S₁.image Prod.fst).map embC)
            (if T = ∅ then (∅ : Finset (Fin (a + 1))) else {Fin.last a}) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          simp only [Finset.mem_map, embC, Function.Embedding.coeFn_mk] at h1
          obtain ⟨j, _, rfl⟩ := h1
          split_ifs at h2 <;> simp [Fin.castSucc_ne_last] at h2
        rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map]
        split_ifs <;> simp
      have hle : (S₁.image Prod.fst).card ≤ a := by
        simpa using Finset.card_le_univ (S₁.image Prod.fst)
      have hexp : (a + 1) * c - c * (S.image Prod.fst).card =
          (a * c - c * (S₁.image Prod.fst).card) + (if T = ∅ then c else 0) := by
        rw [hproj]
        have hmul : c * (S₁.image Prod.fst).card ≤ a * c := by
          rw [mul_comm c]; exact Nat.mul_le_mul_right c hle
        split_ifs
        · simp only [Nat.add_zero, Nat.add_mul, Nat.one_mul]; omega
        · simp only [Nat.add_zero, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]; omega
      rw [hsplit S, hexp, pow_add, pow_add]
      dsimp only [f1, f2]
      ring

/-- Exact closed-form evaluation of `I(bipXJoin a c b; x)` for every `a, c, b, x : ℕ`. -/
theorem eval_indepPoly_bipXJoin (a c b x : ℕ) :
    (indepPoly (bipXJoin a c b)).eval x =
      (1 + x) ^ b * (2 * (1 + x) ^ c - 1) ^ a +
      (1 + x) ^ (a * c) * (1 + 2 * x) ^ b -
      (1 + x) ^ (a * c + b) := by
  classical
  have hmaster := congrArg (Polynomial.eval x) (indepPoly_vwcGraph bipD (bipH a c b))
  rw [Polynomial.eval_finsetSum] at hmaster
  simp_rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X] at hmaster
  let indH := Finset.univ.powerset.filter (fun S : Finset (BipIndex a c b) => (bipH a c b).IsIndepSet (S : Set (BipIndex a c b)))
  let embL : Fin a × Fin c ↪ BipIndex a c b := ⟨Sum.inl, Sum.inl_injective⟩
  let embR : Fin b ↪ BipIndex a c b := ⟨Sum.inr, Sum.inr_injective⟩
  let mapL : Finset (Fin a × Fin c) ↪ Finset (BipIndex a c b) :=
    ⟨Finset.map embL, Finset.map_injective embL⟩
  let mapR : Finset (Fin b) ↪ Finset (BipIndex a c b) :=
    ⟨Finset.map embR, Finset.map_injective embR⟩
  let imgL := (Finset.univ : Finset (Fin a × Fin c)).powerset.map mapL
  let imgR := (Finset.univ : Finset (Fin b)).powerset.map mapR
  have hunion : indH = imgL ∪ imgR := by
    ext S
    simp only [indH, imgL, imgR, mapL, mapR, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
      Finset.mem_powerset, Finset.subset_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · intro hS
      by_cases hL : ∃ p, Sum.inl p ∈ S
      · left
        obtain ⟨p₀, hp₀⟩ := hL
        have hnoR : ∀ j, Sum.inr j ∉ S := fun j hj => hS hp₀ hj (by simp) trivial
        refine ⟨Finset.univ.filter (fun p => Sum.inl p ∈ S), ?_⟩
        ext (p | j)
        · simp [embL]
        · simp [embL, hnoR j]
      · right
        push Not at hL
        refine ⟨Finset.univ.filter (fun j => Sum.inr j ∈ S), ?_⟩
        ext (p | j)
        · simp [embR, hL p]
        · simp [embR]
    · rintro (⟨A, rfl⟩ | ⟨B, rfl⟩)
      · rw [SimpleGraph.isIndepSet_iff]
        rintro x hx y hy _
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, embL, Function.Embedding.coeFn_mk] at hx hy
        obtain ⟨_, _, rfl⟩ := hx
        obtain ⟨_, _, rfl⟩ := hy
        exact fun h => h
      · rw [SimpleGraph.isIndepSet_iff]
        rintro x hx y hy _
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, embR, Function.Embedding.coeFn_mk] at hx hy
        obtain ⟨_, _, rfl⟩ := hx
        obtain ⟨_, _, rfl⟩ := hy
        exact fun h => h
  have hinter : imgL ∩ imgR = {∅} := by
    ext S
    simp only [imgL, imgR, mapL, mapR, Finset.mem_inter, Finset.mem_map, Finset.mem_powerset,
      Finset.subset_univ, true_and, Function.Embedding.coeFn_mk, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨A, rfl⟩, ⟨B, hAB⟩⟩
      ext (p | j)
      · have hmem := Finset.ext_iff.mp hAB (Sum.inl p)
        simp [embL, embR] at hmem
        simp [embL, hmem]
      · simp [embL]
    · rintro rfl
      exact ⟨⟨∅, by simp⟩, ⟨∅, by simp⟩⟩
  let g : Finset (BipIndex a c b) → ℕ :=
    fun S => x ^ S.card * (1 + x) ^ (Fintype.card (BipIndex a c b) - (downClosed bipD S).card)
  have hsum_ui := Finset.sum_union_inter (s₁ := imgL) (s₂ := imgR) (f := g)
  rw [← hunion, hinter, Finset.sum_singleton] at hsum_ui
  have hg_emp : g ∅ = (1 + x) ^ (a * c + b) := by
    have hdc : downClosed (bipD (a := a) (c := c) (b := b)) ∅ = ∅ := by
      ext u; simp [downClosed]
    simp [g, hdc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hsumL : ∑ S ∈ imgL, g S = (1 + x) ^ b * (2 * (1 + x) ^ c - 1) ^ a := by
    rw [Finset.sum_map, ← sum_blocks_eval a c x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [g, mapL, Function.Embedding.coeFn_mk, Finset.card_map]
    have hdc : (downClosed bipD (A.map embL)).card = c * (A.image Prod.fst).card := by
      have heq : downClosed bipD (A.map embL) =
          ((A.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin c))).map embL := by
        ext (⟨p, q⟩ | j)
        · simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_product, Finset.mem_image, embL, Function.Embedding.coeFn_mk, bipD]
          constructor
          · rintro ⟨_, ⟨⟨p', q'⟩, hA, rfl⟩, hpp'⟩
            exact ⟨(p, q), ⟨⟨(p', q'), hA, hpp'.symm⟩, trivial⟩, rfl⟩
          · rintro ⟨⟨p', q'⟩, ⟨⟨⟨p'', q''⟩, hA, hp⟩, _⟩, heq⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl_injective heq)
            exact ⟨Sum.inl (p'', q''), ⟨(p'', q''), hA, rfl⟩, hp.symm⟩
        · simp [downClosed, embL, bipD]
      rw [heq, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    simp only [hdc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hle : c * (A.image Prod.fst).card ≤ a * c := by
      rw [mul_comm c]
      exact Nat.mul_le_mul_right c (by simpa using Finset.card_le_univ (A.image Prod.fst))
    have hexp : a * c + b - c * (A.image Prod.fst).card = b + (a * c - c * (A.image Prod.fst).card) := by omega
    rw [hexp, pow_add]
    ring
  have hsumR : ∑ S ∈ imgR, g S = (1 + x) ^ (a * c) * (1 + 2 * x) ^ b := by
    rw [Finset.sum_map]
    have hbot := congrArg (Polynomial.eval x) (indepPoly_corona_bot (U := Fin b))
    rw [eval_indepPoly_coronaGraph] at hbot
    have hconvR :
        ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin b) => (⊥ : SimpleGraph (Fin b)).IsIndepSet (S : Set (Fin b))),
          x ^ S.card * (1 + x) ^ (Fintype.card (Fin b) - S.card) =
        ∑ S ∈ (Finset.univ : Finset (Fin b)).powerset,
          x ^ S.card * (1 + x) ^ (Fintype.card (Fin b) - S.card) :=
      Finset.sum_congr (by ext S; simp [SimpleGraph.isIndepSet_iff, Set.Pairwise]) (fun _ _ => rfl)
    rw [hconvR] at hbot
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Fintype.card_fin] at hbot
    rw [← hbot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp only [g, mapR, Function.Embedding.coeFn_mk, Finset.card_map]
    have hdc : (downClosed bipD (B.map embR)).card = B.card := by
      have heq : downClosed bipD (B.map embR) = B.map embR := by
        ext (p | j)
        · simp [downClosed, embR, bipD]
        · simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            embR, Function.Embedding.coeFn_mk, bipD]
          constructor
          · rintro ⟨_, ⟨j', hB, rfl⟩, hjj'⟩
            exact ⟨j', hB, congrArg Sum.inr hjj'.symm⟩
          · rintro ⟨j', hB, heq⟩
            have hjj := Sum.inr_injective heq
            subst hjj
            exact ⟨Sum.inr j', ⟨j', hB, rfl⟩, rfl⟩
      rw [heq, Finset.card_map]
    simp only [hdc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hle : B.card ≤ b := by simpa using Finset.card_le_univ B
    have hexp : a * c + b - B.card = a * c + (b - B.card) := by omega
    rw [hexp, pow_add]
    ring
  have hconvH :
      ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (BipIndex a c b) => (bipH a c b).IsIndepSet (S : Set (BipIndex a c b))),
        g S = ∑ S ∈ indH, g S :=
    Finset.sum_congr (by ext S; simp [indH]) (fun _ _ => rfl)
  have htotal : (indepPoly (bipXJoin a c b)).eval x + (1 + x) ^ (a * c + b) =
      (1 + x) ^ b * (2 * (1 + x) ^ c - 1) ^ a + (1 + x) ^ (a * c) * (1 + 2 * x) ^ b := by
    rw [bipXJoin, hmaster, hconvH, ← hsumL, ← hsumR, ← hg_emp]
    exact hsum_ui
  omega

/-! ### Fast Structural Binary Exponentiation & `O(log n)` Packed Kronecker Scanner -/

/-- Structural binary exponentiation with fuel `k`: computes `a ^ n` for all `n < 2 ^ k`
    using only `O(k)` kernel multiplications (never triggers `Nat.pow` threshold or recursion blowup). -/
def fastPowAux (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | k + 1, n =>
    let h := fastPowAux a k (n / 2)
    if n % 2 = 0 then h * h else a * (h * h)

theorem fastPowAux_eq_pow (a k n : ℕ) (hn : n < 2 ^ k) :
    fastPowAux a k n = a ^ n := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ m =>
      simp only [fastPowAux]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      have hhalf : (m + 1) / 2 < 2 ^ k := by omega
      rw [ih ((m + 1) / 2) hhalf]
      split_ifs with heven
      · rw [← pow_add]; congr 1; omega
      · rw [← pow_add, ← pow_succ']; congr 1; omega

/-- Fast exact `a ^ n` for all `n < 65536`. -/
def fastPow (a n : ℕ) : ℕ := fastPowAux a 16 n

theorem fastPow_eq_pow (a n : ℕ) (hn : n < 65536) : fastPow a n = a ^ n :=
  fastPowAux_eq_pow a 16 n (by simpa using hn)

theorem one_shiftLeft_eq_two_pow (W : ℕ) : 1 <<< W = 2 ^ W := by
  rw [Nat.shiftLeft_eq, one_mul]

/-- Extract lowest `W` bits of `n` (`n % 2 ^ W`). -/
def lowDigit (W n : ℕ) : ℕ := n - ((n >>> W) <<< W)

theorem lowDigit_eq_coeffAt_zero (W n : ℕ) : lowDigit W n = coeffAt W n 0 := by
  simp [lowDigit, coeffAt]

theorem coeffAt_eq_div_mod (W n i : ℕ) : coeffAt W n i = (n / 2 ^ (W * i)) % 2 ^ W := by
  unfold coeffAt
  rw [sub_shiftRight_shiftLeft_eq_mod, Nat.shiftRight_eq_div_pow]

theorem coeffAt_mod_of_lt (W half n i : ℕ) (hi : i < half) :
    coeffAt W (n - ((n >>> (W * half)) <<< (W * half))) i = coeffAt W n i := by
  rw [coeffAt_eq_div_mod, coeffAt_eq_div_mod, sub_shiftRight_shiftLeft_eq_mod]
  exact mod_pow_div_pow_mod W half i n hi

theorem coeffAt_shiftRight (W half n j : ℕ) :
    coeffAt W (n >>> (W * half)) j = coeffAt W n (half + j) := by
  rw [coeffAt_eq_div_mod, coeffAt_eq_div_mod, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add, ← Nat.mul_add]

/-- Binary-tree scanner over packed base-`2^W` digits for indices `[lo, lo + len)` with
    boundary neighbors `prev` (index `lo - 1`) and `next` (index `lo + len`).
    Recursion depth is `O(log₂ len)`, zero `Nat.pow`, zero large list appends. -/
def scanPackedAux (W : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (List ℕ × List ℕ × List ℕ)
  | _, _, 0, _, _, _ => ([], [], [])
  | _, lo, 1, n, prev, next =>
    let curr := lowDigit W n
    let pks := if prev < curr && next < curr then [lo] else []
    let dps := if curr < prev && curr < next then [lo] else []
    let lcs := if curr * curr < prev * next then [lo] else []
    (pks, dps, lcs)
  | 0, _, _ + 2, _, _, _ => ([], [], [])
  | fuel + 1, lo, len + 2, n, prev, next =>
    let half := (len + 2) / 2
    let shift := W * half
    let hi := n >>> shift
    let loPart := n - (hi <<< shift)
    let midLeft := coeffAt W loPart (half - 1)
    let midRight := lowDigit W hi
    let (p1, d1, l1) := scanPackedAux W fuel lo half loPart prev midRight
    let (p2, d2, l2) := scanPackedAux W fuel (lo + half) (len + 2 - half) hi midLeft next
    (p1 ++ p2, d1 ++ d2, l1 ++ l2)

/-- Full interior peak/dip/LC scanner for a degree-`m` polynomial packed in `val` at bit-width `W`. -/
def scanPacked (W m val : ℕ) : List ℕ × List ℕ × List ℕ :=
  let c0 := lowDigit W val
  let cm := coeffAt W val m
  let inner := val >>> W
  scanPackedAux W 13 1 (m - 1) inner c0 cm

private theorem scanPackedAux_one_spec (p : Polynomial ℕ) (W fuel lo n prev next : ℕ)
    (hcurr : lowDigit W n = p.coeff lo)
    (hprev : prev = p.coeff (lo - 1))
    (hnext : next = p.coeff (lo + 1)) :
    let r := scanPackedAux W fuel lo 1 n prev next
    (∀ k, k ∈ r.1 ↔ lo ≤ k ∧ k < lo + 1 ∧ p.coeff (k - 1) < p.coeff k ∧ p.coeff (k + 1) < p.coeff k) ∧
    (∀ k, k ∈ r.2.1 ↔ lo ≤ k ∧ k < lo + 1 ∧ p.coeff k < p.coeff (k - 1) ∧ p.coeff k < p.coeff (k + 1)) ∧
    (∀ k, k ∈ r.2.2 ↔ lo ≤ k ∧ k < lo + 1 ∧ (p.coeff k) ^ 2 < p.coeff (k - 1) * p.coeff (k + 1)) := by
  have heq : scanPackedAux W fuel lo 1 n prev next =
      (if prev < lowDigit W n && next < lowDigit W n then [lo] else [],
       if lowDigit W n < prev && lowDigit W n < next then [lo] else [],
       if lowDigit W n * lowDigit W n < prev * next then [lo] else []) := by
    cases fuel <;> rfl
  dsimp only
  rw [heq, hcurr, hprev, hnext]
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · by_cases h : p.coeff (lo - 1) < p.coeff lo ∧ p.coeff (lo + 1) < p.coeff lo
    · have hb : (decide (p.coeff (lo - 1) < p.coeff lo) && decide (p.coeff (lo + 1) < p.coeff lo)) = true := by
        simp [h]
      simp only [hb, ↓reduceIte, List.mem_singleton]
      exact ⟨by rintro rfl; exact ⟨le_refl _, by omega, h.1, h.2⟩, fun ⟨h1, h2, _, _⟩ => by omega⟩
    · have hb : (decide (p.coeff (lo - 1) < p.coeff lo) && decide (p.coeff (lo + 1) < p.coeff lo)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
      intro h1 h2 h3 h4
      have hk : k = lo := by omega
      subst hk; exact h ⟨h3, h4⟩
  · by_cases h : p.coeff lo < p.coeff (lo - 1) ∧ p.coeff lo < p.coeff (lo + 1)
    · have hb : (decide (p.coeff lo < p.coeff (lo - 1)) && decide (p.coeff lo < p.coeff (lo + 1))) = true := by
        simp [h]
      simp only [hb, ↓reduceIte, List.mem_singleton]
      exact ⟨by rintro rfl; exact ⟨le_refl _, by omega, h.1, h.2⟩, fun ⟨h1, h2, _, _⟩ => by omega⟩
    · have hb : (decide (p.coeff lo < p.coeff (lo - 1)) && decide (p.coeff lo < p.coeff (lo + 1))) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
      intro h1 h2 h3 h4
      have hk : k = lo := by omega
      subst hk; exact h ⟨h3, h4⟩
  · by_cases h : p.coeff lo * p.coeff lo < p.coeff (lo - 1) * p.coeff (lo + 1)
    · simp only [h, ↓reduceIte, List.mem_singleton]
      exact ⟨by rintro rfl; exact ⟨le_refl _, by omega, by simpa [sq] using h⟩,
        fun ⟨h1, h2, _⟩ => by omega⟩
    · simp only [h, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
      intro h1 h2 h3
      have hk : k = lo := by omega
      subst hk; exact h (by simpa [sq] using h3)

theorem scanPackedAux_spec (p : Polynomial ℕ) (W : ℕ) :
    ∀ (fuel lo len n prev next : ℕ),
      1 ≤ lo → len ≤ 2 ^ fuel →
      (∀ i < len, coeffAt W n i = p.coeff (lo + i)) →
      prev = p.coeff (lo - 1) →
      next = p.coeff (lo + len) →
      let r := scanPackedAux W fuel lo len n prev next
      (∀ k, k ∈ r.1 ↔ lo ≤ k ∧ k < lo + len ∧ p.coeff (k - 1) < p.coeff k ∧ p.coeff (k + 1) < p.coeff k) ∧
      (∀ k, k ∈ r.2.1 ↔ lo ≤ k ∧ k < lo + len ∧ p.coeff k < p.coeff (k - 1) ∧ p.coeff k < p.coeff (k + 1)) ∧
      (∀ k, k ∈ r.2.2 ↔ lo ≤ k ∧ k < lo + len ∧ (p.coeff k) ^ 2 < p.coeff (k - 1) * p.coeff (k + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len n prev next hlo hlen hdig hprev hnext
    have hle1 : len ≤ 1 := by simpa using hlen
    match len with
    | 0 =>
      refine ⟨fun k => by simp [scanPackedAux]; omega,
              fun k => by simp [scanPackedAux]; omega,
              fun k => by simp [scanPackedAux]; omega⟩
    | 1 =>
      exact scanPackedAux_one_spec p W 0 lo n prev next
        (by rw [lowDigit_eq_coeffAt_zero, hdig 0 (by omega), Nat.add_zero]) hprev hnext
    | _ + 2 => omega
  | succ fuel ih =>
    intro lo len n prev next hlo hlen hdig hprev hnext
    match len with
    | 0 =>
      refine ⟨fun k => by simp [scanPackedAux]; omega,
              fun k => by simp [scanPackedAux]; omega,
              fun k => by simp [scanPackedAux]; omega⟩
    | 1 =>
      exact scanPackedAux_one_spec p W (fuel + 1) lo n prev next
        (by rw [lowDigit_eq_coeffAt_zero, hdig 0 (by omega), Nat.add_zero]) hprev hnext
    | len' + 2 =>
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
      set half := (len' + 2) / 2
      have hhalf_le : half ≤ 2 ^ fuel := by omega
      have hrem_le : len' + 2 - half ≤ 2 ^ fuel := by omega
      set hi := n >>> (W * half)
      set loPart := n - (hi <<< (W * half))
      have hdig1 : ∀ i < half, coeffAt W loPart i = p.coeff (lo + i) := fun i hi' => by
        rw [coeffAt_mod_of_lt W half n i hi', hdig i (by omega)]
      have hdig2 : ∀ j < len' + 2 - half, coeffAt W hi j = p.coeff (lo + half + j) := fun j hj => by
        rw [coeffAt_shiftRight, hdig (half + j) (by omega), Nat.add_assoc]
      have hmidL : coeffAt W loPart (half - 1) = p.coeff (lo + half - 1) := by
        rw [hdig1 (half - 1) (by omega)]; congr 1; omega
      have hmidR : lowDigit W hi = p.coeff (lo + half) := by
        rw [lowDigit_eq_coeffAt_zero, hdig2 0 (by omega), Nat.add_zero]
      have ih1 := ih lo half loPart prev (lowDigit W hi) hlo hhalf_le hdig1 hprev hmidR
      have ih2 := ih (lo + half) (len' + 2 - half) hi (coeffAt W loPart (half - 1)) next
        (by omega) hrem_le hdig2 hmidL (by rw [hnext]; congr 1; omega)
      have hunf : scanPackedAux W (fuel + 1) lo (len' + 2) n prev next =
          let r1 := scanPackedAux W fuel lo half loPart prev (lowDigit W hi)
          let r2 := scanPackedAux W fuel (lo + half) (len' + 2 - half) hi (coeffAt W loPart (half - 1)) next
          (r1.1 ++ r2.1, r1.2.1 ++ r2.2.1, r1.2.2 ++ r2.2.2) := rfl
      dsimp only
      rw [hunf]
      refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
      · rw [List.mem_append, ih1.1 k, ih2.1 k]
        constructor
        · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;> exact ⟨by omega, by omega, h3, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          by_cases hk : k < lo + half
          · exact Or.inl ⟨h1, hk, h3, h4⟩
          · exact Or.inr ⟨by omega, by omega, h3, h4⟩
      · rw [List.mem_append, ih1.2.1 k, ih2.2.1 k]
        constructor
        · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;> exact ⟨by omega, by omega, h3, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          by_cases hk : k < lo + half
          · exact Or.inl ⟨h1, hk, h3, h4⟩
          · exact Or.inr ⟨by omega, by omega, h3, h4⟩
      · rw [List.mem_append, ih1.2.2 k, ih2.2.2 k]
        constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by omega, by omega, h3⟩
        · rintro ⟨h1, h2, h3⟩
          by_cases hk : k < lo + half
          · exact Or.inl ⟨h1, hk, h3⟩
          · exact Or.inr ⟨by omega, by omega, h3⟩

theorem scanPacked_spec (p : Polynomial ℕ) (W m : ℕ)
    (hdeg : p.natDegree = m) (hm1 : 1 ≤ m) (hm_le : m - 1 ≤ 8192)
    (hbound : p.eval 1 < 2 ^ W) :
    let r := scanPacked W m (p.eval (2 ^ W))
    (∀ k, k ∈ r.1 ↔ StrictPeakAt p k) ∧
    (∀ k, k ∈ r.2.1 ↔ StrictDipAt p k) ∧
    (∀ k, k ∈ r.2.2 ↔ 1 ≤ k ∧ k < m ∧ (p.coeff k) ^ 2 < p.coeff (k - 1) * p.coeff (k + 1)) := by
  have hdig : ∀ i < m - 1, coeffAt W (p.eval (2 ^ W) >>> W) i = p.coeff (1 + i) := by
    intro i _
    have h1 : p.eval (2 ^ W) >>> W = p.eval (2 ^ W) >>> (W * 1) := by rw [Nat.mul_one]
    rw [h1, coeffAt_shiftRight, coeffAt_eval_eq_coeff p W hbound]
  have hc0 : lowDigit W (p.eval (2 ^ W)) = p.coeff (1 - 1) := by
    rw [lowDigit_eq_coeffAt_zero, coeffAt_eval_eq_coeff p W hbound]
  have hcm : coeffAt W (p.eval (2 ^ W)) m = p.coeff (1 + (m - 1)) := by
    rw [coeffAt_eval_eq_coeff p W hbound]; congr 1; omega
  have hspec := scanPackedAux_spec p W 13 1 (m - 1) (p.eval (2 ^ W) >>> W)
    (lowDigit W (p.eval (2 ^ W))) (coeffAt W (p.eval (2 ^ W)) m)
    (le_refl 1) (by simpa using hm_le) hdig hc0 hcm
  have hlen : 1 + (m - 1) = m := by omega
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [scanPacked, hspec.1 k, hlen, StrictPeakAt, hdeg]
  · rw [scanPacked, hspec.2.1 k, hlen, StrictDipAt, hdeg]
  · rw [scanPacked, hspec.2.2 k, hlen]

/-! ### Kernel-Verified Bipartite VWC Counterexamples (`α = 694` and `α = 704`) -/

/-- Exact integer evaluation function for `bipXJoin a c b` at base `B` using `fastPow`. -/
def evalBipXJoinFast (a c b B : ℕ) : ℕ :=
  fastPow (1 + B) b * fastPow (2 * fastPow (1 + B) c - 1) a +
  fastPow (1 + B) (a * c) * fastPow (1 + 2 * B) b -
  fastPow (1 + B) (a * c + b)

theorem evalBipXJoinFast_eq (a c b B : ℕ) (h1 : a * c + b < 65536) (h2 : c < 65536) (h3 : a < 65536) :
    evalBipXJoinFast a c b B = (indepPoly (bipXJoin a c b)).eval B := by
  rw [eval_indepPoly_bipXJoin]
  unfold evalBipXJoinFast
  rw [fastPow_eq_pow (1 + B) b (by omega),
      fastPow_eq_pow (1 + B) c h2,
      fastPow_eq_pow _ a h3,
      fastPow_eq_pow (1 + B) (a * c) (by omega),
      fastPow_eq_pow (1 + 2 * B) b (by omega),
      fastPow_eq_pow (1 + B) (a * c + b) h1]

/-- Pure kernel check for `G_bip_lc = bipXJoin 122 4 206` (`α = 694`, `|V| = 1388`):
    verifies base bound `I(G; 1) < 2^832`, exact peak `[381]`, empty dip set `[]`,
    and exact LC failure set `[351]`. -/
theorem kernel_check_bip_694 :
    evalBipXJoinFast 122 4 206 1 < (1 <<< 832) ∧
    scanPacked 832 694 (evalBipXJoinFast 122 4 206 (1 <<< 832)) = ([381], [], [351]) := by
  decide

/-- Pure kernel check for `G_bip_uni = bipXJoin 125 4 204` (`α = 704`, `|V| = 1408`):
    verifies base bound `I(G; 1) < 2^840`, exact global peak set `[370, 375]`,
    exact global dip set `[374]`, and exact LC failure set `[372, 373, 374]`. -/
theorem kernel_check_bip_704 :
    evalBipXJoinFast 125 4 204 1 < (1 <<< 840) ∧
    scanPacked 840 704 (evalBipXJoinFast 125 4 204 (1 <<< 840)) =
      ([370, 375], [374], [372, 373, 374]) := by
  decide

/-- Main Theorem 1 (Bipartite Log-Concavity Disproof at `α = 694`, `|V| = 1388`):
    `G_bip_lc = bipXJoin 122 4 206` is connected, bipartite, very well-covered,
    fails log-concavity at the unique index `k = 351`, and has unique strict peak `k = 381`. -/
theorem disproof_log_concavity_bip_694 :
    let G := bipXJoin 122 4 206
    G.Connected ∧ G.IsBipartite ∧ IsVeryWellCovered G ∧
    Fintype.card (BipIndex 122 4 206 × Bool) = 1388 ∧ G.indepNum = 694 ∧
    ¬ IsLogConcave (indepPoly G) ∧
    (∀ k, StrictPeakAt (indepPoly G) k ↔ k = 381) ∧
    (∀ k, 1 ≤ k ∧ k < 694 ∧ ((indepPoly G).coeff k) ^ 2 <
        (indepPoly G).coeff (k - 1) * (indepPoly G).coeff (k + 1) ↔ k = 351) := by
  intro G
  have hdeg : (indepPoly G).natDegree = 694 := by
    rw [natDegree_indepPoly, bipXJoin_indepNum]
  have heval1 : evalBipXJoinFast 122 4 206 1 = (indepPoly G).eval 1 :=
    evalBipXJoinFast_eq 122 4 206 1 (by omega) (by omega) (by omega)
  have hevalB : evalBipXJoinFast 122 4 206 (2 ^ 832) = (indepPoly G).eval (2 ^ 832) :=
    evalBipXJoinFast_eq 122 4 206 (2 ^ 832) (by omega) (by omega) (by omega)
  have hbound : (indepPoly G).eval 1 < 2 ^ 832 := by
    rw [← heval1, ← one_shiftLeft_eq_two_pow]; exact kernel_check_bip_694.1
  have hscan : scanPacked 832 694 ((indepPoly G).eval (2 ^ 832)) = ([381], [], [351]) := by
    rw [← hevalB, ← one_shiftLeft_eq_two_pow]; exact kernel_check_bip_694.2
  have hspec := scanPacked_spec (indepPoly G) 832 694 hdeg (by omega) (by omega) hbound
  have hpeaks : ∀ k, StrictPeakAt (indepPoly G) k ↔ k = 381 := by
    intro k; rw [← hspec.1 k, hscan]; simp
  have hlcs : ∀ k, 1 ≤ k ∧ k < 694 ∧ ((indepPoly G).coeff k) ^ 2 <
      (indepPoly G).coeff (k - 1) * (indepPoly G).coeff (k + 1) ↔ k = 351 := by
    intro k; rw [← hspec.2.2 k, hscan]; simp
  have hnotlc : ¬ IsLogConcave (indepPoly G) := by
    have h351 := (hlcs 351).mpr rfl
    exact not_isLogConcave_of_witness h351.1 h351.2.2
  exact ⟨bipXJoin_connected (by omega) (by omega) (by omega),
         bipXJoin_bipartite 122 4 206,
         bipXJoin_vwc 122 4 206,
         by rw [bipXJoin_card],
         bipXJoin_indepNum 122 4 206,
         hnotlc, hpeaks, hlcs⟩

/-- Main Theorem 2 (Bipartite Unimodality & Log-Concavity Disproof at `α = 704`, `|V| = 1408`):
    `G_bip_uni = bipXJoin 125 4 204` is connected, bipartite, very well-covered,
    non-unimodal and non-log-concave, with EXACT global strict peak set `{370, 375}`,
    EXACT global strict dip set `{374}`, and EXACT LC-failure set `{372, 373, 374}`. -/
theorem disproof_unimodality_bip_704 :
    let G := bipXJoin 125 4 204
    G.Connected ∧ G.IsBipartite ∧ IsVeryWellCovered G ∧
    Fintype.card (BipIndex 125 4 204 × Bool) = 1408 ∧ G.indepNum = 704 ∧
    ¬ IsUnimodal (indepPoly G) ∧ ¬ IsLogConcave (indepPoly G) ∧
    (∀ k, StrictPeakAt (indepPoly G) k ↔ k = 370 ∨ k = 375) ∧
    (∀ k, StrictDipAt (indepPoly G) k ↔ k = 374) ∧
    (∀ k, 1 ≤ k ∧ k < 704 ∧ ((indepPoly G).coeff k) ^ 2 <
        (indepPoly G).coeff (k - 1) * (indepPoly G).coeff (k + 1) ↔
        k = 372 ∨ k = 373 ∨ k = 374) := by
  intro G
  have hdeg : (indepPoly G).natDegree = 704 := by
    rw [natDegree_indepPoly, bipXJoin_indepNum]
  have heval1 : evalBipXJoinFast 125 4 204 1 = (indepPoly G).eval 1 :=
    evalBipXJoinFast_eq 125 4 204 1 (by omega) (by omega) (by omega)
  have hevalB : evalBipXJoinFast 125 4 204 (2 ^ 840) = (indepPoly G).eval (2 ^ 840) :=
    evalBipXJoinFast_eq 125 4 204 (2 ^ 840) (by omega) (by omega) (by omega)
  have hbound : (indepPoly G).eval 1 < 2 ^ 840 := by
    rw [← heval1, ← one_shiftLeft_eq_two_pow]; exact kernel_check_bip_704.1
  have hscan : scanPacked 840 704 ((indepPoly G).eval (2 ^ 840)) =
      ([370, 375], [374], [372, 373, 374]) := by
    rw [← hevalB, ← one_shiftLeft_eq_two_pow]; exact kernel_check_bip_704.2
  have hspec := scanPacked_spec (indepPoly G) 840 704 hdeg (by omega) (by omega) hbound
  have hpeaks : ∀ k, StrictPeakAt (indepPoly G) k ↔ k = 370 ∨ k = 375 := by
    intro k; rw [← hspec.1 k, hscan]; simp
  have hdips : ∀ k, StrictDipAt (indepPoly G) k ↔ k = 374 := by
    intro k; rw [← hspec.2.1 k, hscan]; simp
  have hlcs : ∀ k, 1 ≤ k ∧ k < 704 ∧ ((indepPoly G).coeff k) ^ 2 <
      (indepPoly G).coeff (k - 1) * (indepPoly G).coeff (k + 1) ↔
      k = 372 ∨ k = 373 ∨ k = 374 := by
    intro k; rw [← hspec.2.2 k, hscan]; simp
  have hnotuni : ¬ IsUnimodal (indepPoly G) :=
    not_isUnimodal_of_strictDip ((hdips 374).mpr rfl)
  have hnotlc : ¬ IsLogConcave (indepPoly G) := by
    have h372 := (hlcs 372).mpr (Or.inl rfl)
    exact not_isLogConcave_of_witness h372.1 h372.2.2
  exact ⟨bipXJoin_connected (by omega) (by omega) (by omega),
         bipXJoin_bipartite 125 4 204,
         bipXJoin_vwc 125 4 204,
         by rw [bipXJoin_card],
         bipXJoin_indepNum 125 4 204,
         hnotuni, hnotlc, hpeaks, hdips, hlcs⟩

end Conjectures.VWC
