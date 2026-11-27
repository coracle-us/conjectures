import Conjectures.GeometricLatticeHPoly.GabidulinHPoly
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Explicit Mathlib Construction of the Affine Gabidulin Family `𝒜_{r,q}` and Theorem D (Whittle `q`-Lifts)

This module closes the bridge between genuine Mathlib `Matroid` objects and the exact `h`-polynomial
evaluators of `GabidulinHPoly.lean` (zero `sorry`, zero `native_decide`):
1. **Finite-field subspace counting (`card_submodule_finrank`, `card_submodule_finrank_ge`):**
   Proves that the number of `k`-dimensional subspaces of `V ≅ 𝔽_q^N` is `qBinom N k q`, and the
   number containing a fixed `j`-dimensional subspace is `qBinom (N - j) (k - j) q`.
2. **Truncated affine matroids (`truncAffineMatroid F V r`):**
   Constructs `T_r(AG(N, q))` as a genuine Mathlib `Matroid V`, proves finiteness, simplicity,
   rank, exact affine-subspace flat classification, and exact multichain counting
   `multichainsAtRank = multichainsAG N` and `multichainsInHyperplaneAtRank = multichainsAG (r - 2)`.
3. **Affine Gabidulin matroid family `affineGabidulinMatroid r p e` (`𝒜_{r, p^e}`):**
   Constructs `𝒜_{r, p^e}` over Mathlib `GaloisField p e` and `GaloisField p (e * (r - 2))` via
   `seqAbsorb` along linearized-polynomial Gabidulin cuts, proving `Finite`, `IsSimple`, `rank = r`,
   and the exact identity `(hPoly (affineGabidulinMatroid r p e ...)).coeff j = evalA_h r (p ^ e) j`
   for all `j < r`.
4. **Theorem D (Whittle `q`-Lift Multichain Zeta Identity):**
   Constructs the Whittle `q`-lift `whittleQLift F v` of any `𝔽_q`-represented matroid, classifies
   its Type A / Type B flats, proves `Z_{L_q(M)}(m) = ∑_{j=0}^m S_M(m, j; q)`, and proves
   direct-sum multiplicativity `S_{M₁ ⊕ M₂}(m, j; q) = S_{M₁}(m, j; q) * S_{M₂}(m, j; q)`.
5. **Concrete cross-checks:** `𝒜_{4,2}` (`h`-vector `[1, 543, 2187, 637]`) and `𝒢_{4,2}`
   (`h`-vector `[1, 6090, 38372, 17536]`).
-/

open scoped BigOperators Classical
open Polynomial

namespace GeometricLatticeHPoly

/-! ### Part 1: Exact Subspace Counting over Finite Fields -/

section SubspaceCounting

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
private lemma finite_submodule {V : Type*} [AddCommGroup V] [Module F V] [Finite V] :
    Finite (Submodule F V) :=
  Finite.of_injective (fun W : Submodule F V => (W : Set V)) SetLike.coe_injective

omit [Fintype F] in
private lemma card_submodule_finrank_congr {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) (k : ℕ) :
    Nat.card { U : Submodule F V // Module.finrank F U = k } =
    Nat.card { U : Submodule F W // Module.finrank F U = k } := by
  refine Nat.card_congr
    { toFun := fun ⟨U, hU⟩ => ⟨U.map e.toLinearMap, by rw [e.finrank_map_eq, hU]⟩
      invFun := fun ⟨U, hU⟩ => ⟨U.map e.symm.toLinearMap, by rw [e.symm.finrank_map_eq, hU]⟩
      left_inv := fun ⟨U, _⟩ => by
        apply Subtype.ext; ext x
        simp only [Submodule.mem_map, LinearEquiv.coe_coe]
        exact ⟨fun ⟨y, ⟨z, hz, hyz⟩, hxy⟩ => by
          have : z = x := by rw [← hxy, ← hyz, e.symm_apply_apply]
          rwa [← this], fun hx => ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
      right_inv := fun ⟨U, _⟩ => by
        apply Subtype.ext; ext x
        simp only [Submodule.mem_map, LinearEquiv.coe_coe]
        exact ⟨fun ⟨y, ⟨z, hz, hyz⟩, hxy⟩ => by
          have : z = x := by rw [← hxy, ← hyz, e.apply_symm_apply]
          rwa [← this], fun hx => ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩ }

/-- Number of `k`-dimensional subspaces of `Fin N → F` equals `qBinom N k (Fintype.card F)`. -/
theorem card_submodule_finrank_fin (N : ℕ) :
    ∀ k : ℕ, Nat.card { W : Submodule F (Fin N → F) // Module.finrank F W = k } =
      qBinom N k (Fintype.card F) := by
  induction N with
  | zero =>
    intro k
    have hbot : ∀ W : Submodule F (Fin 0 → F), W = ⊥ := fun W => by
      ext x; rw [Subsingleton.elim x 0]; exact ⟨fun _ => rfl, fun _ => W.zero_mem⟩
    cases k with
    | zero =>
      let _ : Unique { W : Submodule F (Fin 0 → F) // Module.finrank F W = 0 } :=
        { default := ⟨⊥, finrank_bot F _⟩
          uniq := fun ⟨W, _⟩ => Subtype.ext (hbot W) }
      exact Nat.card_unique
    | succ k' =>
      have : IsEmpty { W : Submodule F (Fin 0 → F) // Module.finrank F W = k' + 1 } :=
        ⟨fun ⟨W, hW⟩ => by rw [hbot W, finrank_bot] at hW; omega⟩
      simp [qBinom]
  | succ N ih =>
    intro k
    cases k with
    | zero =>
      let _ : Unique { W : Submodule F (Fin (N + 1) → F) // Module.finrank F W = 0 } :=
        { default := ⟨⊥, finrank_bot F _⟩
          uniq := fun ⟨W, hW⟩ => Subtype.ext (Submodule.finrank_eq_zero.1 hW) }
      rw [Nat.card_unique, qBinom_zero_right]
    | succ k' =>
      let W₀ := Fin N → F
      let eProd : (Fin (N + 1) → F) ≃ₗ[F] F × W₀ :=
        { toFun := fun v => (v 0, fun i => v i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun v => by funext i; exact Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [card_submodule_finrank_congr eProd (k' + 1)]
      let e₀ : F × W₀ := (1, 0)
      have he₀_ne : e₀ ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
      let L : Submodule F (F × W₀) := Submodule.span F {e₀}
      have hL_rk : Module.finrank F L = 1 := finrank_span_singleton he₀_ne
      let S := { U : Submodule F (F × W₀) // Module.finrank F U = k' + 1 }
      let S_in := { U : S // e₀ ∈ U.1 }
      let S_out := { U : S // e₀ ∉ U.1 }
      have : Finite (Submodule F (F × W₀)) := finite_submodule
      have : Finite (Submodule F W₀) := finite_submodule
      let _ : Fintype S := Fintype.ofFinite _
      let _ : Fintype S_in := Fintype.ofFinite _
      let _ : Fintype S_out := Fintype.ofFinite _
      have hsplit : Nat.card S = Nat.card S_out + Nat.card S_in := by
        simp only [Nat.card_eq_fintype_card]
        let es : S ≃ S_out ⊕ S_in :=
          { toFun := fun U => if h : e₀ ∈ U.1 then Sum.inr ⟨U, h⟩ else Sum.inl ⟨U, h⟩
            invFun := fun s => match s with | Sum.inl U => U.1 | Sum.inr U => U.1
            left_inv := fun U => by dsimp only; split_ifs <;> rfl
            right_inv := fun s => by
              rcases s with ⟨U, h⟩ | ⟨U, h⟩
              · dsimp only; rw [dif_neg h]
              · dsimp only; rw [dif_pos h] }
        rw [Fintype.card_congr es, Fintype.card_sum]
      -- Case 1: `e₀ ∈ U` bijects with `k'`-dim subspaces of `W₀`
      have hcard_in : Nat.card S_in = qBinom N k' (Fintype.card F) := by
        rw [← ih k']
        let inr : W₀ →ₗ[F] F × W₀ := LinearMap.inr F F W₀
        have hinr_inj : Function.Injective inr := fun _ _ h => congrArg Prod.snd h
        have hmap_rk : ∀ U' : Submodule F W₀, Module.finrank F (U'.map inr) = Module.finrank F U' := by
          intro U'
          have hrg : U'.map inr = LinearMap.range (inr.comp U'.subtype) := by
            ext x; simp [Submodule.mem_map, LinearMap.mem_range]
          rw [hrg]
          exact LinearMap.finrank_range_of_inj (hinr_inj.comp Subtype.val_injective)
        have hdisj : ∀ U' : Submodule F W₀, L ⊓ U'.map inr = ⊥ := by
          intro U'
          rw [eq_bot_iff]
          rintro ⟨a, w⟩ ⟨hL, hM⟩
          change (a, w) ∈ Submodule.span F {e₀} at hL
          rw [Submodule.mem_span_singleton] at hL
          obtain ⟨c, hc⟩ := hL
          rw [SetLike.mem_coe, Submodule.mem_map] at hM
          obtain ⟨u, _, hu⟩ := hM
          have ha : a = 0 := (congrArg Prod.fst hu).symm
          have hw : w = 0 := by
            have := congrArg Prod.snd hc
            simpa [e₀] using this.symm
          exact Prod.ext ha hw
        have hsup_rk : ∀ U' : Submodule F W₀,
            Module.finrank F ↥(L ⊔ U'.map inr) = 1 + Module.finrank F U' := by
          intro U'
          have h := Submodule.finrank_sup_add_finrank_inf_eq L (U'.map inr)
          rw [hdisj U', finrank_bot, add_zero, hL_rk, hmap_rk U'] at h
          exact h
        have hU_eq : ∀ U : Submodule F (F × W₀), e₀ ∈ U →
            L ⊔ (U.comap inr).map inr = U := by
          intro U heU
          apply le_antisymm
          · exact sup_le ((Submodule.span_singleton_le_iff_mem e₀ U).2 heU) (Submodule.map_comap_le _ _)
          · rintro ⟨a, w⟩ haw
            have h1 : (a, (0 : W₀)) ∈ L := by
              rw [Submodule.mem_span_singleton]
              exact ⟨a, by simp [e₀]⟩
            have h2 : (0, w) ∈ U := by
              have hae : a • e₀ ∈ U := U.smul_mem a heU
              have hsub := U.sub_mem haw hae
              simpa [e₀] using hsub
            have h2' : (0, w) ∈ (U.comap inr).map inr :=
              Submodule.mem_map.2 ⟨w, h2, rfl⟩
            have hsum : (a, w) = (a, 0) + (0, w) := by ext <;> simp
            rw [hsum]
            exact Submodule.add_mem_sup h1 h2'
        refine Nat.card_congr
          { toFun := fun ⟨⟨U, hUrk⟩, heU⟩ =>
              ⟨U.comap inr, by
                have h1 := hsup_rk (U.comap inr)
                rw [hU_eq U heU, hUrk] at h1
                dsimp only [W₀] at h1; omega⟩
            invFun := fun ⟨U', hU'rk⟩ =>
              ⟨⟨L ⊔ U'.map inr, by rw [hsup_rk U', hU'rk]; omega⟩,
               Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton e₀))⟩
            left_inv := fun ⟨⟨U, _⟩, heU⟩ => Subtype.ext (Subtype.ext (hU_eq U heU))
            right_inv := fun ⟨U', _⟩ => by
              apply Subtype.ext; ext w
              change ((0 : F), w) ∈ L ⊔ U'.map inr ↔ w ∈ U'
              rw [Submodule.mem_sup]
              constructor
              · rintro ⟨_, hL, _, hM, heq⟩
                change _ ∈ Submodule.span F {e₀} at hL
                rw [Submodule.mem_span_singleton] at hL; obtain ⟨c, rfl⟩ := hL
                rw [Submodule.mem_map] at hM; obtain ⟨u, hu, rfl⟩ := hM
                have hwu : u = w := by have := congrArg Prod.snd heq; simpa [e₀, inr] using this
                rwa [← hwu]
              · intro hw
                exact ⟨0, Submodule.zero_mem L, ((0 : F), w), Submodule.mem_map.2 ⟨w, hw, rfl⟩, by simp⟩ }
      -- Case 2: `e₀ ∉ U` bijects with pairs `(W', φ : W' →ₗ[F] F)`
      have hcard_out : Nat.card S_out = (Fintype.card F) ^ (k' + 1) * qBinom N (k' + 1) (Fintype.card F) := by
        let T := { W' : Submodule F W₀ // Module.finrank F W' = k' + 1 }
        let π : F × W₀ →ₗ[F] W₀ := LinearMap.snd F F W₀
        let fst : F × W₀ →ₗ[F] F := LinearMap.fst F F W₀
        have hπ_inj : ∀ U : S_out, Function.Injective (π.domRestrict U.1.1) := by
          intro ⟨⟨U, _⟩, he₀⟩ u₁ u₂ h
          have hd : u₁.1 - u₂.1 ∈ U := U.sub_mem u₁.2 u₂.2
          have hd2 : (u₁.1 - u₂.1).2 = 0 := by
            change u₁.1.2 - u₂.1.2 = 0; exact sub_eq_zero.2 h
          have hd1 : (u₁.1 - u₂.1).1 = 0 := by
            by_contra hne
            have hmem : (u₁.1 - u₂.1).1⁻¹ • (u₁.1 - u₂.1) ∈ U := U.smul_mem _ hd
            have heq : (u₁.1 - u₂.1).1⁻¹ • (u₁.1 - u₂.1) = e₀ := by
              apply Prod.ext
              · exact inv_mul_cancel₀ hne
              · simp [e₀, hd2]
            exact he₀ (heq ▸ hmem)
          exact Subtype.ext (sub_eq_zero.1 (Prod.ext hd1 hd2))
        let eOut : S_out ≃ Σ W' : T, (W'.1 →ₗ[F] F) :=
          { toFun := fun U =>
              let f := π.domRestrict U.1.1
              have hf := hπ_inj U
              let W' := LinearMap.range f
              have hW'rk : Module.finrank F W' = k' + 1 := by
                rw [LinearMap.finrank_range_of_inj hf, U.1.2]
              let eU : U.1.1 ≃ₗ[F] W' := LinearEquiv.ofInjective f hf
              let φ : W' →ₗ[F] F := fst.comp (U.1.1.subtype.comp eU.symm.toLinearMap)
              ⟨⟨W', hW'rk⟩, φ⟩
            invFun := fun ⟨⟨W', hW'rk⟩, φ⟩ =>
              let g : W' →ₗ[F] F × W₀ := φ.prod W'.subtype
              have hg_inj : Function.Injective g := fun w₁ w₂ h =>
                Subtype.ext (congrArg Prod.snd h)
              have hUrk : Module.finrank F (LinearMap.range g) = k' + 1 := by
                rw [LinearMap.finrank_range_of_inj hg_inj, hW'rk]
              have he₀ : e₀ ∉ LinearMap.range g := by
                rintro ⟨w, hw⟩
                have hw0 : w = 0 := Subtype.ext (congrArg Prod.snd hw)
                have h1 : φ w = 1 := congrArg Prod.fst hw
                rw [hw0, map_zero] at h1
                exact zero_ne_one h1
              ⟨⟨LinearMap.range g, hUrk⟩, he₀⟩
            left_inv := fun U => by
              apply Subtype.ext; apply Subtype.ext
              let f := π.domRestrict U.1.1
              have hf := hπ_inj U
              let W' := LinearMap.range f
              let eU : U.1.1 ≃ₗ[F] W' := LinearEquiv.ofInjective f hf
              let φ : W' →ₗ[F] F := fst.comp (U.1.1.subtype.comp eU.symm.toLinearMap)
              ext ⟨a, w⟩
              simp only [LinearMap.mem_range, LinearMap.prod_apply, Submodule.coe_subtype]
              constructor
              · rintro ⟨x, hx⟩
                let u := eU.symm x
                have hu2 : u.1.2 = x.1 := by
                  have := eU.apply_symm_apply x
                  exact congrArg Subtype.val this
                have hu1 : u.1.1 = φ x := rfl
                have hxeq : (φ x, x.1) = u.1 := Prod.ext hu1.symm hu2.symm
                have hx' : (φ x, x.1) = (a, w) := hx
                rw [← hx', hxeq]
                exact u.2
              · intro haw
                let u : U.1.1 := ⟨(a, w), haw⟩
                refine ⟨eU u, ?_⟩
                have hsym : eU.symm (eU u) = u := eU.symm_apply_apply u
                have h1 : φ (eU u) = a := by
                  dsimp only [φ, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe, fst]
                  rw [hsym]; rfl
                have h2 : (eU u).1 = w := rfl
                exact Prod.ext h1 h2
            right_inv := fun ⟨⟨W', hW'rk⟩, φ⟩ => by
              let g : W' →ₗ[F] F × W₀ := φ.prod W'.subtype
              have hg_inj : Function.Injective g := fun w₁ w₂ h => Subtype.ext (congrArg Prod.snd h)
              let U := LinearMap.range g
              have hW_eq : LinearMap.range (π.domRestrict U) = W' := by
                ext w
                simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, π, LinearMap.snd_apply]
                constructor
                · rintro ⟨⟨⟨a, w'⟩, ⟨x, hx⟩⟩, rfl⟩
                  have : x.1 = w' := congrArg Prod.snd hx
                  exact this ▸ x.2
                · intro hw
                  exact ⟨⟨g ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩, rfl⟩
              have hsig : ∀ {A B : T} {φ₁ : A.1 →ₗ[F] F} {φ₂ : B.1 →ₗ[F] F},
                  A = B → (∀ (x : W₀) (hA : x ∈ A.1) (hB : x ∈ B.1), φ₁ ⟨x, hA⟩ = φ₂ ⟨x, hB⟩) →
                  (⟨A, φ₁⟩ : Σ W' : T, (W'.1 →ₗ[F] F)) = ⟨B, φ₂⟩ := by
                rintro A _ φ₁ φ₂ rfl hφ
                congr 1; ext ⟨x, hx⟩; exact hφ x hx hx
              refine hsig (Subtype.ext hW_eq) (fun x hA hB => ?_)
              dsimp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe, fst]
              let f := π.domRestrict U
              have hf : Function.Injective f := hπ_inj ⟨⟨U, by rw [LinearMap.finrank_range_of_inj hg_inj, hW'rk]⟩, by
                rintro ⟨w, hw⟩
                have hw0 : w = 0 := Subtype.ext (congrArg Prod.snd hw)
                have h1 : φ w = 1 := congrArg Prod.fst hw
                rw [hw0, map_zero] at h1; exact zero_ne_one h1⟩
              let eU : U ≃ₗ[F] LinearMap.range f := LinearEquiv.ofInjective f hf
              let u : U := eU.symm ⟨x, hA⟩
              have hu2 : u.1.2 = x := congrArg Subtype.val (eU.apply_symm_apply ⟨x, hA⟩)
              obtain ⟨w, hw⟩ := u.2
              have hwx : w = ⟨x, hB⟩ := Subtype.ext ((congrArg Prod.snd hw).trans hu2)
              have hu1 : u.1.1 = φ w := (congrArg Prod.fst hw).symm
              change u.1.1 = φ ⟨x, hB⟩
              rw [hu1, hwx] }
        have hfin_lin : ∀ W' : T, Finite (W'.1 →ₗ[F] F) := fun W' =>
          Finite.of_injective (fun φ : W'.1 →ₗ[F] F => (φ : W'.1 → F)) DFunLike.coe_injective
        let _ : Fintype T := Fintype.ofFinite _
        let _ : ∀ W' : T, Fintype (W'.1 →ₗ[F] F) := fun W' => @Fintype.ofFinite _ (hfin_lin W')
        rw [Nat.card_congr eOut, Nat.card_eq_fintype_card, Fintype.card_sigma]
        have hlin_card : ∀ W' : T, Fintype.card (W'.1 →ₗ[F] F) = (Fintype.card F) ^ (k' + 1) := by
          intro W'
          let b := Module.finBasisOfFinrankEq F W'.1 W'.2
          rw [Fintype.card_congr (b.constr F).toEquiv.symm, Fintype.card_fun, Fintype.card_fin]
        simp_rw [hlin_card]
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
            ← Nat.card_eq_fintype_card (α := T), ih (k' + 1)]
      rw [hsplit, hcard_out, hcard_in]
      rfl

/-- Number of `k`-dimensional subspaces of any finite-dimensional `F`-vector space `V` of
dimension `N` equals `qBinom N k (Fintype.card F)`. -/
theorem card_submodule_finrank {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {N : ℕ} (hN : Module.finrank F V = N) (k : ℕ) :
    Nat.card { W : Submodule F V // Module.finrank F W = k } = qBinom N k (Fintype.card F) := by
  let b := Module.finBasisOfFinrankEq F V hN
  rw [card_submodule_finrank_congr b.equivFun k, card_submodule_finrank_fin]

/-- Number of `k`-dimensional subspaces of `V` containing a fixed `j`-dimensional subspace `U₀`
(`j ≤ k`) equals `qBinom (N - j) (k - j) (Fintype.card F)`. -/
theorem card_submodule_finrank_ge {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {N j k : ℕ} (hN : Module.finrank F V = N) (U₀ : Submodule F V)
    (hj : Module.finrank F U₀ = j) (hjk : j ≤ k) :
    Nat.card { U : Submodule F V // U₀ ≤ U ∧ Module.finrank F U = k } =
      qBinom (N - j) (k - j) (Fintype.card F) := by
  have hQ_rk : Module.finrank F (V ⧸ U₀) = N - j := by
    have := Submodule.finrank_quotient_add_finrank U₀; omega
  rw [← card_submodule_finrank (V := V ⧸ U₀) hQ_rk (k - j)]
  have hcomap_rk : ∀ W : Submodule F (V ⧸ U₀),
      Module.finrank F (W.comap U₀.mkQ) = Module.finrank F W + j := by
    intro W
    let f := U₀.mkQ.domRestrict (W.comap U₀.mkQ)
    have hrg : LinearMap.range f = W := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, f]
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact hx
      · intro hy
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U₀ y
        exact ⟨⟨x, hy⟩, rfl⟩
    have hker : Module.finrank F (LinearMap.ker f) = j := by
      let eKer : LinearMap.ker f ≃ₗ[F] U₀ :=
        { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, (Submodule.Quotient.mk_eq_zero U₀).1 hx⟩
          invFun := fun ⟨x, hx⟩ =>
            ⟨⟨x, by change Submodule.Quotient.mk x ∈ W; rw [(Submodule.Quotient.mk_eq_zero U₀).2 hx]; exact W.zero_mem⟩,
             (Submodule.Quotient.mk_eq_zero U₀).2 hx⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [eKer.finrank_eq, hj]
    have hnull := LinearMap.finrank_range_add_finrank_ker f
    rw [hrg, hker] at hnull
    exact hnull.symm
  let iso := Submodule.comapMkQRelIso U₀
  refine Nat.card_congr
    { toFun := fun ⟨U, hle, hUrk⟩ =>
        ⟨iso.symm ⟨U, hle⟩, by
          have h1 := hcomap_rk (iso.symm ⟨U, hle⟩)
          have h2 : (iso.symm ⟨U, hle⟩).comap U₀.mkQ = U := congrArg Subtype.val (iso.apply_symm_apply ⟨U, hle⟩)
          rw [h2, hUrk] at h1; omega⟩
      invFun := fun ⟨W, hWrk⟩ =>
        ⟨(iso W).1, (iso W).2, by
          change Module.finrank F (W.comap U₀.mkQ) = k
          rw [hcomap_rk W, hWrk]; omega⟩
      left_inv := fun ⟨U, hle, _⟩ => by
        apply Subtype.ext; dsimp only; exact congrArg Subtype.val (iso.apply_symm_apply ⟨U, hle⟩)
      right_inv := fun ⟨W, _⟩ => Subtype.ext (iso.symm_apply_apply W) }

end SubspaceCounting

/-! ### Part 2: Truncated Affine Matroid `T_r(AG(N, q))` and Exact `multichainsAG` Bridge -/

section TruncatedAffineMatroid

variable (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- Homogenizing lift `v ↦ (1, v)` from `V` into `F × V`. -/
def affineLift (x : V) : F × V := (1, x)

/-- Translation shear `(c, v) ↦ (c, v - c • v₀)` on `F × V` mapping `(1, v₀) ↦ (1, 0)`. -/
def affineShiftEquiv (v₀ : V) : (F × V) ≃ₗ[F] (F × V) where
  toFun p := (p.1, p.2 - p.1 • v₀)
  invFun p := (p.1, p.2 + p.1 • v₀)
  map_add' p q := by
    ext
    · rfl
    · simp only [Prod.snd_add, Prod.fst_add, add_smul]; abel
  map_smul' a p := by
    ext
    · rfl
    · simp only [Prod.smul_snd, Prod.smul_fst, smul_sub, RingHom.id_apply, smul_eq_mul, mul_smul]
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

omit [AddCommGroup V] [Module F V] in
lemma affineLift_injective : Function.Injective (affineLift F (V := V)) :=
  fun _ _ h => congrArg Prod.snd h

lemma finrank_span_image_affineLift_eq_ncard [Finite V] {I : Set V}
    (hI : LinearIndepOn F (affineLift F) I) :
    Module.finrank F (Submodule.span F (affineLift F '' I)) = I.ncard := by
  have hIfin : I.Finite := Set.toFinite I
  let _ : Fintype I := hIfin.fintype
  have hrg : Set.range (fun x : I => affineLift F x.1) = affineLift F '' I := by
    ext y; simp
  rw [← hrg, finrank_span_eq_card hI, Set.ncard_eq_toFinset_card I hIfin, hIfin.card_toFinset]

/-- The truncated affine matroid `T_r(AG(V, F))` on a finite `F`-vector space `V`, constructed
as a genuine Mathlib `Matroid V`. -/
noncomputable def truncAffineMatroid (V : Type*) [AddCommGroup V] [Module F V] [Finite V]
    (r : ℕ) : Matroid V :=
  (IndepMatroid.ofFinite (E := Set.univ) (hE := Set.finite_univ)
    (Indep := fun I => LinearIndepOn F (affineLift F) I ∧ I.ncard ≤ r)
    (indep_empty := ⟨linearIndepOn_empty F (affineLift F), by simp⟩)
    (indep_subset := fun I J hJ hIJ =>
      ⟨hJ.1.mono hIJ, (Set.ncard_le_ncard hIJ (Set.toFinite J)).trans hJ.2⟩)
    (indep_aug := by
      intro I J hI hJ hlt
      have hex : ∃ e ∈ J, affineLift F e ∉ Submodule.span F (affineLift F '' I) := by
        by_contra h
        push Not at h
        have hsub : Submodule.span F (affineLift F '' J) ≤ Submodule.span F (affineLift F '' I) :=
          Submodule.span_le.2 (by rintro _ ⟨e, heJ, rfl⟩; exact h e heJ)
        have hle := Submodule.finrank_mono hsub
        rw [finrank_span_image_affineLift_eq_ncard F hJ.1,
            finrank_span_image_affineLift_eq_ncard F hI.1] at hle
        omega
      obtain ⟨e, heJ, henot⟩ := hex
      have heI : e ∉ I := fun h => henot (Submodule.subset_span ⟨e, h, rfl⟩)
      refine ⟨e, heJ, heI, hI.1.insert henot, ?_⟩
      rw [Set.ncard_insert_of_notMem heI (Set.toFinite I)]
      omega)
    (subset_ground := fun _ _ => Set.subset_univ _)).matroid

variable {F}

@[simp] lemma truncAffineMatroid_E [Finite V] (r : ℕ) :
    (truncAffineMatroid F V r).E = Set.univ := rfl

instance truncAffineMatroid_finite [Finite V] (r : ℕ) :
    (truncAffineMatroid F V r).Finite := ⟨Set.finite_univ⟩

lemma truncAffineMatroid_indep_iff [Finite V] (r : ℕ) {I : Set V} :
    (truncAffineMatroid F V r).Indep I ↔ LinearIndepOn F (affineLift F) I ∧ I.ncard ≤ r :=
  Iff.rfl

lemma truncAffineMatroid_isSimple [Finite V] {r : ℕ} (hr : 2 ≤ r) :
    IsSimple (truncAffineMatroid F V r) := by
  intro I _ hcard
  have hIfin : I.Finite := Set.toFinite I
  have hnc : I.ncard ≤ 2 := by
    rw [← ENat.natCast_le_natCast, hIfin.cast_ncard_eq]; exact hcard
  refine ⟨?_, by omega⟩
  rw [linearIndepOn_iff]
  intro l hl hsum
  have hsupp : (l.support : Set V) ⊆ I := (Finsupp.mem_supported F l).1 hl
  by_cases hI1 : I.ncard ≤ 1
  · ext x
    by_cases hx : x ∈ l.support
    · have hsup : l.support = {x} := by
        ext y; simp only [Finset.mem_singleton]
        refine ⟨fun hy => ?_, fun h => h ▸ hx⟩
        exact (Set.ncard_le_one_iff hIfin).1 hI1 (hsupp hy) (hsupp hx)
      have hsum1 : l x • affineLift F x = 0 := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum, hsup, Finset.sum_singleton] at hsum
        exact hsum
      have := congrArg Prod.fst hsum1
      simpa [affineLift] using this
    · exact Finsupp.notMem_support_iff.1 hx
  · have hI2 : I.ncard = 2 := by omega
    obtain ⟨a, b, hab, rfl⟩ := (Set.ncard_eq_two).1 hI2
    have hsup_sub : l.support ⊆ {a, b} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hsupp hz
    have hsum2 : l a • affineLift F a + l b • affineLift F b = 0 := by
      have : Finsupp.linearCombination F (affineLift F) l =
          ∑ y ∈ ({a, b} : Finset V), l y • affineLift F y := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        exact Finset.sum_subset hsup_sub (fun y _ hy => by rw [Finsupp.notMem_support_iff.1 hy, zero_smul])
      rw [Finset.sum_pair hab] at this
      rwa [this] at hsum
    have hfst : l a + l b = 0 := by
      have := congrArg Prod.fst hsum2
      simpa [affineLift] using this
    have hsnd : l a • a + l b • b = 0 := by
      have := congrArg Prod.snd hsum2
      simpa [affineLift] using this
    have hlb : l b = -l a := eq_neg_of_add_eq_zero_right hfst
    rw [hlb, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hsnd
    have hba : a - b ≠ 0 := sub_ne_zero.2 hab
    have hla : l a = 0 := (smul_eq_zero.1 hsnd).resolve_right hba
    have hlb0 : l b = 0 := by rw [hlb, hla, neg_zero]
    ext x
    by_cases hx : x ∈ l.support
    · rcases hsupp hx with rfl | rfl
      · exact hla
      · exact hlb0
    · exact Finsupp.notMem_support_iff.1 hx

lemma truncAffineMatroid_rk [Finite V] [Module.Finite F V] (r : ℕ) (X : Set V) :
    rk (truncAffineMatroid F V r) X =
      min r (Module.finrank F (Submodule.span F (affineLift F '' X))) := by
  let M := truncAffineMatroid F V r
  let d := Module.finrank F (Submodule.span F (affineLift F '' X))
  have hle : rk M X ≤ min r d := by
    obtain ⟨I, hI⟩ := M.exists_isBasis X (Set.subset_univ X)
    rw [rk_eq_ncard_of_isBasis M hI]
    have hI' : LinearIndepOn F (affineLift F) I ∧ I.ncard ≤ r := hI.indep
    have hle_d : I.ncard ≤ d := by
      rw [← finrank_span_image_affineLift_eq_ncard F hI'.1]
      exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono hI.subset))
    exact le_min hI'.2 hle_d
  have hge : min r d ≤ rk M X := by
    suffices ∀ k ≤ min r d, ∃ I ⊆ X, M.Indep I ∧ I.ncard = k by
      obtain ⟨I, hIX, hI, hIc⟩ := this (min r d) le_rfl
      calc min r d = I.ncard := hIc.symm
        _ = rk M I := (rk_eq_ncard_of_indep M hI).symm
        _ ≤ rk M X := rk_mono M hIX
    intro k
    induction k with
    | zero => intro _; exact ⟨∅, Set.empty_subset X, M.empty_indep, Set.ncard_empty _⟩
    | succ k' ih =>
      intro hk
      obtain ⟨I, hIX, hI, hIc⟩ := ih (by omega)
      have hI' : LinearIndepOn F (affineLift F) I ∧ I.ncard ≤ r := hI
      have hex : ∃ e ∈ X, affineLift F e ∉ Submodule.span F (affineLift F '' I) := by
        by_contra h
        push Not at h
        have hsub : Submodule.span F (affineLift F '' X) ≤ Submodule.span F (affineLift F '' I) :=
          Submodule.span_le.2 (by rintro _ ⟨e, heX, rfl⟩; exact h e heX)
        have := Submodule.finrank_mono hsub
        rw [finrank_span_image_affineLift_eq_ncard F hI'.1, hIc] at this
        have : k' + 1 ≤ d := hk.trans (min_le_right r d)
        omega
      obtain ⟨e, heX, henot⟩ := hex
      have heI : e ∉ I := fun h => henot (Submodule.subset_span ⟨e, h, rfl⟩)
      have hnc : (insert e I).ncard = k' + 1 := by
        rw [Set.ncard_insert_of_notMem heI (Set.toFinite I), hIc]
      exact ⟨insert e I, Set.insert_subset heX hIX,
        ⟨hI'.1.insert henot, by have : k' + 1 ≤ r := hk.trans (min_le_left r d); omega⟩, hnc⟩
  exact le_antisymm hle hge

/-- Exact shifted-span identity for any nonempty subset `X ⊆ V` with `v₀ ∈ X`. -/
lemma affineShift_span_eq [Module.Finite F V] {X : Set V} {v₀ : V} (hv₀ : v₀ ∈ X) :
    let W := Submodule.span F ((fun v => v - v₀) '' X)
    Submodule.map (affineShiftEquiv F v₀).toLinearMap (Submodule.span F (affineLift F '' X)) =
      (Submodule.span F {((1 : F), (0 : V))}) ⊔ Submodule.map (LinearMap.inr F F V) W ∧
    Module.finrank F (Submodule.span F (affineLift F '' X)) = 1 + Module.finrank F W ∧
    (∀ y : V, affineLift F y ∈ Submodule.span F (affineLift F '' X) ↔ y - v₀ ∈ W) := by
  intro W
  let T := affineShiftEquiv F v₀
  let L : Submodule F (F × V) := Submodule.span F {((1 : F), (0 : V))}
  let inr : V →ₗ[F] F × V := LinearMap.inr F F V
  have hmap : Submodule.map T.toLinearMap (Submodule.span F (affineLift F '' X)) = L ⊔ W.map inr := by
    rw [Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨v, hvX, rfl⟩, rfl⟩
      have h1 : ((1 : F), (0 : V)) ∈ L := Submodule.subset_span (Set.mem_singleton _)
      have h2 : ((0 : F), v - v₀) ∈ W.map inr :=
        Submodule.mem_map.2 ⟨v - v₀, Submodule.subset_span ⟨v, hvX, rfl⟩, rfl⟩
      have heq : T (affineLift F v) = ((1 : F), (0 : V)) + ((0 : F), v - v₀) := by
        ext <;> simp [T, affineShiftEquiv, affineLift]
      change T (affineLift F v) ∈ _
      rw [heq]
      exact Submodule.add_mem_sup h1 h2
    · refine sup_le ?_ ?_
      · rw [Submodule.span_singleton_le_iff_mem]
        have heq : ((1 : F), (0 : V)) = T (affineLift F v₀) := by
          ext <;> simp [T, affineShiftEquiv, affineLift]
        rw [heq]
        exact Submodule.subset_span ⟨affineLift F v₀, ⟨v₀, hv₀, rfl⟩, rfl⟩
      · rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨v, hvX, rfl⟩, rfl⟩
        have hv1 : T (affineLift F v) ∈ Submodule.span F (T.toLinearMap '' (affineLift F '' X)) :=
          Submodule.subset_span ⟨affineLift F v, ⟨v, hvX, rfl⟩, rfl⟩
        have hv0 : T (affineLift F v₀) ∈ Submodule.span F (T.toLinearMap '' (affineLift F '' X)) :=
          Submodule.subset_span ⟨affineLift F v₀, ⟨v₀, hv₀, rfl⟩, rfl⟩
        have heq : inr (v - v₀) = T (affineLift F v) - T (affineLift F v₀) := by
          ext <;> simp [T, affineShiftEquiv, affineLift, inr]
        change inr (v - v₀) ∈ _
        rw [heq]
        exact Submodule.sub_mem _ hv1 hv0
  have hdisj : L ⊓ W.map inr = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨a, w⟩ ⟨hL, hM⟩
    change (a, w) ∈ Submodule.span F {((1 : F), (0 : V))} at hL
    rw [Submodule.mem_span_singleton] at hL
    obtain ⟨c, hc⟩ := hL
    rw [SetLike.mem_coe, Submodule.mem_map] at hM
    obtain ⟨u, _, hu⟩ := hM
    have ha : a = 0 := (congrArg Prod.fst hu).symm
    have hw : w = 0 := by
      have := congrArg Prod.snd hc; simp at this; exact this.symm
    exact Prod.ext ha hw
  have hL_rk : Module.finrank F L = 1 :=
    finrank_span_singleton (fun h => one_ne_zero (congrArg Prod.fst h))
  have hW_rk : Module.finrank F (W.map inr) = Module.finrank F W := by
    have hrg : W.map inr = LinearMap.range (inr.comp W.subtype) := by
      ext x; simp [Submodule.mem_map, LinearMap.mem_range]
    have hinr_inj : Function.Injective inr := fun _ _ h => congrArg Prod.snd h
    rw [hrg]
    exact LinearMap.finrank_range_of_inj (hinr_inj.comp Subtype.val_injective)
  have hfr : Module.finrank F (Submodule.span F (affineLift F '' X)) = 1 + Module.finrank F W := by
    rw [← T.finrank_map_eq, hmap]
    have h := Submodule.finrank_sup_add_finrank_inf_eq L (W.map inr)
    rw [hdisj, finrank_bot, add_zero, hL_rk, hW_rk] at h
    exact h
  refine ⟨hmap, hfr, fun y => ?_⟩
  have hiff : affineLift F y ∈ Submodule.span F (affineLift F '' X) ↔
      T (affineLift F y) ∈ Submodule.map T.toLinearMap (Submodule.span F (affineLift F '' X)) := by
    constructor
    · intro h; exact ⟨affineLift F y, h, rfl⟩
    · rintro ⟨z, hz, hzy⟩; rwa [← T.injective hzy]
  rw [hiff, hmap]
  have hTy : T (affineLift F y) = ((1 : F), y - v₀) := by
    ext <;> simp [T, affineShiftEquiv, affineLift]
  rw [hTy, Submodule.mem_sup]
  constructor
  · rintro ⟨_, hL, _, hM, heq⟩
    change _ ∈ Submodule.span F {((1 : F), (0 : V))} at hL
    rw [Submodule.mem_span_singleton] at hL; obtain ⟨c, rfl⟩ := hL
    rw [Submodule.mem_map] at hM; obtain ⟨u, hu, rfl⟩ := hM
    have h2 : u = y - v₀ := by
      have := congrArg Prod.snd heq; simpa [inr] using this
    rwa [← h2]
  · intro hyW
    exact ⟨((1 : F), (0 : V)), Submodule.subset_span (Set.mem_singleton _),
           ((0 : F), y - v₀), Submodule.mem_map.2 ⟨y - v₀, hyW, rfl⟩, by ext <;> simp⟩

lemma truncAffineMatroid_rank [Finite V] [Module.Finite F V] {r : ℕ}
    (hr : r ≤ Module.finrank F V + 1) :
    rank (truncAffineMatroid F V r) = r := by
  rw [← rk_ground, truncAffineMatroid_E, truncAffineMatroid_rk]
  have h0 : (0 : V) ∈ (Set.univ : Set V) := Set.mem_univ 0
  have hsp := (affineShift_span_eq (F := F) h0).2.1
  have hW : Submodule.span F ((fun v : V => v - 0) '' Set.univ) = ⊤ := by
    rw [eq_top_iff]; intro v _
    exact Submodule.subset_span ⟨v, Set.mem_univ v, sub_zero v⟩
  rw [hW, finrank_top] at hsp
  rw [hsp]
  omega

/-- Exact characterization of flats of `truncAffineMatroid F V r` of rank `d` (`1 ≤ d < r`):
they are precisely the `(d - 1)`-dimensional affine subspaces `{ v | v - v₀ ∈ W }`! -/
theorem truncAffineMatroid_isFlat_rk_iff [Finite V] [Module.Finite F V] {r d : ℕ}
    (hd1 : 1 ≤ d) (hdr : d < r) {X : Set V} :
    ((truncAffineMatroid F V r).IsFlat X ∧ rk (truncAffineMatroid F V r) X = d) ↔
      ∃ (v₀ : V) (W : Submodule F V), Module.finrank F W = d - 1 ∧ X = { v : V | v - v₀ ∈ W } := by
  let M := truncAffineMatroid F V r
  constructor
  · rintro ⟨hXflat, hXrk⟩
    have hXne : X.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, rk_empty] at hXrk; omega
    obtain ⟨v₀, hv₀⟩ := hXne
    let W := Submodule.span F ((fun v => v - v₀) '' X)
    have hsp := affineShift_span_eq (F := F) hv₀
    have hrkX : rk M X = min r (1 + Module.finrank F W) := by
      rw [truncAffineMatroid_rk, hsp.2.1]
    have hWrk : Module.finrank F W = d - 1 := by
      change rk M X = d at hXrk; omega
    refine ⟨v₀, W, hWrk, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hyX; exact Submodule.subset_span ⟨y, hyX, rfl⟩
    · intro hyW
      by_contra hy_not
      have hinc := (isFlat_iff_forall_insert_rk M).1 hXflat |>.2 y ⟨Set.mem_univ y, hy_not⟩
      have hsp_ins : Submodule.span F (affineLift F '' insert y X) =
          Submodule.span F (affineLift F '' X) := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨z, hz, rfl⟩
          rcases hz with hzy | hzX
          · rw [hzy]; exact (hsp.2.2 y).2 hyW
          · exact Submodule.subset_span ⟨z, hzX, rfl⟩
        · exact Submodule.span_mono (Set.image_mono (Set.subset_insert y X))
      have hrk_ins : rk M (insert y X) = rk M X := by
        rw [truncAffineMatroid_rk, truncAffineMatroid_rk, hsp_ins]
      omega
  · rintro ⟨v₀, W, hWrk, rfl⟩
    let X₀ : Set V := { v : V | v - v₀ ∈ W }
    have hv₀ : v₀ ∈ X₀ := by change v₀ - v₀ ∈ W; rw [sub_self]; exact W.zero_mem
    have hW_eq : Submodule.span F ((fun v => v - v₀) '' X₀) = W := by
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨v, hv, rfl⟩; exact hv
      · intro w hw; exact Submodule.subset_span ⟨v₀ + w, by simp [X₀, hw], by simp⟩
    have hsp := affineShift_span_eq (F := F) hv₀
    rw [hW_eq] at hsp
    have hXrk : rk M X₀ = d := by
      rw [truncAffineMatroid_rk, hsp.2.1, hWrk]; omega
    refine ⟨?_, hXrk⟩
    rw [isFlat_iff_forall_insert_rk M]
    refine ⟨Set.subset_univ X₀, fun y ⟨_, hyX⟩ => ?_⟩
    have hW_ins : Submodule.span F ((fun v => v - v₀) '' insert y X₀) =
        Submodule.span F {y - v₀} ⊔ W := by
      rw [Set.image_insert_eq, Submodule.span_insert, hW_eq, sup_comm]
    have hsp_ins := affineShift_span_eq (F := F) (Set.mem_insert_of_mem y hv₀)
    have hdisj : Submodule.span F {y - v₀} ⊓ W = ⊥ := by
      rw [eq_bot_iff]; rintro z ⟨hz1, hzW⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hz1; obtain ⟨c, rfl⟩ := hz1
      by_cases hc : c = 0
      · simp [hc]
      · exfalso; apply hyX
        have := W.smul_mem c⁻¹ hzW
        simpa [hc] using this
    have hne : y - v₀ ≠ 0 := fun h => hyX (by simp [h])
    have hfr_ins : Module.finrank F ↥(Submodule.span F {y - v₀} ⊔ W) = 1 + Module.finrank F W := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {y - v₀}) W
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hne] at h
      exact h
    rw [truncAffineMatroid_rk, hsp_ins.2.1, hW_ins, hfr_ins, hWrk, hXrk]
    omega

/-- Helper: two nonempty affine subspaces `{v | v - v₁ ∈ W₁} = {v | v - v₂ ∈ W₂}` have the same
direction `W₁ = W₂` and `v₁ - v₂ ∈ W₁`. -/
lemma affine_eq_iff {v₁ v₂ : V} {W₁ W₂ : Submodule F V} :
    ({ v : V | v - v₁ ∈ W₁ } : Set V) = { v : V | v - v₂ ∈ W₂ } ↔ W₁ = W₂ ∧ v₁ - v₂ ∈ W₂ := by
  constructor
  · intro heq
    have h12 : v₁ - v₂ ∈ W₂ := by
      have : v₁ ∈ ({ v : V | v - v₁ ∈ W₁ } : Set V) := by simp
      rw [heq] at this; exact this
    have h21 : v₂ - v₁ ∈ W₁ := by
      have : v₂ ∈ ({ v : V | v - v₂ ∈ W₂ } : Set V) := by simp
      rw [← heq] at this; exact this
    refine ⟨le_antisymm ?_ ?_, h12⟩
    · intro w hw
      have hmem : v₁ + w ∈ ({ v : V | v - v₁ ∈ W₁ } : Set V) := by simp [hw]
      rw [heq] at hmem
      have hsub := W₂.sub_mem hmem h12
      have : v₁ + w - v₂ - (v₁ - v₂) = w := by abel
      rwa [this] at hsub
    · intro w hw
      have hmem : v₂ + w ∈ ({ v : V | v - v₂ ∈ W₂ } : Set V) := by simp [hw]
      rw [← heq] at hmem
      have hsub := W₁.sub_mem hmem h21
      have : v₂ + w - v₁ - (v₂ - v₁) = w := by abel
      rwa [this] at hsub
  · rintro ⟨rfl, h12⟩
    ext v; simp only [Set.mem_ofPred_eq]
    constructor
    · intro h; have := W₁.add_mem h h12; rwa [sub_add_sub_cancel] at this
    · intro h; have := W₁.sub_mem h h12; rwa [sub_sub_sub_cancel_right] at this

lemma affine_subset_iff {v₁ v₂ : V} {W₁ W₂ : Submodule F V} :
    ({ v : V | v - v₁ ∈ W₁ } : Set V) ⊆ { v : V | v - v₂ ∈ W₂ } ↔ W₁ ≤ W₂ ∧ v₁ - v₂ ∈ W₂ := by
  constructor
  · intro hsub
    have h12 : v₁ - v₂ ∈ W₂ := hsub (by simp)
    refine ⟨fun w hw => ?_, h12⟩
    have hmem : v₁ + w - v₂ ∈ W₂ := hsub (by simp [hw])
    have := W₂.sub_mem hmem h12
    have heq : v₁ + w - v₂ - (v₁ - v₂) = w := by abel
    rwa [heq] at this
  · rintro ⟨hle, h12⟩ v hv
    have := W₂.add_mem (hle hv) h12
    rwa [sub_add_sub_cancel] at this

/-- Exact multichain count `multichainsAtRank` of `truncAffineMatroid F V r` matches `multichainsAG`! -/
theorem truncAffineMatroid_multichainsAtRank [Fintype F] [Finite V] [Module.Finite F V]
    {N r : ℕ} (hN : Module.finrank F V = N) (hr : 1 ≤ r) :
    ∀ (t d : ℕ), d < r →
      multichainsAtRank (truncAffineMatroid F V r) d t = multichainsAG N d t (Fintype.card F) := by
  let M := truncAffineMatroid F V r
  have : Finite (Submodule F V) := finite_submodule
  have hflat0 : M.IsFlat ∅ := by
    rw [isFlat_iff_forall_insert_rk M]
    refine ⟨Set.empty_subset _, fun e _ => ?_⟩
    rw [rk_empty, truncAffineMatroid_rk, insert_empty_eq, Set.image_singleton,
        finrank_span_singleton (fun h => one_ne_zero (congrArg Prod.fst h))]
    omega
  have hrk0_iff : ∀ F₀ : Flat M, rk M F₀.1 = 0 ↔ F₀.1 = ∅ := by
    intro F₀; constructor
    · intro h0
      by_contra hne
      obtain ⟨v₀, hv₀⟩ := Set.nonempty_iff_ne_empty.2 hne
      have h1 := (affineShift_span_eq (F := F) hv₀).2.1
      rw [truncAffineMatroid_rk, h1] at h0; omega
    · intro h; rw [h, rk_empty]
  -- Count of flats of rank `d' + 1 < r` = `q^(N - d') * qBinom N d' q`
  have hcount_flat : ∀ d' : ℕ, d' + 1 < r →
      Nat.card { F₀ : Flat M // rk M F₀.1 = d' + 1 } =
        (Fintype.card F) ^ (N - d') * qBinom N d' (Fintype.card F) := by
    intro d' hd'
    let T := { W : Submodule F V // Module.finrank F W = d' }
    have hcard_q : ∀ W : T, Nat.card (V ⧸ W.1) = (Fintype.card F) ^ (N - d') := by
      intro ⟨W, hW⟩
      have hQ := Submodule.finrank_quotient_add_finrank W
      rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
          show Module.finrank F (V ⧸ W) = N - d' by omega]
    let eFlat : { F₀ : Flat M // rk M F₀.1 = d' + 1 } ≃ Σ W : T, (V ⧸ W.1) :=
      { toFun := fun ⟨F₀, hF₀⟩ =>
          have hex := (truncAffineMatroid_isFlat_rk_iff (by omega) hd').1 ⟨F₀.2, hF₀⟩
          let v₀ := Classical.choose hex
          let W := Classical.choose (Classical.choose_spec hex)
          have hW := Classical.choose_spec (Classical.choose_spec hex)
          ⟨⟨W, hW.1⟩, Submodule.Quotient.mk v₀⟩
        invFun := fun ⟨⟨W, hW⟩, qv⟩ =>
          let v := Quotient.out qv
          have hfl := (truncAffineMatroid_isFlat_rk_iff (by omega) hd').2 ⟨v, W, hW, rfl⟩
          ⟨⟨{ x : V | x - v ∈ W }, hfl.1⟩, hfl.2⟩
        left_inv := fun ⟨F₀, hF₀⟩ => by
          apply Subtype.ext; apply Flat.ext
          have hex := (truncAffineMatroid_isFlat_rk_iff (by omega) hd').1 ⟨F₀.2, hF₀⟩
          let v₀ := Classical.choose hex
          let W := Classical.choose (Classical.choose_spec hex)
          have hW := Classical.choose_spec (Classical.choose_spec hex)
          have hq : Submodule.Quotient.mk (p := W) (Quotient.out (Submodule.Quotient.mk (p := W) v₀)) =
              Submodule.Quotient.mk v₀ := Quotient.out_eq _
          have hdiff : Quotient.out (Submodule.Quotient.mk (p := W) v₀) - v₀ ∈ W :=
            (Submodule.Quotient.eq W).1 hq
          show ({ x : V | x - Quotient.out (Submodule.Quotient.mk (p := W) v₀) ∈ W } : Set V) = F₀.1
          rw [hW.2]
          exact affine_eq_iff.2 ⟨rfl, hdiff⟩
        right_inv := fun ⟨⟨W, hW⟩, qv⟩ => by
          let v := Quotient.out qv
          have hfl := (truncAffineMatroid_isFlat_rk_iff (by omega) hd').2 ⟨v, W, hW, rfl⟩
          have hex := (truncAffineMatroid_isFlat_rk_iff (by omega) hd').1 hfl
          let v₀ := Classical.choose hex
          let W₀ := Classical.choose (Classical.choose_spec hex)
          have hW₀ := Classical.choose_spec (Classical.choose_spec hex)
          have hpair := affine_eq_iff.1 hW₀.2.symm
          have hW_eq : W₀ = W := hpair.1
          have hsig : ∀ {W₁ W₂ : Submodule F V} {h₁ : Module.finrank F W₁ = d'} {h₂ : Module.finrank F W₂ = d'}
              {q₁ : V ⧸ W₁} {q₂ : V ⧸ W₂},
              W₁ = W₂ → (∀ h : W₁ = W₂, h ▸ q₁ = q₂) →
              (⟨⟨W₁, h₁⟩, q₁⟩ : Σ W : T, V ⧸ W.1) = ⟨⟨W₂, h₂⟩, q₂⟩ := by
            rintro W₁ _ h₁ h₂ q₁ q₂ rfl h; congr 1; exact h rfl
          have hmk_eq : ∀ {W₁ W₂ : Submodule F V} (h : W₁ = W₂) (x : V),
              h ▸ Submodule.Quotient.mk (p := W₁) x = Submodule.Quotient.mk (p := W₂) x := by
            rintro W₁ _ rfl _; rfl
          refine hsig hW_eq (fun h => ?_)
          rw [hmk_eq h v₀, ← Quotient.out_eq qv]
          exact (Submodule.Quotient.eq W).2 hpair.2 }
    let _ : Fintype T := Fintype.ofFinite _
    let _ : ∀ W : T, Fintype (V ⧸ W.1) := fun W =>
      @Fintype.ofFinite _ (Finite.of_surjective _ (Submodule.mkQ_surjective W.1))
    have hq_ft : ∀ W : T, Fintype.card (V ⧸ W.1) = (Fintype.card F) ^ (N - d') := fun W => by
      rw [← Nat.card_eq_fintype_card]; exact hcard_q W
    rw [Nat.card_congr eFlat, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [hq_ft]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
        ← Nat.card_eq_fintype_card (α := T), card_submodule_finrank hN d']
  -- Count of rank-`(d' + 1)` flats containing a fixed rank-`(j + 1)` flat `G` (`j ≤ d'`) = `qBinom (N - j) (d' - j) q`
  have hcount_above : ∀ (j d' : ℕ), j ≤ d' → d' + 1 < r → ∀ (G : Flat M), rk M G.1 = j + 1 →
      Nat.card { F₀ : Flat M // G ≤ F₀ ∧ rk M F₀.1 = d' + 1 } =
        qBinom (N - j) (d' - j) (Fintype.card F) := by
    intro j d' hjd hd' G hGrk
    obtain ⟨v₀, W₀, hW₀rk, hGeq⟩ := (truncAffineMatroid_isFlat_rk_iff (by omega) (by omega)).1 ⟨G.2, hGrk⟩
    simp only [Nat.add_sub_cancel] at hW₀rk
    rw [← card_submodule_finrank_ge hN W₀ hW₀rk hjd]
    refine Nat.card_congr
      { toFun := fun ⟨F₀, hGF, hFrk⟩ =>
          have hex := (truncAffineMatroid_isFlat_rk_iff (by omega) hd').1 ⟨F₀.2, hFrk⟩
          let v₁ := Classical.choose hex
          let W₁ := Classical.choose (Classical.choose_spec hex)
          have hW₁ := Classical.choose_spec (Classical.choose_spec hex)
          have hsub : ({ v : V | v - v₀ ∈ W₀ } : Set V) ⊆ { v : V | v - v₁ ∈ W₁ } := by
            rw [← hGeq, ← hW₁.2]; exact hGF
          ⟨W₁, (affine_subset_iff.1 hsub).1, hW₁.1⟩
        invFun := fun ⟨W₁, hle, hW₁rk⟩ =>
          have hfl := (truncAffineMatroid_isFlat_rk_iff (by omega) hd').2 ⟨v₀, W₁, hW₁rk, rfl⟩
          ⟨⟨{ v : V | v - v₀ ∈ W₁ }, hfl.1⟩,
           by change G.1 ⊆ _; rw [hGeq]; exact affine_subset_iff.2 ⟨hle, by simp⟩,
           hfl.2⟩
        left_inv := fun ⟨F₀, hGF, hFrk⟩ => by
          apply Subtype.ext; apply Flat.ext
          have hex := (truncAffineMatroid_isFlat_rk_iff (by omega) hd').1 ⟨F₀.2, hFrk⟩
          let v₁ := Classical.choose hex
          let W₁ := Classical.choose (Classical.choose_spec hex)
          have hW₁ := Classical.choose_spec (Classical.choose_spec hex)
          have hsub : ({ v : V | v - v₀ ∈ W₀ } : Set V) ⊆ { v : V | v - v₁ ∈ W₁ } := by
            rw [← hGeq, ← hW₁.2]; exact hGF
          show ({ v : V | v - v₀ ∈ W₁ } : Set V) = F₀.1
          rw [hW₁.2]
          exact affine_eq_iff.2 ⟨rfl, (affine_subset_iff.1 hsub).2⟩
        right_inv := fun ⟨W₁, hle, hW₁rk⟩ => by
          apply Subtype.ext
          have hfl := (truncAffineMatroid_isFlat_rk_iff (by omega) hd').2 ⟨v₀, W₁, hW₁rk, rfl⟩
          have hex := (truncAffineMatroid_isFlat_rk_iff (by omega) hd').1 hfl
          have hW₀' := Classical.choose_spec (Classical.choose_spec hex)
          exact (affine_eq_iff.1 hW₀'.2.symm).1 }
  -- Now prove by induction on `t`!
  intro t
  induction t with
  | zero =>
    intro d _
    unfold multichainsAtRank multichainsAG
    simp
  | succ t ih =>
    intro d hd
    cases d with
    | zero =>
      unfold multichainsAtRank multichainsAG
      rw [dif_neg (Nat.succ_ne_zero t)]
      let _ : Unique { c : Fin (t + 1) → Flat M // Monotone c ∧ rk M (c ⟨t + 1 - 1, by omega⟩).1 = 0 } :=
        { default := ⟨fun _ => ⟨∅, hflat0⟩, fun _ _ _ => le_rfl, rk_empty M⟩
          uniq := fun ⟨c, hmono, hlast⟩ => by
            apply Subtype.ext; funext i
            apply Flat.ext
            have hle : (c i).1 ⊆ (c ⟨t + 1 - 1, by omega⟩).1 :=
              hmono (show i ≤ ⟨t + 1 - 1, by omega⟩ by change i.1 ≤ t + 1 - 1; have := i.2; omega)
            rw [(hrk0_iff _).1 hlast] at hle
            exact Set.subset_empty_iff.1 hle }
      exact Nat.card_unique
    | succ d' =>
      cases t with
      | zero =>
        unfold multichainsAtRank multichainsAG
        rw [dif_neg (by omega : 1 ≠ 0)]
        simp only [multichainsAG, ↓reduceIte, one_mul, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, zero_mul, Finset.sum_const_zero, add_zero]
        rw [← hcount_flat d' hd]
        let e1 : { c : Fin 1 → Flat M // Monotone c ∧ rk M (c ⟨0, by omega⟩).1 = d' + 1 } ≃
            { F₀ : Flat M // rk M F₀.1 = d' + 1 } :=
          { toFun := fun c => ⟨c.1 ⟨0, by omega⟩, c.2.2⟩
            invFun := fun ⟨F₀, hF₀⟩ => ⟨fun _ => F₀, fun _ _ _ => le_rfl, hF₀⟩
            left_inv := fun c => Subtype.ext (funext fun i => by
              have : i = ⟨0, by omega⟩ := Subsingleton.elim i _; rw [this])
            right_inv := fun _ => rfl }
        exact Nat.card_congr e1
      | succ t' =>
        unfold multichainsAtRank multichainsAG
        rw [dif_neg (by omega : t' + 2 ≠ 0)]
        let A := { c : Fin (t' + 2) → Flat M // Monotone c ∧ rk M (c ⟨t' + 1, by omega⟩).1 = d' + 1 }
        let P (a : ℕ) := { c : Fin (t' + 1) → Flat M // Monotone c ∧ rk M (c ⟨t', by omega⟩).1 = a }
        let Ext (G : Flat M) := { F₀ : Flat M // G ≤ F₀ ∧ rk M F₀.1 = d' + 1 }
        let _ : Fintype A := Fintype.ofFinite _
        let _ : ∀ a, Fintype (P a) := fun _ => Fintype.ofFinite _
        let _ : ∀ G, Fintype (Ext G) := fun _ => Fintype.ofFinite _
        let eStep : A ≃ Σ a : Fin (d' + 2), Σ c : P a.1, Ext (c.1 ⟨t', by omega⟩) :=
          { toFun := fun c =>
              have hle : rk M (c.1 ⟨t', by omega⟩).1 ≤ d' + 1 :=
                le_trans (rk_mono M (c.2.1 (show (⟨t', by omega⟩ : Fin (t' + 2)) ≤ ⟨t' + 1, by omega⟩ by
                  change t' ≤ t' + 1; omega))) (le_of_eq c.2.2)
              ⟨⟨rk M (c.1 ⟨t', by omega⟩).1, by omega⟩,
               ⟨⟨fun i => c.1 ⟨i.1, by have := i.2; omega⟩, fun _ _ h => c.2.1 h, rfl⟩,
                ⟨c.1 ⟨t' + 1, by omega⟩,
                 c.2.1 (show (⟨t', by omega⟩ : Fin (t' + 2)) ≤ ⟨t' + 1, by omega⟩ by change t' ≤ t' + 1; omega),
                 c.2.2⟩⟩⟩
            invFun := fun ⟨_, ⟨c, F₀⟩⟩ =>
              let f : Fin (t' + 2) → Flat M := fun ⟨i, hi⟩ =>
                if h : i = t' + 1 then F₀.1 else c.1 ⟨i, by omega⟩
              have hf_mono : Monotone f := by
                intro ⟨a, ha⟩ ⟨b, hb⟩ hab
                change a ≤ b at hab; dsimp only [f]
                by_cases hbl : b = t' + 1
                · rw [dif_pos hbl]
                  by_cases hal : a = t' + 1
                  · rw [dif_pos hal]
                  · rw [dif_neg hal]
                    exact le_trans (c.2.1 (show (⟨a, by omega⟩ : Fin (t' + 1)) ≤ ⟨t', by omega⟩ by
                      change a ≤ t'; omega)) F₀.2.1
                · rw [dif_neg (by omega), dif_neg hbl]
                  exact c.2.1 hab
              ⟨f, hf_mono, by simp [f, F₀.2.2]⟩
            left_inv := fun c => by
              apply Subtype.ext; funext ⟨i, hi⟩
              dsimp only
              by_cases h : i = t' + 1
              · rw [dif_pos h]
                exact congrArg c.1 (Fin.ext h.symm)
              · rw [dif_neg h]
            right_inv := fun ⟨⟨a, ha⟩, ⟨⟨c, hmono, hrkc⟩, ⟨F₀, hle, hrkF⟩⟩⟩ => by
              dsimp only at hrkc hle ⊢
              subst hrkc
              have h1 : ∀ {k₁ k₂ : Fin (d' + 2)} {c₁ : P k₁.1} {c₂ : P k₂.1}
                  {e₁ : Ext (c₁.1 ⟨t', by omega⟩)} {e₂ : Ext (c₂.1 ⟨t', by omega⟩)},
                  k₁ = k₂ → c₁.1 = c₂.1 → e₁.1 = e₂.1 →
                  (⟨k₁, ⟨c₁, e₁⟩⟩ : Σ a : Fin (d' + 2), Σ c : P a.1, Ext (c.1 ⟨t', by omega⟩)) =
                  ⟨k₂, ⟨c₂, e₂⟩⟩ := by
                rintro k₁ _ ⟨c₁, hm₁, hr₁⟩ ⟨c₂, hm₂, hr₂⟩ ⟨e₁, he₁, hre₁⟩ ⟨e₂, he₂, hre₂⟩ rfl hc he
                dsimp only at hc he; subst hc; subst he; rfl
              refine h1 (Fin.ext (by dsimp only; rw [dif_neg (by omega)])) ?_ (dif_pos rfl)
              funext ⟨i, hi⟩; dsimp only; rw [dif_neg (by omega)] }
        change Nat.card A = _
        rw [Nat.card_congr eStep, Nat.card_eq_fintype_card, Fintype.card_sigma]
        rw [Fin.sum_univ_succ]
        simp_rw [Fintype.card_sigma]
        have h0_term : (∑ c : P 0, Fintype.card (Ext (c.1 ⟨t', by omega⟩))) =
            multichainsAG N 0 (t' + 1) (Fintype.card F) *
              ((Fintype.card F) ^ (N - d') * qBinom N d' (Fintype.card F)) := by
          have hfiber : ∀ c : P 0, Fintype.card (Ext (c.1 ⟨t', by omega⟩)) =
              (Fintype.card F) ^ (N - d') * qBinom N d' (Fintype.card F) := by
            intro c
            rw [← Nat.card_eq_fintype_card, ← hcount_flat d' hd]
            have hemp : (c.1 ⟨t', by omega⟩).1 = ∅ := (hrk0_iff _).1 c.2.2
            exact Nat.card_congr
              { toFun := fun ⟨F₀, _, hF⟩ => ⟨F₀, hF⟩
                invFun := fun ⟨F₀, hF⟩ => ⟨F₀, by change (c.1 _).1 ⊆ F₀.1; rw [hemp]; exact Set.empty_subset _, hF⟩
                left_inv := fun ⟨_, _, _⟩ => rfl
                right_inv := fun ⟨_, _⟩ => rfl }
          simp_rw [hfiber]
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
          have hih0 := ih 0 (by omega)
          unfold multichainsAtRank at hih0
          rw [dif_neg (by omega : t' + 1 ≠ 0)] at hih0
          have hP0 : Nat.card (P 0) = multichainsAG N 0 (t' + 1) (Fintype.card F) := hih0
          rw [hP0]
        have hpos_term : (∑ j : Fin (d' + 1), ∑ c : P (j.1 + 1), Fintype.card (Ext (c.1 ⟨t', by omega⟩))) =
            ∑ j ∈ Finset.range (d' + 1),
              multichainsAG N (j + 1) (t' + 1) (Fintype.card F) * qBinom (N - j) (d' - j) (Fintype.card F) := by
          rw [Fin.sum_univ_eq_sum_range (fun j => ∑ c : P (j + 1), Fintype.card (Ext (c.1 ⟨t', by omega⟩)))]
          apply Finset.sum_congr rfl
          intro j hj
          have hjd : j ≤ d' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have hfiber : ∀ c : P (j + 1), Fintype.card (Ext (c.1 ⟨t', by omega⟩)) =
              qBinom (N - j) (d' - j) (Fintype.card F) := fun c => by
            rw [← Nat.card_eq_fintype_card]
            exact hcount_above j d' hjd hd (c.1 ⟨t', by omega⟩) c.2.2
          simp_rw [hfiber]
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
          have hihj := ih (j + 1) (by omega)
          unfold multichainsAtRank at hihj
          rw [dif_neg (by omega : t' + 1 ≠ 0)] at hihj
          have hPj : Nat.card (P (j + 1)) = multichainsAG N (j + 1) (t' + 1) (Fintype.card F) := hihj
          rw [hPj]
        change (∑ c : P 0, Fintype.card (Ext (c.1 ⟨t', by omega⟩))) +
            (∑ j : Fin (d' + 1), ∑ c : P (j.1 + 1), Fintype.card (Ext (c.1 ⟨t', by omega⟩))) = _
        rw [h0_term, hpos_term]

/-- Every hyperplane `H` of `truncAffineMatroid F V r` (`2 ≤ r`) has internal multichain counts
matching `multichainsAG (r - 2)`! -/
theorem truncAffineMatroid_multichainsInHyperplaneAtRank [Fintype F] [Finite V] [Module.Finite F V]
    {r : ℕ} (hr : 2 ≤ r) (H : Flat (truncAffineMatroid F V r))
    (hHrk : rk (truncAffineMatroid F V r) H.1 = r - 1) :
    ∀ d < r, ∀ t, 1 ≤ t →
      multichainsInHyperplaneAtRank (truncAffineMatroid F V r) H d t =
        multichainsAG (r - 2) d t (Fintype.card F) := by
  let M := truncAffineMatroid F V r
  obtain ⟨v₀, W, hWrk, hHeq⟩ :=
    (truncAffineMatroid_isFlat_rk_iff (by omega) (by omega : r - 1 < r)).1 ⟨H.2, hHrk⟩
  have hWrk' : Module.finrank F W = r - 2 := by omega
  let M_W := truncAffineMatroid F W r
  have hflat0_V : M.IsFlat ∅ := by
    rw [isFlat_iff_forall_insert_rk M]
    refine ⟨Set.empty_subset _, fun e _ => ?_⟩
    rw [rk_empty, truncAffineMatroid_rk, insert_empty_eq, Set.image_singleton,
        finrank_span_singleton (fun h => one_ne_zero (congrArg Prod.fst h))]; omega
  have hflat0_W : M_W.IsFlat ∅ := by
    rw [isFlat_iff_forall_insert_rk M_W]
    refine ⟨Set.empty_subset _, fun e _ => ?_⟩
    rw [rk_empty, truncAffineMatroid_rk, insert_empty_eq, Set.image_singleton,
        finrank_span_singleton (fun h => one_ne_zero (congrArg Prod.fst h))]; omega
  -- Rank-preserving order isomorphism `{ F₀ : Flat M // F₀ ≤ H } ≃o Flat M_W`
  have hrk_W_lt : ∀ X : Set W, rk M_W X < r := by
    intro X
    by_cases hne : X.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne
      have hsp := (affineShift_span_eq (F := F) hw₀).2.1
      have hle : Module.finrank F (Submodule.span F ((fun w => w - w₀) '' X)) ≤ r - 2 := by
        rw [← hWrk']; exact Submodule.finrank_le _
      rw [truncAffineMatroid_rk, hsp]; omega
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, rk_empty]; omega
  let toW_set (X : Set V) : Set W := { w : W | v₀ + w.1 ∈ X }
  let ofW_set (Y : Set W) : Set V := { v : V | ∃ w ∈ Y, v = v₀ + w.1 }
  have hto_of : ∀ Y : Set W, toW_set (ofW_set Y) = Y := by
    intro Y; ext w; simp only [toW_set, ofW_set, Set.mem_ofPred_eq]
    exact ⟨fun ⟨u, hu, heq⟩ => by have : u = w := Subtype.ext (add_left_cancel heq.symm); rwa [← this],
           fun hw => ⟨w, hw, rfl⟩⟩
  have hof_to : ∀ X : Set V, X ⊆ H.1 → ofW_set (toW_set X) = X := by
    intro X hXH; ext v; simp only [ofW_set, toW_set, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hvX
      have hvH : v - v₀ ∈ W := by rw [hHeq] at hXH; exact hXH hvX
      exact ⟨⟨v - v₀, hvH⟩, by simpa using hvX, by simp⟩
  have hrk_eq : ∀ Y : Set W, rk M (ofW_set Y) = rk M_W Y := by
    intro Y
    by_cases hne : Y.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne
      have hv₀' : v₀ + w₀.1 ∈ ofW_set Y := ⟨w₀, hw₀, rfl⟩
      have hspV := (affineShift_span_eq (F := F) hv₀').2.1
      have hspW := (affineShift_span_eq (F := F) hw₀).2.1
      have hsub_map : Submodule.span F ((fun v => v - (v₀ + w₀.1)) '' ofW_set Y) =
          Submodule.map W.subtype (Submodule.span F ((fun w => w - w₀) '' Y)) := by
        rw [Submodule.map_span]
        congr 1; ext z; simp only [Set.mem_image, ofW_set, Set.mem_ofPred_eq, Submodule.coe_subtype]
        constructor
        · rintro ⟨_, ⟨w, hwY, rfl⟩, rfl⟩
          exact ⟨w - w₀, ⟨w, hwY, rfl⟩, by simp [add_sub_add_left_eq_sub]⟩
        · rintro ⟨_, ⟨w, hwY, rfl⟩, rfl⟩
          exact ⟨v₀ + w.1, ⟨w, hwY, rfl⟩, by simp [add_sub_add_left_eq_sub]⟩
      have hfr_eq : Module.finrank F (Submodule.span F ((fun v => v - (v₀ + w₀.1)) '' ofW_set Y)) =
          Module.finrank F (Submodule.span F ((fun w => w - w₀) '' Y)) := by
        rw [hsub_map]
        have hrg : Submodule.map W.subtype (Submodule.span F ((fun w => w - w₀) '' Y)) =
            LinearMap.range (W.subtype.comp (Submodule.span F ((fun w => w - w₀) '' Y)).subtype) := by
          ext x; simp [Submodule.mem_map, LinearMap.mem_range]
        rw [hrg]
        exact LinearMap.finrank_range_of_inj (Subtype.val_injective.comp Subtype.val_injective)
      rw [truncAffineMatroid_rk, truncAffineMatroid_rk, hspV, hspW, hfr_eq]
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      have : ofW_set ∅ = ∅ := by ext v; simp [ofW_set]
      rw [this, rk_empty, rk_empty]
  have hof_flat : ∀ Y : Set W, M_W.IsFlat Y → M.IsFlat (ofW_set Y) := by
    intro Y hY
    by_cases hne : Y.Nonempty
    · have hYrk_pos : 1 ≤ rk M_W Y := by
        obtain ⟨w₀, hw₀⟩ := hne
        rw [truncAffineMatroid_rk, (affineShift_span_eq (F := F) hw₀).2.1]; omega
      obtain ⟨w₀, U, hUrk, hYeq⟩ := (truncAffineMatroid_isFlat_rk_iff hYrk_pos (hrk_W_lt Y)).1 ⟨hY, rfl⟩
      have hU_rk : Module.finrank F (U.map W.subtype) = Module.finrank F U := by
        have hrg : U.map W.subtype = LinearMap.range (W.subtype.comp U.subtype) := by
          ext x; simp [Submodule.mem_map, LinearMap.mem_range]
        rw [hrg]
        exact LinearMap.finrank_range_of_inj (Subtype.val_injective.comp Subtype.val_injective)
      have hset : ofW_set Y = { v : V | v - (v₀ + w₀.1) ∈ U.map W.subtype } := by
        ext v; simp only [ofW_set, hYeq, Set.mem_ofPred_eq, Submodule.mem_map, Submodule.coe_subtype]
        constructor
        · rintro ⟨w, hwU, rfl⟩
          exact ⟨w - w₀, hwU, by simp [add_sub_add_left_eq_sub]⟩
        · rintro ⟨u, huU, hueq⟩
          refine ⟨w₀ + u, by simpa using huU, ?_⟩
          have : v = (v₀ + w₀.1) + u.1 := eq_add_of_sub_eq' hueq.symm
          rw [this]; simp [add_assoc]
      exact ((truncAffineMatroid_isFlat_rk_iff hYrk_pos (hrk_W_lt Y)).2
        ⟨v₀ + w₀.1, U.map W.subtype, by rw [hU_rk, hUrk], hset⟩).1
    · have hY0 : Y = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
      have : ofW_set Y = ∅ := by rw [hY0]; ext v; simp [ofW_set]
      rw [this]; exact hflat0_V
  have hto_flat : ∀ F₀ : Flat M, F₀ ≤ H → M_W.IsFlat (toW_set F₀.1) := by
    intro F₀ hFH
    rw [isFlat_iff_forall_insert_rk M_W]
    refine ⟨Set.subset_univ _, fun w ⟨_, hw⟩ => ?_⟩
    have hins : ofW_set (insert w (toW_set F₀.1)) = insert (v₀ + w.1) F₀.1 := by
      ext v; simp only [ofW_set, toW_set, Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨u, rfl | hu, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr hu
      · rintro (rfl | hv)
        · exact ⟨w, Or.inl rfl, rfl⟩
        · have hvH : v - v₀ ∈ W := by change F₀.1 ⊆ H.1 at hFH; rw [hHeq] at hFH; exact hFH hv
          exact ⟨⟨v - v₀, hvH⟩, Or.inr (by simpa using hv), by simp⟩
    rw [← hrk_eq, ← hrk_eq, hins, hof_to F₀.1 hFH]
    exact (isFlat_iff_forall_insert_rk M).1 F₀.2 |>.2 (v₀ + w.1) ⟨Set.mem_univ _, hw⟩
  intro d hd t ht
  rw [← truncAffineMatroid_multichainsAtRank hWrk' (by omega) t d hd]
  unfold multichainsInHyperplaneAtRank multichainsAtRank
  rw [dif_neg (by omega : t ≠ 0), dif_neg (by omega : t ≠ 0)]
  refine Nat.card_congr
    { toFun := fun c =>
        ⟨fun i =>
          have hci : c.1 i ≤ H :=
            le_trans (c.2.1 (show i ≤ ⟨t - 1, by omega⟩ by change i.1 ≤ t - 1; have := i.2; omega)) c.2.2.1
          ⟨toW_set (c.1 i).1, hto_flat (c.1 i) hci⟩,
         ⟨fun _ _ h w hw => c.2.1 h hw,
          by dsimp only; rw [← hrk_eq, hof_to _ c.2.2.1]; exact c.2.2.2⟩⟩
      invFun := fun c =>
        ⟨fun i => ⟨ofW_set (c.1 i).1, hof_flat (c.1 i).1 (c.1 i).2⟩,
         ⟨fun _ _ h v ⟨w, hw, hv⟩ => ⟨w, c.2.1 h hw, hv⟩,
          by change ofW_set (c.1 _).1 ⊆ H.1; rw [hHeq]; rintro _ ⟨w, _, rfl⟩; simp [w.2],
          by dsimp only; rw [hrk_eq]; exact c.2.2⟩⟩
      left_inv := fun c => by
        apply Subtype.ext; funext i; apply Flat.ext
        have hci : c.1 i ≤ H :=
          le_trans (c.2.1 (show i ≤ ⟨t - 1, by omega⟩ by change i.1 ≤ t - 1; have := i.2; omega)) c.2.2.1
        exact hof_to (c.1 i).1 hci
      right_inv := fun c => by
        apply Subtype.ext; funext i; apply Flat.ext
        exact hto_of (c.1 i).1 }

end TruncatedAffineMatroid

/-! ### Part 3: Pushforward Embedding & Real Mathlib Affine Gabidulin Matroid `𝒜_{r, p^e}` -/

section AffineGabidulinMatroid

/-- Pushforward of a finite matroid `M : Matroid α` along an injective map `ι : α → β`. -/
noncomputable def embMatroid {α β : Type*} (M : Matroid α) [M.Finite]
    (ι : α → β) (hι : Function.Injective ι) : Matroid β :=
  (IndepMatroid.ofFinite (E := ι '' M.E) (hE := M.ground_finite.image ι)
    (Indep := fun I => ∃ I₀, M.Indep I₀ ∧ I = ι '' I₀)
    (indep_empty := ⟨∅, M.empty_indep, by simp⟩)
    (indep_subset := by
      rintro I J ⟨J₀, hJ₀, rfl⟩ hIJ
      refine ⟨ι ⁻¹' I ∩ J₀, hJ₀.subset Set.inter_subset_right, ?_⟩
      ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hyI
        obtain ⟨x, hxJ₀, rfl⟩ := hIJ hyI
        exact ⟨x, ⟨hyI, hxJ₀⟩, rfl⟩
      · rintro ⟨x, ⟨hxI, _⟩, rfl⟩; exact hxI)
    (indep_aug := by
      rintro I J ⟨I₀, hI₀, rfl⟩ ⟨J₀, hJ₀, rfl⟩ hlt
      rw [Set.ncard_image_of_injective _ hι, Set.ncard_image_of_injective _ hι] at hlt
      obtain ⟨e, heJ₀, heI₀, hins⟩ := indep_aug_of_ncard_lt M hI₀ hJ₀ hlt
      refine ⟨ι e, ⟨e, heJ₀, rfl⟩, fun ⟨x, hxI₀, hx⟩ => heI₀ (hι hx ▸ hxI₀),
        insert e I₀, hins, by rw [Set.image_insert_eq]⟩)
    (subset_ground := by rintro _ ⟨I₀, hI₀, rfl⟩; exact Set.image_mono hI₀.subset_ground)).matroid

variable {α β : Type*}

@[simp] lemma embMatroid_E (M : Matroid α) [M.Finite] (ι : α → β) (hι : Function.Injective ι) :
    (embMatroid M ι hι).E = ι '' M.E := rfl

instance embMatroid_finite (M : Matroid α) [M.Finite] (ι : α → β) (hι : Function.Injective ι) :
    (embMatroid M ι hι).Finite := ⟨M.ground_finite.image ι⟩

lemma embMatroid_isSimple (M : Matroid α) [M.Finite] (ι : α → β) (hι : Function.Injective ι)
    (hsimp : IsSimple M) : IsSimple (embMatroid M ι hι) := by
  intro I hIE hcard
  have hsub : I = ι '' (ι ⁻¹' I ∩ M.E) := by
    ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun hy => let ⟨x, hxE, hxy⟩ := hIE hy; ⟨x, ⟨hxy ▸ hy, hxE⟩, hxy⟩,
           fun ⟨x, ⟨hx, _⟩, hxy⟩ => hxy ▸ hx⟩
  refine ⟨ι ⁻¹' I ∩ M.E, hsimp Set.inter_subset_right ?_, hsub⟩
  have hec : (ι '' (ι ⁻¹' I ∩ M.E)).encard = (ι ⁻¹' I ∩ M.E).encard := hι.injOn.encard_image
  rw [← hec, ← hsub]; exact hcard

lemma embMatroid_rk (M : Matroid α) [M.Finite] (ι : α → β) (hι : Function.Injective ι)
    {X : Set α} (hXE : X ⊆ M.E) :
    rk (embMatroid M ι hι) (ι '' X) = rk M X := by
  let M' := embMatroid M ι hι
  obtain ⟨I, hI⟩ := M.exists_isBasis X hXE
  have hI' : M'.Indep (ι '' I) := ⟨I, hI.indep, rfl⟩
  have hge : rk M X ≤ rk M' (ι '' X) := by
    calc rk M X = I.ncard := rk_eq_ncard_of_isBasis M hI
      _ = (ι '' I).ncard := (Set.ncard_image_of_injective I hι).symm
      _ = rk M' (ι '' I) := (rk_eq_ncard_of_indep M' hI').symm
      _ ≤ rk M' (ι '' X) := rk_mono M' (Set.image_mono hI.subset)
  obtain ⟨J, hJ⟩ := M'.exists_isBasis (ι '' X) (Set.image_mono hXE)
  obtain ⟨J₀, hJ₀, hJeq⟩ := hJ.indep
  have hJ₀X : J₀ ⊆ X := fun x hx => by
    have hxJ : ι x ∈ J := by rw [hJeq]; exact ⟨x, hx, rfl⟩
    obtain ⟨y, hyX, hy⟩ := hJ.subset hxJ
    exact (hι hy) ▸ hyX
  have hle : rk M' (ι '' X) ≤ rk M X := by
    calc rk M' (ι '' X) = J.ncard := rk_eq_ncard_of_isBasis M' hJ
      _ = J₀.ncard := by rw [hJeq, Set.ncard_image_of_injective J₀ hι]
      _ = rk M J₀ := (rk_eq_ncard_of_indep M hJ₀).symm
      _ ≤ rk M X := rk_mono M hJ₀X
  exact le_antisymm hle hge

lemma embMatroid_rank (M : Matroid α) [M.Finite] (ι : α → β) (hι : Function.Injective ι) :
    rank (embMatroid M ι hι) = rank M := by
  rw [← rk_ground, embMatroid_E, embMatroid_rk M ι hι Set.Subset.rfl, rk_ground]

lemma embMatroid_isFlat_iff (M : Matroid α) [M.Finite] (ι : α → β) (hι : Function.Injective ι)
    {X : Set α} (hXE : X ⊆ M.E) :
    (embMatroid M ι hι).IsFlat (ι '' X) ↔ M.IsFlat X := by
  let M' := embMatroid M ι hι
  rw [isFlat_iff_forall_insert_rk M', isFlat_iff_forall_insert_rk M, embMatroid_E,
      and_iff_right (Set.image_mono hXE), and_iff_right hXE]
  constructor
  · intro hall e ⟨heE, heX⟩
    have hnot : ι e ∉ ι '' X := fun ⟨x, hx, hx'⟩ => heX (hι hx' ▸ hx)
    have hinc := hall (ι e) ⟨⟨e, heE, rfl⟩, hnot⟩
    rw [← Set.image_insert_eq, embMatroid_rk M ι hι (Set.insert_subset heE hXE),
        embMatroid_rk M ι hι hXE] at hinc
    exact hinc
  · rintro hall y ⟨⟨e, heE, rfl⟩, hy⟩
    have heX : e ∉ X := fun h => hy ⟨e, h, rfl⟩
    rw [← Set.image_insert_eq, embMatroid_rk M ι hι (Set.insert_subset heE hXE),
        embMatroid_rk M ι hι hXE]
    exact hall e ⟨heE, heX⟩

/-- Order-isomorphism of flat lattices `Flat (embMatroid M ι hι) ≃o Flat M`. -/
noncomputable def embMatroid_flatIso (M : Matroid α) [M.Finite] (ι : α → β)
    (hι : Function.Injective ι) :
    Flat (embMatroid M ι hι) ≃o Flat M :=
  { toFun := fun F =>
      have hpre : F.1 = ι '' (ι ⁻¹' F.1 ∩ M.E) := by
        ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun hy => let ⟨x, hxE, hxy⟩ := F.2.subset_ground hy; ⟨x, ⟨hxy ▸ hy, hxE⟩, hxy⟩,
               fun ⟨x, ⟨hx, _⟩, hxy⟩ => hxy ▸ hx⟩
      ⟨ι ⁻¹' F.1 ∩ M.E, (embMatroid_isFlat_iff M ι hι Set.inter_subset_right).1 (hpre ▸ F.2)⟩
    invFun := fun F => ⟨ι '' F.1, (embMatroid_isFlat_iff M ι hι F.2.subset_ground).2 F.2⟩
    left_inv := fun F => by
      apply Flat.ext; dsimp only
      ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨x, ⟨hx, _⟩, hxy⟩ => hxy ▸ hx,
             fun hy => let ⟨x, hxE, hxy⟩ := F.2.subset_ground hy; ⟨x, ⟨hxy ▸ hy, hxE⟩, hxy⟩⟩
    right_inv := fun F => by
      apply Flat.ext; dsimp only
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨⟨y, hy, hyx⟩, _⟩ => hι hyx ▸ hy,
             fun hx => ⟨⟨x, hx, rfl⟩, F.2.subset_ground hx⟩⟩
    map_rel_iff' := by
      intro F₁ F₂
      change (ι ⁻¹' F₁.1 ∩ M.E ⊆ ι ⁻¹' F₂.1 ∩ M.E) ↔ F₁.1 ⊆ F₂.1
      constructor
      · intro h y hy₁
        obtain ⟨x, hxE, rfl⟩ := F₁.2.subset_ground hy₁
        exact (h ⟨hy₁, hxE⟩).1
      · intro h x ⟨hx₁, hxE⟩; exact ⟨h hx₁, hxE⟩ }

lemma embMatroid_multichainsAtRank (M : Matroid α) [M.Finite] (ι : α → β)
    (hι : Function.Injective ι) (d t : ℕ) :
    multichainsAtRank (embMatroid M ι hι) d t = multichainsAtRank M d t := by
  unfold multichainsAtRank
  by_cases ht : t = 0
  · rw [dif_pos ht, dif_pos ht]
  · rw [dif_neg ht, dif_neg ht]
    let iso := embMatroid_flatIso M ι hι
    have ht_lt : t - 1 < t := Nat.sub_lt (Nat.pos_of_ne_zero ht) Nat.one_pos
    have hrk : ∀ F : Flat (embMatroid M ι hι), rk (embMatroid M ι hι) F.1 = rk M (iso F).1 := by
      intro F
      have h1 : F.1 = ι '' (iso F).1 := congrArg Subtype.val (iso.symm_apply_apply F).symm
      rw [h1, embMatroid_rk M ι hι (iso F).2.subset_ground]
    let e : { c : Fin t → Flat (embMatroid M ι hι) //
          Monotone c ∧ rk (embMatroid M ι hι) (c ⟨t - 1, ht_lt⟩).1 = d } ≃
        { c : Fin t → Flat M // Monotone c ∧ rk M (c ⟨t - 1, ht_lt⟩).1 = d } :=
      { toFun := fun c => ⟨fun i => iso (c.1 i), fun _ _ h => iso.monotone (c.2.1 h),
          by rw [← hrk]; exact c.2.2⟩
        invFun := fun c => ⟨fun i => iso.symm (c.1 i), fun _ _ h => iso.symm.monotone (c.2.1 h),
          by rw [hrk, iso.apply_symm_apply]; exact c.2.2⟩
        left_inv := fun c => Subtype.ext (funext fun i => iso.symm_apply_apply (c.1 i))
        right_inv := fun c => Subtype.ext (funext fun i => iso.apply_symm_apply (c.1 i)) }
    exact Nat.card_congr e

lemma embMatroid_multichainsInHyperplaneAtRank (M : Matroid α) [M.Finite] (ι : α → β)
    (hι : Function.Injective ι) (H : Flat (embMatroid M ι hι)) (d t : ℕ) :
    multichainsInHyperplaneAtRank (embMatroid M ι hι) H d t =
      multichainsInHyperplaneAtRank M (embMatroid_flatIso M ι hι H) d t := by
  unfold multichainsInHyperplaneAtRank
  by_cases ht : t = 0
  · rw [dif_pos ht, dif_pos ht]
  · rw [dif_neg ht, dif_neg ht]
    let iso := embMatroid_flatIso M ι hι
    have ht_lt : t - 1 < t := Nat.sub_lt (Nat.pos_of_ne_zero ht) Nat.one_pos
    have hrk : ∀ F : Flat (embMatroid M ι hι), rk (embMatroid M ι hι) F.1 = rk M (iso F).1 := by
      intro F
      have h1 : F.1 = ι '' (iso F).1 := congrArg Subtype.val (iso.symm_apply_apply F).symm
      rw [h1, embMatroid_rk M ι hι (iso F).2.subset_ground]
    let e : { c : Fin t → Flat (embMatroid M ι hι) //
          Monotone c ∧ c ⟨t - 1, ht_lt⟩ ≤ H ∧ rk (embMatroid M ι hι) (c ⟨t - 1, ht_lt⟩).1 = d } ≃
        { c : Fin t → Flat M //
          Monotone c ∧ c ⟨t - 1, ht_lt⟩ ≤ iso H ∧ rk M (c ⟨t - 1, ht_lt⟩).1 = d } :=
      { toFun := fun c => ⟨fun i => iso (c.1 i), fun _ _ h => iso.monotone (c.2.1 h),
          iso.monotone c.2.2.1, by rw [← hrk]; exact c.2.2.2⟩
        invFun := fun c => ⟨fun i => iso.symm (c.1 i), fun _ _ h => iso.symm.monotone (c.2.1 h),
          by rw [← iso.le_iff_le, iso.apply_symm_apply]; exact c.2.2.1,
          by rw [hrk, iso.apply_symm_apply]; exact c.2.2.2⟩
        left_inv := fun c => Subtype.ext (funext fun i => iso.symm_apply_apply (c.1 i))
        right_inv := fun c => Subtype.ext (funext fun i => iso.apply_symm_apply (c.1 i)) }
    exact Nat.card_congr e

/-- Helper: power of `FiniteField.frobeniusAlgHom F K` evaluates as `x ↦ x ^ (Fintype.card F ^ j)`. -/
lemma frobeniusAlgHom_pow_apply {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (j : ℕ) (x : K) :
    ((FiniteField.frobeniusAlgHom F K) ^ j) x = x ^ (Fintype.card F ^ j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, AlgHom.mul_apply, ih, FiniteField.coe_frobeniusAlgHom, ← pow_mul, ← pow_succ']

/-- Helper: for any nonzero polynomial `P : K[X]`, the number of roots in `K` is `≤ P.natDegree`. -/
lemma card_eval_eq_zero_le_natDegree {K : Type*} [Field K] [Fintype K]
    {P : Polynomial K} (hP : P ≠ 0) :
    Nat.card { x : K // P.eval x = 0 } ≤ P.natDegree := by
  rw [Nat.card_eq_fintype_card]
  let f : { x : K // P.eval x = 0 } → P.roots.toFinset :=
    fun ⟨x, hx⟩ => ⟨x, Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP).2 hx)⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun y : P.roots.toFinset => y.1) h)
  calc Fintype.card { x : K // P.eval x = 0 }
      ≤ Fintype.card P.roots.toFinset := Fintype.card_le_of_injective f hf
    _ = P.roots.toFinset.card := Fintype.card_coe _
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P

/-- Linearized polynomial `∑ j, c j * X^(q^j)` has `natDegree ≤ q^m` when all `j ≤ m`, and
evaluates identically to `0` iff all coefficients vanish (for `q^m < |K|`). -/
lemma coeff_sum_C_mul_X_pow_qpow {K : Type*} [Field K] {q m : ℕ} (hq : 2 ≤ q)
    (a : Fin m → K) (i : Fin m) :
    (∑ j : Fin m, Polynomial.C (a j) * (Polynomial.X : Polynomial K) ^ (q ^ j.1)).coeff (q ^ i.1) =
      a i := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · intro j _ hji
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro heq
    apply hji; apply Fin.ext
    exact (Nat.pow_right_injective hq heq).symm
  · intro h; exact absurd (Finset.mem_univ i) h

lemma natDegree_sum_C_mul_X_pow_qpow_le {K : Type*} [Field K] {q m : ℕ} (hq : 1 ≤ q)
    (a : Fin m → K) :
    (∑ j : Fin m, Polynomial.C (a j) * (Polynomial.X : Polynomial K) ^ (q ^ j.1)).natDegree ≤
      if m = 0 then 0 else q ^ (m - 1) := by
  split_ifs with hm
  · subst hm; simp
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    exact Nat.pow_le_pow_right hq (by have := j.2; omega)

/-- Packaged construction of the real Mathlib **Affine Gabidulin Matroid `𝒜_{r, p^e}`**
(`r ≥ 4`, prime `p`, `e ≥ 1`), together with its finiteness, simplicity, rank `r`, and exact
multichain-count bridge to `evalA_A r (p ^ e)` and `evalA_h r (p ^ e)`! -/
structure AffineGabidulinPack (r p e : ℕ) [Fact p.Prime] (hr : 4 ≤ r) (he : 1 ≤ e) where
  matroid : Matroid (Sum (GaloisField p (e * (r - 2)) × GaloisField p (e * (r - 2)))
                         (GaloisField p (e * (r - 2))))
  finite : matroid.Finite
  simple : IsSimple matroid
  rank_eq : rank matroid = r
  multichain_eq : ∀ t, 1 ≤ t → (multichainCount matroid t : ℤ) = evalA_A r (p ^ e) t

/-- Construct the Affine Gabidulin Matroid `𝒜_{r, p^e}` as a genuine Mathlib `Matroid` and
prove every structural & enumerative property from first principles. -/
noncomputable def buildAffineGabidulin (r p e : ℕ) [Fact p.Prime] (hr : 4 ≤ r) (he : 1 ≤ e) :
    AffineGabidulinPack r p e hr he := by
  let n := r - 2
  have hn2 : 2 ≤ n := by omega
  let F := GaloisField p e
  let K := GaloisField p (e * n)
  letI : Fintype F := Fintype.ofFinite F
  letI : Fintype K := Fintype.ofFinite K
  have he_ne : e ≠ 0 := by omega
  have hen_ne : e * n ≠ 0 := Nat.mul_ne_zero he_ne (by omega)
  have hcardF : Fintype.card F = p ^ e := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card p e he_ne
  have hcardK : Fintype.card K = p ^ (e * n) := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card p (e * n) hen_ne
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hfrF : Module.finrank (ZMod p) F = e := GaloisField.finrank p he_ne
  have hfrK : Module.finrank (ZMod p) K = e * n := GaloisField.finrank p hen_ne
  have hdvd : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) K := by
    rw [hfrF, hfrK]; exact dvd_mul_right e n
  let embFK : F →ₐ[ZMod p] K := Classical.choice (FiniteField.nonempty_algHom_of_finrank_dvd hdvd)
  letI : Algebra F K := embFK.toRingHom.toAlgebra
  haveI : IsScalarTower (ZMod p) F K :=
    IsScalarTower.of_algebraMap_eq fun x => (embFK.commutes x).symm
  have hfrFK : Module.finrank F K = n := by
    have hmul := Module.finrank_mul_finrank (ZMod p) F K
    rw [hfrF, hfrK] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) hmul
  have hfrKK : Module.finrank F (K × K) = 2 * n := by
    rw [Module.finrank_prod, hfrFK]; omega
  -- Base matroid `M_aff = T_r(AG(2n, q))` embedded into `Sum (K × K) K` via `Sum.inl`
  let M_aff : Matroid (K × K) := truncAffineMatroid F (K × K) r
  let M₀ : Matroid (Sum (K × K) K) := embMatroid M_aff Sum.inl Sum.inl_injective
  have hM₀_rk : rank M₀ = r := by
    rw [embMatroid_rank, truncAffineMatroid_rank (by rw [hfrKK]; omega)]
  have hM₀_simp : IsSimple M₀ :=
    embMatroid_isSimple M_aff Sum.inl Sum.inl_injective (truncAffineMatroid_isSimple (by omega))
  -- Linearized Gabidulin `F`-linear maps `linMap α c : K →ₗ[F] K`
  let q := Fintype.card F
  let linMap (α : K) (c : Fin (n - 1) → K) : K →ₗ[F] K :=
    (LinearMap.mulLeft F α).comp ((FiniteField.frobeniusAlgHom F K) ^ (n - 1)).toLinearMap +
    ∑ j : Fin (n - 1), (LinearMap.mulLeft F (c j)).comp ((FiniteField.frobeniusAlgHom F K) ^ j.1).toLinearMap
  have hlinMap_eval : ∀ (α : K) (c : Fin (n - 1) → K) (x : K),
      linMap α c x = α * x ^ (q ^ (n - 1)) + ∑ j : Fin (n - 1), c j * x ^ (q ^ j.1) := by
    intro α c x
    simp only [linMap, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply, frobeniusAlgHom_pow_apply, q]
  -- Affine hyperplane `H_aff(α, c, b) = {(x, linMap α c x + b) | x : K}` in `K × K`
  let H_aff (α : K) (c : Fin (n - 1) → K) (b : K) : Set (K × K) :=
    { p : K × K | p - (0, b) ∈ (linMap α c).graph }
  have hmem_H_aff : ∀ (α : K) (c : Fin (n - 1) → K) (b : K) (x y : K),
      (x, y) ∈ H_aff α c b ↔ y = linMap α c x + b := by
    intro α c b x y
    simp only [H_aff, Set.mem_ofPred_eq, LinearMap.mem_graph_iff, Prod.mk_sub_mk, sub_zero]
    exact ⟨fun h => eq_add_of_sub_eq h, fun h => sub_eq_of_eq_add h⟩
  have hgraph_rk : ∀ (α : K) (c : Fin (n - 1) → K),
      Module.finrank F (linMap α c).graph = n := by
    intro α c
    rw [LinearMap.graph_eq_range_prod,
        LinearMap.finrank_range_of_inj (fun x y h => congrArg Prod.fst h), hfrFK]
  have hH_aff_flat : ∀ (α : K) (c : Fin (n - 1) → K) (b : K),
      M_aff.IsFlat (H_aff α c b) ∧ rk M_aff (H_aff α c b) = r - 1 := by
    intro α c b
    exact (truncAffineMatroid_isFlat_rk_iff (by omega) (by omega : r - 1 < r)).2
      ⟨(0, b), (linMap α c).graph, by rw [hgraph_rk]; omega, rfl⟩
  -- Uniqueness of `(α, c, b)` from `H_aff α c b`!
  have hH_aff_inj : ∀ (α₁ α₂ : K) (c₁ c₂ : Fin (n - 1) → K) (b₁ b₂ : K),
      H_aff α₁ c₁ b₁ = H_aff α₂ c₂ b₂ → α₁ = α₂ ∧ c₁ = c₂ ∧ b₁ = b₂ := by
    intro α₁ α₂ c₁ c₂ b₁ b₂ heq
    have hb : b₁ = b₂ := by
      have h0 : (0, b₁) ∈ H_aff α₁ c₁ b₁ := (hmem_H_aff α₁ c₁ b₁ 0 b₁).2 (by simp [map_zero])
      rw [heq] at h0
      have := (hmem_H_aff α₂ c₂ b₂ 0 b₁).1 h0
      simpa [map_zero] using this
    subst hb
    let a : Fin n → K := fun j =>
      if h : j.1 < n - 1 then c₁ ⟨j.1, h⟩ - c₂ ⟨j.1, h⟩ else α₁ - α₂
    let P : Polynomial K := ∑ j : Fin n, Polynomial.C (a j) * Polynomial.X ^ (q ^ j.1)
    have hP_zero_all : ∀ x : K, P.eval x = 0 := by
      intro x
      have h1 : (x, linMap α₁ c₁ x + b₁) ∈ H_aff α₁ c₁ b₁ := (hmem_H_aff _ _ _ _ _).2 rfl
      rw [heq] at h1
      have hlin : linMap α₁ c₁ x = linMap α₂ c₂ x := add_right_cancel ((hmem_H_aff _ _ _ _ _).1 h1)
      have hsub : linMap α₁ c₁ x - linMap α₂ c₂ x = 0 := sub_eq_zero.2 hlin
      have hPe : P.eval x = linMap α₁ c₁ x - linMap α₂ c₂ x := by
        rw [hlinMap_eval, hlinMap_eval]
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have hn_eq : n = (n - 1) + 1 := by omega
        let eFin : Fin ((n - 1) + 1) ≃ Fin n := finCongr hn_eq.symm
        rw [← Equiv.sum_comp eFin, Fin.sum_univ_castSucc]
        have hlast : a (eFin (Fin.last (n - 1))) = α₁ - α₂ := by
          dsimp only [a, eFin, finCongr]; rw [dif_neg (by simp)]
        have hlast_val : (eFin (Fin.last (n - 1))).1 = n - 1 := rfl
        have hinit : ∀ j : Fin (n - 1), a (eFin j.castSucc) * x ^ q ^ (eFin j.castSucc).1 =
            c₁ j * x ^ q ^ j.1 - c₂ j * x ^ q ^ j.1 := fun j => by
          have hjv : (eFin j.castSucc).1 = j.1 := rfl
          dsimp only [a]; rw [hjv, dif_pos j.2]; ring
        rw [hlast, hlast_val, Finset.sum_congr rfl (fun j _ => hinit j), Finset.sum_sub_distrib]
        ring
      rw [hPe, hsub]
    have hP0 : P = 0 := by
      by_contra hne
      have hle := card_eval_eq_zero_le_natDegree hne
      have hcard_all : Nat.card { x : K // P.eval x = 0 } = Fintype.card K := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_congr
          { toFun := Subtype.val
            invFun := fun x => ⟨x, hP_zero_all x⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hdeg := natDegree_sum_C_mul_X_pow_qpow_le (K := K) (by omega : 1 ≤ q) a
      rw [if_neg (by omega : n ≠ 0)] at hdeg
      have hdeg' : P.natDegree ≤ q ^ (n - 1) := hdeg
      have hK_eq : Fintype.card K = q ^ n := by
        rw [hcardK, show q = p ^ e from hcardF, ← pow_mul]
      have hlt : q ^ (n - 1) < q ^ n := Nat.pow_lt_pow_right hq2 (by omega)
      omega
    have ha0 : ∀ i : Fin n, a i = 0 := fun i => by
      have := coeff_sum_C_mul_X_pow_qpow hq2 a i
      rw [show (∑ j : Fin n, Polynomial.C (a j) * Polynomial.X ^ q ^ j.1) = P from rfl, hP0,
          Polynomial.coeff_zero] at this
      exact this.symm
    have hα : α₁ = α₂ := by
      have h := ha0 ⟨n - 1, by omega⟩
      dsimp only [a] at h; rw [dif_neg (lt_irrefl _)] at h
      exact sub_eq_zero.1 h
    have hc : c₁ = c₂ := by
      funext j
      have h := ha0 ⟨j.1, by have := j.2; omega⟩
      dsimp only [a] at h; rw [dif_pos j.2] at h
      exact sub_eq_zero.1 h
    exact ⟨hα, hc, rfl⟩
  -- Pairwise intersection rank inside a fixed cut `α` is `≤ r - 3`!
  have hinter_rk : ∀ (α : K) (c₁ c₂ : Fin (n - 1) → K) (b₁ b₂ : K),
      H_aff α c₁ b₁ ≠ H_aff α c₂ b₂ → rk M_aff (H_aff α c₁ b₁ ∩ H_aff α c₂ b₂) ≤ r - 3 := by
    intro α c₁ c₂ b₁ b₂ hne
    by_cases hemp : (H_aff α c₁ b₁ ∩ H_aff α c₂ b₂).Nonempty
    · obtain ⟨⟨x₀, y₀⟩, hx₁, hx₂⟩ := hemp
      have hc_ne : c₁ ≠ c₂ := by
        intro hceq; subst hceq
        have hy1 := (hmem_H_aff α c₁ b₁ x₀ y₀).1 hx₁
        have hy2 := (hmem_H_aff α c₁ b₂ x₀ y₀).1 hx₂
        have hb : b₁ = b₂ := add_left_cancel (hy1.symm.trans hy2)
        exact hne (by rw [hb])
      let Δ : K →ₗ[F] K := linMap α c₁ - linMap α c₂
      let Q : Polynomial K :=
        ∑ j : Fin (n - 1), Polynomial.C (c₁ j - c₂ j) * Polynomial.X ^ (q ^ j.1)
      have hQ_eval : ∀ x : K, Q.eval x = Δ x := by
        intro x
        simp only [Δ, LinearMap.sub_apply, hlinMap_eval, Q, Polynomial.eval_finsetSum,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hsub : (∑ j : Fin (n - 1), (c₁ j - c₂ j) * x ^ q ^ j.1) =
            (∑ j : Fin (n - 1), c₁ j * x ^ q ^ j.1) - (∑ j : Fin (n - 1), c₂ j * x ^ q ^ j.1) := by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
        rw [hsub]; ring
      have hQ_ne : Q ≠ 0 := by
        intro hQ0
        apply hc_ne; funext j
        have := coeff_sum_C_mul_X_pow_qpow hq2 (fun j => c₁ j - c₂ j) j
        rw [show (∑ j : Fin (n - 1), Polynomial.C (c₁ j - c₂ j) * Polynomial.X ^ q ^ j.1) = Q from rfl,
            hQ0, Polynomial.coeff_zero] at this
        exact sub_eq_zero.1 this.symm
      have hker_card : Nat.card (LinearMap.ker Δ) ≤ q ^ (n - 2) := by
        have h1 : Nat.card (LinearMap.ker Δ) = Nat.card { x : K // Q.eval x = 0 } :=
          Nat.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨x, by rw [hQ_eval]; exact hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, by change Δ x = 0; rw [← hQ_eval]; exact hx⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have h2 := card_eval_eq_zero_le_natDegree hQ_ne
        have h3 := natDegree_sum_C_mul_X_pow_qpow_le (K := K) (by omega : 1 ≤ q) (fun j => c₁ j - c₂ j)
        rw [if_neg (by omega : n - 1 ≠ 0)] at h3
        have h4 : n - 1 - 1 = n - 2 := by omega
        rw [h4] at h3
        have h3' : Q.natDegree ≤ q ^ (n - 2) := h3
        omega
      have hker_rk : Module.finrank F (LinearMap.ker Δ) ≤ n - 2 := by
        have hpow : Nat.card (LinearMap.ker Δ) = q ^ Module.finrank F (LinearMap.ker Δ) := by
          rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
        rw [hpow] at hker_card
        by_contra hgt
        have hlt : q ^ (n - 2) < q ^ Module.finrank F (LinearMap.ker Δ) :=
          Nat.pow_lt_pow_right hq2 (by omega)
        omega
      -- Every `(x, y) ∈ H₁ ∩ H₂` has `(x - x₀, y - y₀) ∈ (ker Δ).map (id.prod (linMap α c₁))`
      let f1 : K →ₗ[F] K × K := LinearMap.id.prod (linMap α c₁)
      let U : Submodule F (K × K) := (LinearMap.ker Δ).map f1
      have hU_rk : Module.finrank F U ≤ n - 2 := by
        have hrg : U = LinearMap.range (f1.comp (LinearMap.ker Δ).subtype) := by
          ext z; simp [U, Submodule.mem_map, LinearMap.mem_range]
        have hinj : Function.Injective (f1.comp (LinearMap.ker Δ).subtype) :=
          fun _ _ h => Subtype.ext (congrArg Prod.fst h)
        rw [hrg, LinearMap.finrank_range_of_inj hinj]
        exact hker_rk
      have hsub_U : Submodule.span F ((fun p : K × K => p - (x₀, y₀)) '' (H_aff α c₁ b₁ ∩ H_aff α c₂ b₂)) ≤ U := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨x, y⟩, ⟨h1, h2⟩, rfl⟩
        have hy1 := (hmem_H_aff α c₁ b₁ x y).1 h1
        have hy2 := (hmem_H_aff α c₂ b₂ x y).1 h2
        have hy01 := (hmem_H_aff α c₁ b₁ x₀ y₀).1 hx₁
        have hy02 := (hmem_H_aff α c₂ b₂ x₀ y₀).1 hx₂
        have hd1 : y - y₀ = linMap α c₁ (x - x₀) := by rw [map_sub, hy1, hy01]; ring
        have hd2 : y - y₀ = linMap α c₂ (x - x₀) := by rw [map_sub, hy2, hy02]; ring
        have hker_mem : x - x₀ ∈ LinearMap.ker Δ := by
          change linMap α c₁ (x - x₀) - linMap α c₂ (x - x₀) = 0
          rw [← hd1, ← hd2, sub_self]
        exact Submodule.mem_map.2 ⟨x - x₀, hker_mem, Prod.ext rfl hd1.symm⟩
      have hmem_inter : (x₀, y₀) ∈ H_aff α c₁ b₁ ∩ H_aff α c₂ b₂ := ⟨hx₁, hx₂⟩
      have hsp := (affineShift_span_eq (F := F) (V := K × K) hmem_inter).2.1
      have hle_fr := Submodule.finrank_mono hsub_U
      rw [truncAffineMatroid_rk, hsp]
      omega
    · rw [Set.not_nonempty_iff_eq_empty.1 hemp, rk_empty]; omega
  -- Define `L : List (Sum (K × K) K)` and the cuts `ℋ`
  let L : List (Sum (K × K) K) := (Finset.univ : Finset K).toList.map Sum.inr
  let ℋ : Sum (K × K) K → Set (Set (Sum (K × K) K))
    | Sum.inl _ => ∅
    | Sum.inr α => { S | ∃ (c : Fin (n - 1) → K) (b : K), S = Sum.inl '' H_aff α c b }
  have hdata : SeqAbsorbData M₀ L ℋ :=
    { rank_ge_three := by rw [hM₀_rk]; omega
      nodup := (Finset.nodup_toList _).map Sum.inr_injective
      disjoint_ground := by
        intro x hxL hxE
        obtain ⟨α, _, rfl⟩ := List.mem_map.1 hxL
        obtain ⟨p, _, hp⟩ := hxE
        cases hp
      cuts := by
        intro x hxL
        obtain ⟨α, _, rfl⟩ := List.mem_map.1 hxL
        exact
          { mem_isFlat := by
              rintro _ ⟨c, b, rfl⟩
              exact (embMatroid_isFlat_iff M_aff Sum.inl Sum.inl_injective (Set.subset_univ _)).2
                (hH_aff_flat α c b).1
            mem_rk := by
              rintro _ ⟨c, b, rfl⟩
              rw [embMatroid_rk M_aff Sum.inl Sum.inl_injective (Set.subset_univ _), hM₀_rk]
              exact (hH_aff_flat α c b).2
            inter_rk := by
              rintro _ ⟨c₁, b₁, rfl⟩ _ ⟨c₂, b₂, rfl⟩ hne
              rw [← Set.image_inter Sum.inl_injective,
                  embMatroid_rk M_aff Sum.inl Sum.inl_injective (Set.subset_univ _), hM₀_rk]
              exact hinter_rk α c₁ c₂ b₁ b₂ (fun h => hne (by rw [h])) }
      cuts_disjoint := by
        intro x hxL y hyL hne
        obtain ⟨α₁, _, rfl⟩ := List.mem_map.1 hxL
        obtain ⟨α₂, _, rfl⟩ := List.mem_map.1 hyL
        rw [Set.disjoint_left]
        rintro _ ⟨c₁, b₁, rfl⟩ ⟨c₂, b₂, heq⟩
        have haff : H_aff α₁ c₁ b₁ = H_aff α₂ c₂ b₂ := Set.image_injective.2 Sum.inl_injective heq
        exact hne (congrArg Sum.inr (hH_aff_inj α₁ α₂ c₁ c₂ b₁ b₂ haff).1) }
  -- Count `L.length = (p^e)^n` and `h_abs = (p^e)^(n * (n + 1))`
  have hL_len : L.length = (p ^ e) ^ n := by
    rw [List.length_map, Finset.length_toList, Finset.card_univ, hcardK, pow_mul]
  have hcard_abs : Nat.card { H : Flat M₀ // ∃ x ∈ L, H.1 ∈ ℋ x } = (p ^ e) ^ (n * (n + 1)) := by
    let eAbs : { H : Flat M₀ // ∃ x ∈ L, H.1 ∈ ℋ x } ≃ K × (Fin (n - 1) → K) × K :=
      { toFun := fun ⟨H, hH⟩ =>
          have hex : ∃ (α : K) (c : Fin (n - 1) → K) (b : K), H.1 = Sum.inl '' H_aff α c b := by
            obtain ⟨x, hxL, hxH⟩ := hH
            obtain ⟨α, _, rfl⟩ := List.mem_map.1 hxL
            obtain ⟨c, b, hcb⟩ := hxH
            exact ⟨α, c, b, hcb⟩
          let α := Classical.choose hex
          let c := Classical.choose (Classical.choose_spec hex)
          let b := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
          (α, c, b)
        invFun := fun (α, c, b) =>
          ⟨⟨Sum.inl '' H_aff α c b,
            (embMatroid_isFlat_iff M_aff Sum.inl Sum.inl_injective (Set.subset_univ _)).2 (hH_aff_flat α c b).1⟩,
           ⟨Sum.inr α, List.mem_map.2 ⟨α, Finset.mem_toList.2 (Finset.mem_univ α), rfl⟩, ⟨c, b, rfl⟩⟩⟩
        left_inv := fun ⟨H, hH⟩ => by
          apply Subtype.ext; apply Flat.ext
          have hex : ∃ (α : K) (c : Fin (n - 1) → K) (b : K), H.1 = Sum.inl '' H_aff α c b := by
            obtain ⟨x, hxL, hxH⟩ := hH
            obtain ⟨α, _, rfl⟩ := List.mem_map.1 hxL
            obtain ⟨c, b, hcb⟩ := hxH
            exact ⟨α, c, b, hcb⟩
          exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))).symm
        right_inv := fun (α, c, b) => by
          dsimp only
          have hex : ∃ (α' : K) (c' : Fin (n - 1) → K) (b' : K),
              (Sum.inl '' H_aff α c b : Set (K × K ⊕ K)) = Sum.inl '' H_aff α' c' b' := ⟨α, c, b, rfl⟩
          have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
          have haff := Set.image_injective.2 Sum.inl_injective hspec
          obtain ⟨h1, h2, h3⟩ := hH_aff_inj α _ c _ b _ haff
          exact Prod.ext h1.symm (Prod.ext h2.symm h3.symm) }
    rw [Nat.card_congr eAbs, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fin, hcardK]
    calc p ^ (e * n) * ((p ^ (e * n)) ^ (n - 1) * p ^ (e * n))
        = p ^ (e * n) * (p ^ (e * n * (n - 1)) * p ^ (e * n)) := by rw [← pow_mul]
      _ = p ^ (e * n + (e * n * (n - 1) + e * n)) := by rw [← pow_add, ← pow_add]
      _ = p ^ (e * (n * (n + 1))) := by
          congr 1
          have h1 : n + (n * (n - 1) + n) = n * (n + 1) := by
            calc n + (n * (n - 1) + n) = n * (n - 1 + 2) := by ring
              _ = n * (n + 1) := by congr 1; omega
          calc e * n + (e * n * (n - 1) + e * n) = e * (n + (n * (n - 1) + n)) := by ring
            _ = e * (n * (n + 1)) := by rw [h1]
      _ = (p ^ e) ^ (n * (n + 1)) := by rw [pow_mul]
  -- Hyperplane homogeneity `NH d u = multichainsAG n d u (p ^ e)`
  have hNH : ∀ H : Flat M₀, rk M₀ H.1 = rank M₀ - 1 → ∀ d < rank M₀, ∀ t, 1 ≤ t →
      multichainsInHyperplaneAtRank M₀ H d t = multichainsAG n d t (p ^ e) := by
    intro H hHrk d hd t ht
    rw [embMatroid_multichainsInHyperplaneAtRank M_aff Sum.inl Sum.inl_injective H d t]
    let iso := embMatroid_flatIso M_aff (@Sum.inl (K × K) K) Sum.inl_injective
    have h1 : H.1 = Sum.inl '' (iso H).1 := congrArg Subtype.val (iso.symm_apply_apply H).symm
    have hH'rk : rk M_aff (iso H).1 = r - 1 := by
      rw [← embMatroid_rk M_aff Sum.inl Sum.inl_injective (iso H).2.subset_ground, ← h1, hHrk, hM₀_rk]
    rw [hM₀_rk] at hd
    rw [truncAffineMatroid_multichainsInHyperplaneAtRank (by omega) (iso H) hH'rk d hd t ht, hcardF]
  have hN0 : ∀ d < r, ∀ t, multichainsAtRank M₀ d t = multichainsAG (2 * n) d t (p ^ e) := by
    intro d hd t
    rw [embMatroid_multichainsAtRank M_aff Sum.inl Sum.inl_injective d t,
        truncAffineMatroid_multichainsAtRank hfrKK (by omega) t d hd, hcardF]
  exact
    { matroid := seqAbsorb M₀ L ℋ hdata
      finite := seqAbsorb_finite M₀ L ℋ hdata
      simple := seqAbsorb_isSimple M₀ L ℋ hdata hM₀_simp
      rank_eq := by rw [seqAbsorb_rank, hM₀_rk]
      multichain_eq := fun t ht => by
        have hhom := seqAbsorb_multichainCount_hom M₀ L ℋ hdata
          (fun d u => multichainsAG n d u (p ^ e)) ((p ^ e) ^ (n * (n + 1))) hNH hcard_abs ht
        dsimp only at hhom
        rw [hhom, hM₀_rk, hL_len]
        unfold evalA_A
        dsimp only
        have hsum_eq : (∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
            (multichainsAtRank M₀ d t : ℤ) * (Nat.choose ((p ^ e) ^ n) s : ℤ) * (t : ℤ) ^ s) =
            ∑ d ∈ Finset.range (r - 1), ∑ s ∈ Finset.range (r - d),
            (multichainsAG (2 * n) d t (p ^ e) : ℤ) * (Nat.choose ((p ^ e) ^ n) s : ℤ) * (t : ℤ) ^ s := by
          apply Finset.sum_congr rfl; intro d hd
          apply Finset.sum_congr rfl; intro s _
          rw [hN0 d (by have := Finset.mem_range.1 hd; omega) t]
        rw [hsum_eq, hN0 (r - 1) (by omega) t] }

/-- The genuine Mathlib `Matroid` for the affine Gabidulin family `𝒜_{r, p^e}` (`r ≥ 4`, `p` prime, `e ≥ 1`). -/
noncomputable def affineGabidulinMatroid (r p e : ℕ) [Fact p.Prime] (hr : 4 ≤ r) (he : 1 ≤ e) :
    Matroid (Sum (GaloisField p (e * (r - 2)) × GaloisField p (e * (r - 2)))
                 (GaloisField p (e * (r - 2)))) :=
  (buildAffineGabidulin r p e hr he).matroid

instance affineGabidulinMatroid_finite (r p e : ℕ) [Fact p.Prime] (hr : 4 ≤ r) (he : 1 ≤ e) :
    (affineGabidulinMatroid r p e hr he).Finite :=
  (buildAffineGabidulin r p e hr he).finite

lemma affineGabidulinMatroid_isSimple (r p e : ℕ) [Fact p.Prime] (hr : 4 ≤ r) (he : 1 ≤ e) :
    IsSimple (affineGabidulinMatroid r p e hr he) :=
  (buildAffineGabidulin r p e hr he).simple

lemma affineGabidulinMatroid_rank (r p e : ℕ) [Fact p.Prime] (hr : 4 ≤ r) (he : 1 ≤ e) :
    rank (affineGabidulinMatroid r p e hr he) = r :=
  (buildAffineGabidulin r p e hr he).rank_eq

/-- Exact proper-chain count bridge for `affineGabidulinMatroid`. -/
theorem affineGabidulinMatroid_properChainCount (r p e : ℕ) [Fact p.Prime]
    (hr : 4 ≤ r) (he : 1 ≤ e) (k : ℕ) :
    (properChainCount (affineGabidulinMatroid r p e hr he) k : ℤ) = evalA_c r (p ^ e) k := by
  let M := affineGabidulinMatroid r p e hr he
  have hM_rk : rank M = r := affineGabidulinMatroid_rank r p e hr he
  rw [properChainCount_eq_alternating_multichainCount M (by omega) k]
  unfold evalA_c
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t = 0
  · subst ht
    rw [evalA_A_zero (by omega)]
    have h0 : multichainCount M 0 = 1 := by
      unfold multichainCount
      let _ : Unique (ProperMultichain M 0) :=
        { default := ⟨Fin.elim0, fun i => i.elim0⟩
          uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun i => i.elim0) }
      exact Nat.card_unique
    rw [h0, Nat.cast_one]
  · change (-1 : ℤ) ^ (k - t) * (Nat.choose k t : ℤ) *
        (multichainCount (buildAffineGabidulin r p e hr he).matroid t : ℤ) = _
    rw [(buildAffineGabidulin r p e hr he).multichain_eq t (by omega)]

/-- **Exact `h`-Polynomial Bridge for `𝒜_{r, p^e}`:**
For EVERY rank `r ≥ 4`, prime `p`, `e ≥ 1`, and every `j < r`, the `j`-th coefficient of the
genuine Mathlib matroid order-complex `h`-polynomial `hPoly (affineGabidulinMatroid r p e hr he)`
equals the computable evaluator `evalA_h r (p ^ e) j`! -/
theorem affineGabidulinMatroid_hPoly_coeff (r p e : ℕ) [Fact p.Prime]
    (hr : 4 ≤ r) (he : 1 ≤ e) {j : ℕ} (hj : j < r) :
    (hPoly (affineGabidulinMatroid r p e hr he)).coeff j = evalA_h r (p ^ e) j := by
  let M := affineGabidulinMatroid r p e hr he
  have hM_rk : rank M = r := affineGabidulinMatroid_rank r p e hr he
  rw [hPoly_coeff, if_pos (by rw [hM_rk]; exact hj)]
  unfold hCoeff evalA_h
  rw [hM_rk]
  apply Finset.sum_congr rfl
  intro k _
  rw [affineGabidulinMatroid_properChainCount r p e hr he k]

/-- If `evalA_h r (p ^ e) (r - 1) ≠ 0`, then `(hPoly (affineGabidulinMatroid r p e hr he)).natDegree = r - 1`. -/
lemma affineGabidulinMatroid_hPoly_natDegree (r p e : ℕ) [Fact p.Prime]
    (hr : 4 ≤ r) (he : 1 ≤ e) (hne : evalA_h r (p ^ e) (r - 1) ≠ 0) :
    (hPoly (affineGabidulinMatroid r p e hr he)).natDegree = r - 1 := by
  let M := affineGabidulinMatroid r p e hr he
  have hle : (hPoly M).natDegree ≤ r - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hPoly_coeff, if_neg (by rw [affineGabidulinMatroid_rank r p e hr he]; omega)]
  have hge : r - 1 ≤ (hPoly M).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by
      rw [affineGabidulinMatroid_hPoly_coeff r p e hr he (by omega)]; exact hne)
  exact le_antisymm hle hge

end AffineGabidulinMatroid

/-! ### Part 4: Theorem D — Whittle `q`-Lift Multichain Zeta Identity & Direct-Sum Multiplicativity -/

section WhittleQLift

variable {F : Type*} [Field F]

/-- The linear matroid represented by a family of vectors `v : E → V` over a field `F`. -/
noncomputable def linearMatroid {E V : Type*} [Finite E] [AddCommGroup V] [Module F V]
    (v : E → V) : Matroid E :=
  (IndepMatroid.ofFinite (E := Set.univ) (hE := Set.finite_univ)
    (Indep := fun I => LinearIndepOn F v I)
    (indep_empty := linearIndepOn_empty F v)
    (indep_subset := fun _ _ hJ hIJ => hJ.mono hIJ)
    (indep_aug := by
      intro I J hI hJ hlt
      have hfin_I : I.Finite := Set.toFinite I
      have hfin_J : J.Finite := Set.toFinite J
      let _ : Fintype I := hfin_I.fintype
      let _ : Fintype J := hfin_J.fintype
      have hfrI : Module.finrank F (Submodule.span F (v '' I)) = I.ncard := by
        have hrg : Set.range (fun x : I => v x.1) = v '' I := by ext y; simp
        rw [← hrg, finrank_span_eq_card hI, Set.ncard_eq_toFinset_card I hfin_I, hfin_I.card_toFinset]
      have hfrJ : Module.finrank F (Submodule.span F (v '' J)) = J.ncard := by
        have hrg : Set.range (fun x : J => v x.1) = v '' J := by ext y; simp
        rw [← hrg, finrank_span_eq_card hJ, Set.ncard_eq_toFinset_card J hfin_J, hfin_J.card_toFinset]
      have hex : ∃ e ∈ J, v e ∉ Submodule.span F (v '' I) := by
        by_contra h; push Not at h
        have hsub : Submodule.span F (v '' J) ≤ Submodule.span F (v '' I) :=
          Submodule.span_le.2 (by rintro _ ⟨e, heJ, rfl⟩; exact h e heJ)
        have : Module.Finite F (Submodule.span F (v '' I)) :=
          Module.Finite.span_of_finite F (hfin_I.image v)
        have := Submodule.finrank_mono hsub; omega
      obtain ⟨e, heJ, henot⟩ := hex
      exact ⟨e, heJ, fun h => henot (Submodule.subset_span ⟨e, h, rfl⟩), hI.insert henot⟩)
    (subset_ground := fun _ _ => Set.subset_univ _)).matroid

instance linearMatroid_finite {E V : Type*} [Finite E] [AddCommGroup V] [Module F V]
    (v : E → V) : (linearMatroid (F := F) v).Finite := ⟨Set.finite_univ⟩

lemma linearMatroid_rk {E V : Type*} [Finite E] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (v : E → V) (X : Set E) :
    rk (linearMatroid (F := F) v) X = Module.finrank F (Submodule.span F (v '' X)) := by
  let M := linearMatroid (F := F) v
  let d := Module.finrank F (Submodule.span F (v '' X))
  have hfr : ∀ I : Set E, LinearIndepOn F v I →
      Module.finrank F (Submodule.span F (v '' I)) = I.ncard := by
    intro I hI
    have hIfin : I.Finite := Set.toFinite I
    let _ : Fintype I := hIfin.fintype
    have hrg : Set.range (fun x : I => v x.1) = v '' I := by ext y; simp
    rw [← hrg, finrank_span_eq_card hI, Set.ncard_eq_toFinset_card I hIfin, hIfin.card_toFinset]
  have hle : rk M X ≤ d := by
    obtain ⟨I, hI⟩ := M.exists_isBasis X (Set.subset_univ X)
    rw [rk_eq_ncard_of_isBasis M hI, ← hfr I hI.indep]
    exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono hI.subset))
  have hge : d ≤ rk M X := by
    suffices ∀ k ≤ d, ∃ I ⊆ X, M.Indep I ∧ I.ncard = k by
      obtain ⟨I, hIX, hI, hIc⟩ := this d le_rfl
      calc d = I.ncard := hIc.symm
        _ = rk M I := (rk_eq_ncard_of_indep M hI).symm
        _ ≤ rk M X := rk_mono M hIX
    intro k; induction k with
    | zero => intro _; exact ⟨∅, Set.empty_subset X, M.empty_indep, Set.ncard_empty _⟩
    | succ k' ih =>
      intro hk
      obtain ⟨I, hIX, hI, hIc⟩ := ih (by omega)
      have hex : ∃ e ∈ X, v e ∉ Submodule.span F (v '' I) := by
        by_contra h; push Not at h
        have hsub : Submodule.span F (v '' X) ≤ Submodule.span F (v '' I) :=
          Submodule.span_le.2 (by rintro _ ⟨e, heX, rfl⟩; exact h e heX)
        have := Submodule.finrank_mono hsub; rw [hfr I hI, hIc] at this; omega
      obtain ⟨e, heX, henot⟩ := hex
      have heI : e ∉ I := fun h => henot (Submodule.subset_span ⟨e, h, rfl⟩)
      exact ⟨insert e I, Set.insert_subset heX hIX, hI.insert henot,
        by rw [Set.ncard_insert_of_notMem heI (Set.toFinite I), hIc]⟩
  exact le_antisymm hle hge

lemma linearMatroid_isFlat_iff {E V : Type*} [Finite E] [AddCommGroup V] [Module F V]
    [Module.Finite F V] (v : E → V) {X : Set E} :
    (linearMatroid (F := F) v).IsFlat X ↔ ∀ e : E, v e ∈ Submodule.span F (v '' X) → e ∈ X := by
  let M := linearMatroid (F := F) v
  have hE : M.E = Set.univ := rfl
  rw [isFlat_iff_forall_insert_rk M, hE, and_iff_right (Set.subset_univ X)]
  constructor
  · intro hall e he
    by_contra heX
    have hinc := hall e ⟨Set.mem_univ e, heX⟩
    have hsp : Submodule.span F (v '' insert e X) = Submodule.span F (v '' X) := by
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨x, rfl | hx, rfl⟩
        · exact he
        · exact Submodule.subset_span ⟨x, hx, rfl⟩
      · exact Submodule.span_mono (Set.image_mono (Set.subset_insert e X))
    rw [linearMatroid_rk, linearMatroid_rk, hsp] at hinc; omega
  · intro hcl e ⟨_, heX⟩
    have henot : v e ∉ Submodule.span F (v '' X) := fun h => heX (hcl e h)
    have hne : v e ≠ 0 := fun h => henot (h ▸ Submodule.zero_mem _)
    have hdisj : Submodule.span F {v e} ⊓ Submodule.span F (v '' X) = ⊥ := by
      rw [eq_bot_iff]; rintro z ⟨hz1, hz2⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hz1; obtain ⟨c, rfl⟩ := hz1
      by_cases hc : c = 0
      · simp [hc]
      · exfalso; apply henot
        have := (Submodule.span F (v '' X)).smul_mem c⁻¹ hz2
        simpa [hc] using this
    have hsup : Submodule.span F (v '' insert e X) =
        Submodule.span F {v e} ⊔ Submodule.span F (v '' X) := by
      rw [Set.image_insert_eq, Submodule.span_insert, sup_comm]
    rw [linearMatroid_rk, linearMatroid_rk, hsup]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {v e}) (Submodule.span F (v '' X))
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hne] at h
    omega

/-- Vector representation of the Whittle `q`-lift `L_q(M)` on `Option (F × E)` into `F × V`:
`none ↦ (1, 0)` (apex `e₀`) and `some (λ, e) ↦ (λ, v e)`. -/
def whittleVec {E V : Type*} [AddCommGroup V] (v : E → V) : Option (F × E) → F × V
  | none => (1, 0)
  | some (c, e) => (c, v e)

/-- The Whittle `q`-lift `L_q(M)` as a genuine Mathlib `Matroid (Option (F × E))`. -/
noncomputable def whittleQLift {E V : Type*} [Finite F] [Finite E] [AddCommGroup V] [Module F V]
    (v : E → V) : Matroid (Option (F × E)) :=
  linearMatroid (F := F) (whittleVec (F := F) v)

instance whittleQLift_finite {E V : Type*} [Finite F] [Finite E] [AddCommGroup V] [Module F V]
    (v : E → V) : (whittleQLift (F := F) v).Finite :=
  linearMatroid_finite _

/-- Full-lattice `m`-multichain zeta count `Z_M(m) = |{0hat ≤ F_1 ≤ ... ≤ F_m ≤ 1hat}|`. -/
noncomputable def fullMultichainCount {α : Type*} (M : Matroid α) (m : ℕ) : ℕ :=
  Nat.card { c : Fin m → Flat M // Monotone c }

/-- Rank-weighted multichain sum `S_M(m, j; q)` of Theorem D (`0 ≤ j ≤ m`). -/
noncomputable def whittleS {α : Type*} (M : Matroid α) [M.Finite] (m j q : ℕ) : ℕ :=
  let _ : Fintype { c : Fin m → Flat M // Monotone c } := Fintype.ofFinite _
  ∑ c : { c : Fin m → Flat M // Monotone c },
    if hj : j = 0 then 1
    else if hjm : j ≤ m then q ^ rk M (c.1 ⟨j - 1, by omega⟩).1
    else 0

/-- **Theorem D (Part 1 — Exact Whittle `q`-Lift Multichain Zeta Identity):**
For any `𝔽_q`-represented finite matroid `M = linearMatroid F v` and every `m : ℕ`,
`Z_{L_q(M)}(m) = ∑_{j=0}^m S_M(m, j; q)`. -/
theorem whittleQLift_fullMultichainCount [Fintype F] {E V : Type*} [Finite E] [AddCommGroup V]
    [Module F V] [Module.Finite F V] (v : E → V) (m : ℕ) :
    fullMultichainCount (whittleQLift (F := F) v) m =
      ∑ j ∈ Finset.range (m + 1), whittleS (linearMatroid (F := F) v) m j (Fintype.card F) := by
  let M := linearMatroid (F := F) v
  let Lq := whittleQLift (F := F) v
  let w := whittleVec (F := F) v
  have : Finite V := Module.finite_of_finite F
  let W_of (G : Flat M) : Submodule F V := Submodule.span F (v '' G.1)
  -- Type A flat constructor: `none` plus all `some (c, e)` with `e ∈ H`
  let mkTypeA (H : Flat M) : Flat Lq :=
    ⟨{ x | match x with | none => True | some (_, e) => e ∈ H.1 }, by
      change (linearMatroid (F := F) w).IsFlat _
      rw [linearMatroid_isFlat_iff]
      intro x hx
      cases x with
      | none => trivial
      | some p =>
        obtain ⟨c, e⟩ := p
        have hsub : Submodule.span F (w '' { x | match x with | none => True | some (_, e) => e ∈ H.1 }) ≤
            (Submodule.span F {((1 : F), (0 : V))}) ⊔ (W_of H).map (LinearMap.inr F F V) := by
          rw [Submodule.span_le]
          rintro _ ⟨y, hy, rfl⟩
          cases y with
          | none => exact Submodule.mem_sup_left (Submodule.subset_span rfl)
          | some q =>
            have h1 : (q.1, (0 : V)) ∈ Submodule.span F {((1 : F), (0 : V))} :=
              Submodule.mem_span_singleton.2 ⟨q.1, by simp⟩
            have h2 : ((0 : F), v q.2) ∈ (W_of H).map (LinearMap.inr F F V) :=
              Submodule.mem_map.2 ⟨v q.2, Submodule.subset_span ⟨q.2, hy, rfl⟩, rfl⟩
            have heq : (q.1, v q.2) = (q.1, (0 : V)) + ((0 : F), v q.2) := by ext <;> simp
            change (q.1, v q.2) ∈ _; rw [heq]; exact Submodule.add_mem_sup h1 h2
        have hm := hsub hx
        rw [Submodule.mem_sup] at hm
        obtain ⟨_, hL, _, hM, heq⟩ := hm
        rw [Submodule.mem_span_singleton] at hL; obtain ⟨a, rfl⟩ := hL
        rw [Submodule.mem_map] at hM; obtain ⟨u, hu, rfl⟩ := hM
        have huve : u = v e := by have := congrArg Prod.snd heq; simpa [w, whittleVec] using this
        exact (linearMatroid_isFlat_iff v).1 H.2 e (huve ▸ hu)⟩
  -- Type B flat constructor: `{(φ(v e), e) | e ∈ G}` for `φ : W_of G →ₗ[F] F`
  let mkTypeB (G : Flat M) (φ : W_of G →ₗ[F] F) : Flat Lq :=
    ⟨{ x | match x with
           | none => False
           | some (c, e) => ∃ he : e ∈ G.1, c = φ ⟨v e, Submodule.subset_span ⟨e, he, rfl⟩⟩ }, by
      change (linearMatroid (F := F) w).IsFlat _
      rw [linearMatroid_isFlat_iff]
      let g : W_of G →ₗ[F] F × V := φ.prod (W_of G).subtype
      have hsub : Submodule.span F (w '' { x | match x with
            | none => False
            | some (c, e) => ∃ he : e ∈ G.1, c = φ ⟨v e, Submodule.subset_span ⟨e, he, rfl⟩⟩ }) ≤
          LinearMap.range g := by
        rw [Submodule.span_le]
        rintro _ ⟨y, hy, rfl⟩
        cases y with
        | none => exact hy.elim
        | some q =>
          obtain ⟨he, hq1⟩ := hy
          exact ⟨⟨v q.2, Submodule.subset_span ⟨q.2, he, rfl⟩⟩, Prod.ext hq1.symm rfl⟩
      intro x hx
      obtain ⟨u, hu⟩ := hsub hx
      cases x with
      | none =>
        have hu0 : u = 0 := Subtype.ext (congrArg Prod.snd hu)
        have h1 : φ u = 1 := congrArg Prod.fst hu
        rw [hu0, map_zero] at h1; exact zero_ne_one h1
      | some p =>
        have hve : u.1 = v p.2 := congrArg Prod.snd hu
        have heG : p.2 ∈ G.1 := (linearMatroid_isFlat_iff v).1 G.2 p.2 (hve ▸ u.2)
        refine ⟨heG, ?_⟩
        have hpc : φ u = p.1 := congrArg Prod.fst hu
        rw [← hpc]; congr 1; exact Subtype.ext hve⟩
  -- Every flat of `Lq` is uniquely Type A or Type B!
  have hclassify : ∀ X : Flat Lq,
      (none ∈ X.1 ∧ ∃! H : Flat M, X = mkTypeA H) ∨
      (none ∉ X.1 ∧ ∃ G : Flat M, ∃ φ : W_of G →ₗ[F] F, X = mkTypeB G φ) := by
    intro X
    by_cases h0 : none ∈ X.1
    · left; refine ⟨h0, ?_⟩
      let Hset : Set E := { e | some (0, e) ∈ X.1 }
      have hHflat : M.IsFlat Hset := by
        change (linearMatroid (F := F) v).IsFlat _
        rw [linearMatroid_isFlat_iff]
        intro e he
        have hsub : Submodule.span F (v '' Hset) ≤
            (Submodule.span F (w '' X.1)).map (LinearMap.snd F F V) := by
          rw [Submodule.span_le]
          rintro _ ⟨a, ha, rfl⟩
          exact Submodule.mem_map.2 ⟨(0, v a), Submodule.subset_span ⟨some (0, a), ha, rfl⟩, rfl⟩
        obtain ⟨⟨c, u⟩, hcu, huve⟩ := Submodule.mem_map.1 (hsub he)
        have h0in : ((1 : F), (0 : V)) ∈ Submodule.span F (w '' X.1) :=
          Submodule.subset_span ⟨none, h0, rfl⟩
        have h0v : ((0 : F), v e) ∈ Submodule.span F (w '' X.1) := by
          have := (Submodule.span F (w '' X.1)).sub_mem hcu ((Submodule.span F (w '' X.1)).smul_mem c h0in)
          have hve : u = v e := huve
          simpa [hve] using this
        exact (linearMatroid_isFlat_iff w).1 X.2 (some (0, e)) h0v
      let H : Flat M := ⟨Hset, hHflat⟩
      have hXeq : X = mkTypeA H := by
        apply Flat.ext; ext x
        cases x with
        | none => exact ⟨fun _ => trivial, fun _ => h0⟩
        | some p =>
          obtain ⟨c, e⟩ := p
          have h0in : ((1 : F), (0 : V)) ∈ Submodule.span F (w '' X.1) :=
            Submodule.subset_span ⟨none, h0, rfl⟩
          constructor
          · intro hpX
            have hpin : (c, v e) ∈ Submodule.span F (w '' X.1) :=
              Submodule.subset_span ⟨some (c, e), hpX, rfl⟩
            have h0v : ((0 : F), v e) ∈ Submodule.span F (w '' X.1) := by
              have := (Submodule.span F (w '' X.1)).sub_mem hpin ((Submodule.span F (w '' X.1)).smul_mem c h0in)
              simpa using this
            exact (linearMatroid_isFlat_iff w).1 X.2 (some (0, e)) h0v
          · intro heH
            have h0v : ((0 : F), v e) ∈ Submodule.span F (w '' X.1) :=
              Submodule.subset_span ⟨some (0, e), heH, rfl⟩
            have hcv : (c, v e) ∈ Submodule.span F (w '' X.1) := by
              have := (Submodule.span F (w '' X.1)).add_mem h0v ((Submodule.span F (w '' X.1)).smul_mem c h0in)
              simpa using this
            exact (linearMatroid_isFlat_iff w).1 X.2 (some (c, e)) hcv
      refine ⟨H, hXeq, fun H' hH' => ?_⟩
      apply Flat.ext; ext e
      have h1 : some (0, e) ∈ X.1 ↔ e ∈ H'.1 := by rw [hH']; rfl
      have h2 : some (0, e) ∈ X.1 ↔ e ∈ H.1 := by rw [hXeq]; rfl
      exact h1.symm.trans h2
    · right; refine ⟨h0, ?_⟩
      have h0not : ((1 : F), (0 : V)) ∉ Submodule.span F (w '' X.1) := fun h =>
        h0 ((linearMatroid_isFlat_iff w).1 X.2 none h)
      let U := Submodule.span F (w '' X.1)
      let π : F × V →ₗ[F] V := LinearMap.snd F F V
      have hπ_inj : Function.Injective (π.domRestrict U) := by
        intro u₁ u₂ h
        have hd : u₁.1 - u₂.1 ∈ U := U.sub_mem u₁.2 u₂.2
        have hd2 : (u₁.1 - u₂.1).2 = 0 := sub_eq_zero.2 h
        have hd1 : (u₁.1 - u₂.1).1 = 0 := by
          by_contra hne
          have hmem : (u₁.1 - u₂.1).1⁻¹ • (u₁.1 - u₂.1) ∈ U := U.smul_mem _ hd
          have heq : (u₁.1 - u₂.1).1⁻¹ • (u₁.1 - u₂.1) = ((1 : F), (0 : V)) :=
            Prod.ext (inv_mul_cancel₀ hne) (by simp [hd2])
          exact h0not (heq ▸ hmem)
        exact Subtype.ext (sub_eq_zero.1 (Prod.ext hd1 hd2))
      let Gset : Set E := { e | ∃ c : F, some (c, e) ∈ X.1 }
      have hW_eq : LinearMap.range (π.domRestrict U) = Submodule.span F (v '' Gset) := by
        apply le_antisymm
        · rintro _ ⟨⟨p, hp⟩, rfl⟩
          have hsub : U ≤ Submodule.comap π (Submodule.span F (v '' Gset)) := by
            rw [Submodule.span_le]
            rintro _ ⟨y, hy, rfl⟩
            cases y with
            | none => exact absurd hy h0
            | some q => exact Submodule.subset_span ⟨q.2, ⟨q.1, hy⟩, rfl⟩
          exact hsub hp
        · rw [Submodule.span_le]
          rintro _ ⟨e, ⟨c, hce⟩, rfl⟩
          exact ⟨⟨(c, v e), Submodule.subset_span ⟨some (c, e), hce, rfl⟩⟩, rfl⟩
      have hGflat : M.IsFlat Gset := by
        change (linearMatroid (F := F) v).IsFlat _
        rw [linearMatroid_isFlat_iff]
        intro e he
        rw [← hW_eq] at he
        obtain ⟨⟨⟨c, u⟩, hcu⟩, huve⟩ := he
        have : (c, v e) ∈ U := by
          have : u = v e := huve; rwa [← this]
        exact ⟨c, (linearMatroid_isFlat_iff w).1 X.2 (some (c, e)) this⟩
      let G : Flat M := ⟨Gset, hGflat⟩
      let eU : U ≃ₗ[F] LinearMap.range (π.domRestrict U) := LinearEquiv.ofInjective _ hπ_inj
      let eW : LinearMap.range (π.domRestrict U) ≃ₗ[F] W_of G := LinearEquiv.ofEq _ _ hW_eq
      let eWU : W_of G ≃ₗ[F] U := eW.symm.trans eU.symm
      let φ : W_of G →ₗ[F] F := (LinearMap.fst F F V).comp (U.subtype.comp eWU.toLinearMap)
      refine ⟨G, φ, ?_⟩
      apply Flat.ext; ext x
      cases x with
      | none => exact ⟨fun h => absurd h h0, False.elim⟩
      | some p =>
        obtain ⟨c, e⟩ := p
        constructor
        · intro hpX
          have heG : e ∈ G.1 := ⟨c, hpX⟩
          refine ⟨heG, ?_⟩
          let u : U := ⟨(c, v e), Submodule.subset_span ⟨some (c, e), hpX, rfl⟩⟩
          have heW_u : eW (eU u) = ⟨v e, Submodule.subset_span ⟨e, heG, rfl⟩⟩ := rfl
          have hsym : eWU ⟨v e, Submodule.subset_span ⟨e, heG, rfl⟩⟩ = u := by
            rw [← heW_u]; simp [eWU]
          change c = (eWU ⟨v e, _⟩).1.1
          rw [hsym]
        · rintro ⟨heG, rfl⟩
          let u : U := eWU ⟨v e, Submodule.subset_span ⟨e, heG, rfl⟩⟩
          have hu2 : u.1.2 = v e := by
            have := eU.apply_symm_apply (eW.symm ⟨v e, Submodule.subset_span ⟨e, heG, rfl⟩⟩)
            exact congrArg Subtype.val this
          have hmem : (u.1.1, v e) ∈ U := by rw [← hu2]; exact u.2
          exact (linearMatroid_isFlat_iff w).1 X.2 (some (u.1.1, e)) hmem
  -- Exact ordering & uniqueness lemmas for Type A / Type B
  have hB_inj : ∀ {G₁ G₂ : Flat M} {φ₁ : W_of G₁ →ₗ[F] F} {φ₂ : W_of G₂ →ₗ[F] F},
      mkTypeB G₁ φ₁ = mkTypeB G₂ φ₂ → G₁ = G₂ := by
    intro G₁ G₂ φ₁ φ₂ heq
    apply Flat.ext; ext e
    constructor
    · intro he1
      have hmem : some (φ₁ ⟨v e, Submodule.subset_span ⟨e, he1, rfl⟩⟩, e) ∈ (mkTypeB G₁ φ₁).1 := ⟨he1, rfl⟩
      rw [heq] at hmem; exact hmem.1
    · intro he2
      have hmem : some (φ₂ ⟨v e, Submodule.subset_span ⟨e, he2, rfl⟩⟩, e) ∈ (mkTypeB G₂ φ₂).1 := ⟨he2, rfl⟩
      rw [← heq] at hmem; exact hmem.1
  have hB_le_B_iff : ∀ {G₁ G₂ : Flat M} {φ₁ : W_of G₁ →ₗ[F] F} {φ₂ : W_of G₂ →ₗ[F] F},
      mkTypeB G₁ φ₁ ≤ mkTypeB G₂ φ₂ ↔
        ∃ h : G₁ ≤ G₂, ∀ (u : V) (hu : u ∈ W_of G₁),
          φ₁ ⟨u, hu⟩ = φ₂ ⟨u, Submodule.span_mono (Set.image_mono h) hu⟩ := by
    intro G₁ G₂ φ₁ φ₂
    constructor
    · intro hle
      have hG : G₁ ≤ G₂ := fun e he1 =>
        (hle (show some (φ₁ ⟨v e, Submodule.subset_span ⟨e, he1, rfl⟩⟩, e) ∈ (mkTypeB G₁ φ₁).1 from ⟨he1, rfl⟩)).1
      refine ⟨hG, fun u hu => ?_⟩
      refine Submodule.span_induction (p := fun u hu =>
          φ₁ ⟨u, hu⟩ = φ₂ ⟨u, Submodule.span_mono (Set.image_mono hG) hu⟩) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨e, he1, rfl⟩
        exact (hle (show some (φ₁ ⟨v e, Submodule.subset_span ⟨e, he1, rfl⟩⟩, e) ∈ (mkTypeB G₁ φ₁).1 from ⟨he1, rfl⟩)).2
      · change φ₁ 0 = φ₂ 0; simp
      · intro x y hx hy ihx ihy
        have h1 : φ₁ (⟨x, hx⟩ + ⟨y, hy⟩) = φ₁ ⟨x, hx⟩ + φ₁ ⟨y, hy⟩ := map_add φ₁ _ _
        have h2 : φ₂ (⟨x, Submodule.span_mono (Set.image_mono hG) hx⟩ +
                      ⟨y, Submodule.span_mono (Set.image_mono hG) hy⟩) =
                  φ₂ ⟨x, Submodule.span_mono (Set.image_mono hG) hx⟩ +
                  φ₂ ⟨y, Submodule.span_mono (Set.image_mono hG) hy⟩ := map_add φ₂ _ _
        exact h1.trans (by rw [ihx, ihy]; exact h2.symm)
      · intro a x hx ihx
        have h1 : φ₁ (a • ⟨x, hx⟩) = a • φ₁ ⟨x, hx⟩ := map_smul φ₁ a _
        have h2 : φ₂ (a • ⟨x, Submodule.span_mono (Set.image_mono hG) hx⟩) =
                  a • φ₂ ⟨x, Submodule.span_mono (Set.image_mono hG) hx⟩ := map_smul φ₂ a _
        exact h1.trans (by rw [ihx]; exact h2.symm)
    · rintro ⟨hG, hφ⟩ x hx
      cases x with
      | none => exact hx.elim
      | some p =>
        obtain ⟨he1, hp1⟩ := hx
        exact ⟨hG he1, hp1.trans (hφ (v p.2) (Submodule.subset_span ⟨p.2, he1, rfl⟩))⟩
  have hB_le_A : ∀ (G H : Flat M) (φ : W_of G →ₗ[F] F),
      mkTypeB G φ ≤ mkTypeA H ↔ G ≤ H := by
    intro G H φ; constructor
    · intro hle e heG
      exact hle (show some (φ ⟨v e, Submodule.subset_span ⟨e, heG, rfl⟩⟩, e) ∈ (mkTypeB G φ).1 from ⟨heG, rfl⟩)
    · intro hGH x hx
      cases x with
      | none => exact hx.elim
      | some p => exact hGH hx.1
  have hA_le_A : ∀ (H₁ H₂ : Flat M), mkTypeA H₁ ≤ mkTypeA H₂ ↔ H₁ ≤ H₂ := by
    intro H₁ H₂; constructor
    · intro hle e he1; exact hle (show some (0, e) ∈ (mkTypeA H₁).1 from he1)
    · intro hle x hx; cases x with | none => trivial | some p => exact hle hx
  -- Partition `{ c : Fin m → Flat Lq // Monotone c }` by `j` = number of Type B entries!
  let C_Lq := { c : Fin m → Flat Lq // Monotone c }
  let C_M := { c : Fin m → Flat M // Monotone c }
  let _ : Fintype C_Lq := Fintype.ofFinite _
  let _ : Fintype C_M := Fintype.ofFinite _
  -- Fiber map: count how many indices `i : Fin m` have `none ∉ (c.1 i).1`
  let numB (c : C_Lq) : ℕ := (Finset.univ.filter (fun i : Fin m => none ∉ (c.1 i).1)).card
  have hnumB_lt : ∀ c : C_Lq, numB c < m + 1 := fun c => by
    have : numB c ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    omega
  have hnumB_iff : ∀ (c : C_Lq) (i : Fin m), none ∉ (c.1 i).1 ↔ i.1 < numB c := by
    intro c i
    have hdown : ∀ a b : Fin m, a ≤ b → none ∉ (c.1 b).1 → none ∉ (c.1 a).1 :=
      fun a b hab hb ha => hb (c.2 hab ha)
    let S := Finset.univ.filter (fun k : Fin m => none ∉ (c.1 k).1)
    have hS_eq : S = Finset.univ.filter (fun k : Fin m => k.1 < S.card) := by
      by_contra hne
      have hbad : ∃ a b : Fin m, a < b ∧ a ∉ S ∧ b ∈ S := by
        by_contra hno; push Not at hno
        apply hne; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hpref : ∀ x : Fin m, x ∈ S ↔ x.1 < S.card := by
          have hclosed : ∀ a b : Fin m, a < b → b ∈ S → a ∈ S := fun a b hab hb => by
            by_contra ha; exact hno a b hab ha hb
          have hcard_eq : ∀ n ≤ m, (Finset.univ.filter (fun k : Fin m => k.1 < n)).card = n := by
            intro n hn
            have : Finset.univ.filter (fun k : Fin m => k.1 < n) =
                (Finset.range n).attach.image (fun ⟨u, hu⟩ => (⟨u, by have := Finset.mem_range.1 hu; omega⟩ : Fin m)) := by
              ext ⟨k, hk⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Fin.mk.injEq, Subtype.exists, Finset.mem_range]
              exact ⟨fun h => ⟨k, h, rfl⟩, fun ⟨u, hu, h⟩ => h ▸ hu⟩
            rw [this, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
                Finset.card_attach, Finset.card_range]
          by_cases hS : S = Finset.univ.filter (fun k : Fin m => k.1 < S.card)
          · intro x; conv_lhs => rw [hS]
            simp
          · exfalso
            have hsub : S ⊆ Finset.univ.filter (fun k : Fin m => k.1 < S.card) := by
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_contra hge
              have hle : Finset.univ.filter (fun k : Fin m => k.1 < S.card + 1) ⊆ S := by
                intro a ha
                have ha' : a.1 < S.card + 1 := (Finset.mem_filter.1 ha).2
                by_cases hab : a = b
                · exact hab ▸ hb
                · exact hclosed a b (by change a.1 < b.1; have : a.1 ≠ b.1 := fun h => hab (Fin.ext h); omega) hb
              have hcard_le := Finset.card_le_card hle
              have hb_lt := b.2
              rw [hcard_eq (S.card + 1) (by omega)] at hcard_le
              omega
            exact hS (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq S.card (by
              exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin m))]))
        exact hpref k
      obtain ⟨a, b, hab, ha, hb⟩ := hbad
      exact ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, hdown a b hab.le (Finset.mem_filter.1 hb).2⟩)
    have : i ∈ S ↔ i.1 < S.card := by conv_lhs => rw [hS_eq]; simp
    simpa [S, numB] using this
  -- Fiberwise partition of `C_Lq` by `numB`
  unfold fullMultichainCount
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := numB) (t := Finset.range (m + 1))
        (fun c _ => Finset.mem_range.2 (hnumB_lt c))]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  unfold whittleS
  let Fiber := { c : C_Lq // numB c = j }
  let _ : Fintype Fiber := Fintype.ofFinite _
  rw [← Fintype.card_subtype]
  by_cases hj0 : j = 0
  · subst hj0
    dsimp only
    simp only [↓reduceDIte, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    let e0 : Fiber ≃ C_M :=
      { toFun := fun ⟨c, hc⟩ =>
          ⟨fun i =>
            have h0 : none ∈ (c.1 i).1 := by
              by_contra hn; have := (hnumB_iff c i).1 hn; omega
            Classical.choose ((hclassify (c.1 i)).resolve_right (fun h => h.1 h0)).2,
           fun a b hab => by
            have ha0 : none ∈ (c.1 a).1 := by by_contra hn; have := (hnumB_iff c a).1 hn; omega
            have hb0 : none ∈ (c.1 b).1 := by by_contra hn; have := (hnumB_iff c b).1 hn; omega
            have hA := (Classical.choose_spec ((hclassify (c.1 a)).resolve_right (fun h => h.1 ha0)).2).1
            have hB := (Classical.choose_spec ((hclassify (c.1 b)).resolve_right (fun h => h.1 hb0)).2).1
            exact (hA_le_A _ _).1 (by rw [← hA, ← hB]; exact c.2 hab)⟩
        invFun := fun c =>
          ⟨⟨fun i => mkTypeA (c.1 i), fun _ _ h => (hA_le_A _ _).2 (c.2 h)⟩, by
            by_contra hne
            have hlt : 0 < numB ⟨fun i => mkTypeA (c.1 i), fun _ _ h => (hA_le_A _ _).2 (c.2 h)⟩ :=
              Nat.pos_of_ne_zero hne
            have hbound := hnumB_lt ⟨fun i => mkTypeA (c.1 i), fun _ _ h => (hA_le_A _ _).2 (c.2 h)⟩
            exact ((hnumB_iff ⟨fun i => mkTypeA (c.1 i), fun _ _ h => (hA_le_A _ _).2 (c.2 h)⟩
              ⟨0, by omega⟩).2 hlt) trivial⟩
        left_inv := fun ⟨c, hc⟩ => by
          apply Subtype.ext; apply Subtype.ext; funext i
          have h0 : none ∈ (c.1 i).1 := by by_contra hn; have := (hnumB_iff c i).1 hn; omega
          exact ((Classical.choose_spec ((hclassify (c.1 i)).resolve_right (fun h => h.1 h0)).2).1).symm
        right_inv := fun c => by
          apply Subtype.ext; funext i
          have h0 : none ∈ (mkTypeA (c.1 i)).1 := trivial
          have huniq := ((hclassify (mkTypeA (c.1 i))).resolve_right (fun h => h.1 h0)).2
          exact (Classical.choose_spec huniq).2 (c.1 i) rfl |>.symm }
    exact Fintype.card_congr e0
  · simp only [dif_neg hj0, dif_pos hjm]
    have hfin_lin : ∀ c : C_M, Finite (W_of (c.1 ⟨j - 1, by omega⟩) →ₗ[F] F) := fun c =>
      Finite.of_injective (fun φ => (φ : W_of _ → F)) DFunLike.coe_injective
    let _ : ∀ c : C_M, Fintype (W_of (c.1 ⟨j - 1, by omega⟩) →ₗ[F] F) :=
      fun c => @Fintype.ofFinite _ (hfin_lin c)
    -- Lift `proj`, `hproj_B`, `hproj_A`, `φj`, and `invChain` outside `eFib` for clean `left_inv`/`right_inv`!
    let proj (cf : Fiber) (i : Fin m) : Flat M :=
      if hi : i.1 < j then
        have hnot : none ∉ (cf.1.1 i).1 := (hnumB_iff cf.1 i).2 (by rw [cf.2]; exact hi)
        Classical.choose ((hclassify (cf.1.1 i)).resolve_left (fun h => hnot h.1)).2
      else
        have h0 : none ∈ (cf.1.1 i).1 := by
          by_contra hn; have := (hnumB_iff cf.1 i).1 hn; rw [cf.2] at this; exact hi this
        Classical.choose ((hclassify (cf.1.1 i)).resolve_right (fun h => h.1 h0)).2
    have hproj_B : ∀ (cf : Fiber) (i : Fin m) (hi : i.1 < j),
        ∃ φ : W_of (proj cf i) →ₗ[F] F, cf.1.1 i = mkTypeB (proj cf i) φ := by
      intro cf i hi
      have hnot : none ∉ (cf.1.1 i).1 := (hnumB_iff cf.1 i).2 (by rw [cf.2]; exact hi)
      have hpeq : proj cf i = Classical.choose ((hclassify (cf.1.1 i)).resolve_left (fun h => hnot h.1)).2 :=
        dif_pos hi
      revert hpeq
      generalize proj cf i = G
      rintro rfl
      exact Classical.choose_spec ((hclassify (cf.1.1 i)).resolve_left (fun h => hnot h.1)).2
    have hproj_A : ∀ (cf : Fiber) (i : Fin m) (hi : ¬ i.1 < j), cf.1.1 i = mkTypeA (proj cf i) := by
      intro cf i hi
      have h0 : none ∈ (cf.1.1 i).1 := by
        by_contra hn; have := (hnumB_iff cf.1 i).1 hn; rw [cf.2] at this; exact hi this
      have hspec := (Classical.choose_spec ((hclassify (cf.1.1 i)).resolve_right (fun h => h.1 h0)).2).1
      simpa [proj, dif_neg hi] using hspec
    have hproj_mono : ∀ cf : Fiber, Monotone (proj cf) := by
      intro cf a b hab
      by_cases ha : a.1 < j <;> by_cases hb : b.1 < j
      · obtain ⟨φa, hca⟩ := hproj_B cf a ha
        obtain ⟨φb, hcb⟩ := hproj_B cf b hb
        have hle := cf.1.2 hab; rw [hca, hcb] at hle
        exact (hB_le_B_iff.1 hle).1
      · obtain ⟨φa, hca⟩ := hproj_B cf a ha
        have hcb := hproj_A cf b hb
        have hle := cf.1.2 hab; rw [hca, hcb] at hle
        exact (hB_le_A _ _ _).1 hle
      · exfalso; change a.1 ≤ b.1 at hab; omega
      · have hca := hproj_A cf a ha; have hcb := hproj_A cf b hb
        have hle := cf.1.2 hab; rw [hca, hcb] at hle
        exact (hA_le_A _ _).1 hle
    let φj (cf : Fiber) : W_of (proj cf ⟨j - 1, by omega⟩) →ₗ[F] F :=
      Classical.choose (hproj_B cf ⟨j - 1, by omega⟩ (by dsimp only; omega))
    have hφj : ∀ cf : Fiber,
        cf.1.1 ⟨j - 1, by omega⟩ = mkTypeB (proj cf ⟨j - 1, by omega⟩) (φj cf) := fun cf =>
      Classical.choose_spec (hproj_B cf ⟨j - 1, by omega⟩ (by dsimp only; omega))
    let invChain (c : C_M) (φ : W_of (c.1 ⟨j - 1, by omega⟩) →ₗ[F] F) : Fiber :=
      let f : Fin m → Flat Lq := fun i =>
        if hi : i.1 < j then
          let incl : W_of (c.1 i) →ₗ[F] W_of (c.1 ⟨j - 1, by omega⟩) :=
            Submodule.inclusion (Submodule.span_mono (Set.image_mono
              (c.2 (show i ≤ ⟨j - 1, by omega⟩ by change i.1 ≤ j - 1; omega))))
          mkTypeB (c.1 i) (φ.comp incl)
        else
          mkTypeA (c.1 i)
      have hf_mono : Monotone f := by
        intro a b hab
        dsimp only [f]
        by_cases ha : a.1 < j <;> by_cases hb : b.1 < j
        · rw [dif_pos ha, dif_pos hb, hB_le_B_iff]
          exact ⟨c.2 hab, fun _ _ => rfl⟩
        · rw [dif_pos ha, dif_neg hb, hB_le_A]; exact c.2 hab
        · exfalso; change a.1 ≤ b.1 at hab; omega
        · rw [dif_neg ha, dif_neg hb, hA_le_A]; exact c.2 hab
      ⟨⟨f, hf_mono⟩, by
        dsimp only [numB]
        have hfilt : Finset.univ.filter (fun i : Fin m => none ∉ (f i).1) =
            Finset.univ.filter (fun i : Fin m => i.1 < j) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          split_ifs with hi
          · exact iff_of_true (fun h => h) hi
          · exact iff_of_false (fun h => h trivial) hi
        rw [hfilt]
        have hbi : Finset.univ.filter (fun i : Fin m => i.1 < j) =
            (Finset.range j).attach.image (fun ⟨u, hu⟩ => (⟨u, by have := Finset.mem_range.1 hu; omega⟩ : Fin m)) := by
          ext ⟨k, hk⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Fin.mk.injEq, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨k, h, rfl⟩, fun ⟨u, hu, h⟩ => h ▸ hu⟩
        rw [hbi, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]⟩
    have hB_ext : ∀ {G₁ G₂ : Flat M} {ψ₁ : W_of G₁ →ₗ[F] F} {ψ₂ : W_of G₂ →ₗ[F] F},
        G₁ = G₂ → (∀ (u : V) (h₁ : u ∈ W_of G₁) (h₂ : u ∈ W_of G₂), ψ₁ ⟨u, h₁⟩ = ψ₂ ⟨u, h₂⟩) →
        mkTypeB G₁ ψ₁ = mkTypeB G₂ ψ₂ := by
      rintro G₁ _ ψ₁ ψ₂ rfl hψ
      congr 1; ext ⟨u, hu⟩; exact hψ u hu hu
    have hinv_lt : ∀ (c : C_M) (φ : W_of (c.1 ⟨j - 1, by omega⟩) →ₗ[F] F) (i : Fin m) (hi : i.1 < j),
        (invChain c φ).1.1 i = mkTypeB (c.1 i) (φ.comp (Submodule.inclusion (Submodule.span_mono
          (Set.image_mono (c.2 (show i ≤ ⟨j - 1, by omega⟩ by change i.1 ≤ j - 1; omega)))))) :=
      fun _ _ _ hi => dif_pos hi
    have hinv_ge : ∀ (c : C_M) (φ : W_of (c.1 ⟨j - 1, by omega⟩) →ₗ[F] F) (i : Fin m) (hi : ¬ i.1 < j),
        (invChain c φ).1.1 i = mkTypeA (c.1 i) :=
      fun _ _ _ hi => dif_neg hi
    let eFib : Fiber ≃ Σ c : C_M, (W_of (c.1 ⟨j - 1, by omega⟩) →ₗ[F] F) :=
      { toFun := fun cf => ⟨⟨proj cf, hproj_mono cf⟩, φj cf⟩
        invFun := fun ⟨c, φ⟩ => invChain c φ
        left_inv := fun cf => by
          apply Subtype.ext; apply Subtype.ext; funext i
          change (invChain ⟨proj cf, hproj_mono cf⟩ (φj cf)).1.1 i = cf.1.1 i
          by_cases hi : i.1 < j
          · rw [hinv_lt ⟨proj cf, hproj_mono cf⟩ (φj cf) i hi]
            obtain ⟨φi, hci⟩ := hproj_B cf i hi
            have hle := cf.1.2 (show i ≤ ⟨j - 1, by omega⟩ by change i.1 ≤ j - 1; omega)
            rw [hci, hφj cf] at hle
            obtain ⟨_, hagree⟩ := hB_le_B_iff.1 hle
            rw [hci]
            exact hB_ext rfl (fun u h₁ _ => (hagree u h₁).symm)
          · rw [hinv_ge ⟨proj cf, hproj_mono cf⟩ (φj cf) i hi]
            exact (hproj_A cf i hi).symm
        right_inv := fun ⟨c, φ⟩ => by
          let cf := invChain c φ
          have hproj_eq : ∀ i : Fin m, proj cf i = c.1 i := by
            intro i
            by_cases hi : i.1 < j
            · obtain ⟨ψ, hψ⟩ := hproj_B cf i hi
              have hdef := hinv_lt c φ i hi
              exact (hB_inj (hdef.symm.trans hψ)).symm
            · have hA := hproj_A cf i hi
              have hdef := hinv_ge c φ i hi
              have h1 : mkTypeA (proj cf i) = mkTypeA (c.1 i) := hA.symm.trans hdef
              exact le_antisymm ((hA_le_A _ _).1 h1.le) ((hA_le_A _ _).1 h1.symm.le)
          have hceq : (⟨proj cf, hproj_mono cf⟩ : C_M) = c := Subtype.ext (funext hproj_eq)
          have hsig : ∀ {c₁ c₂ : C_M} {φ₁ : W_of (c₁.1 ⟨j - 1, by omega⟩) →ₗ[F] F}
              {φ₂ : W_of (c₂.1 ⟨j - 1, by omega⟩) →ₗ[F] F},
              c₁ = c₂ →
              (∀ (u : V) (h₁ : u ∈ W_of (c₁.1 ⟨j - 1, by omega⟩)) (h₂ : u ∈ W_of (c₂.1 ⟨j - 1, by omega⟩)),
                φ₁ ⟨u, h₁⟩ = φ₂ ⟨u, h₂⟩) →
              (⟨c₁, φ₁⟩ : Σ c : C_M, (W_of (c.1 ⟨j - 1, by omega⟩) →ₗ[F] F)) = ⟨c₂, φ₂⟩ := by
            rintro c₁ _ φ₁ φ₂ rfl hφ
            congr 1; ext ⟨u, hu⟩; exact hφ u hu hu
          refine hsig hceq (fun u h₁ h₂ => ?_)
          have hjlt : (⟨j - 1, by omega⟩ : Fin m).1 < j := by dsimp only; omega
          have hdef := hinv_lt c φ ⟨j - 1, by omega⟩ hjlt
          have heqB := (hφj cf).symm.trans hdef
          exact (hB_le_B_iff.1 heqB.le).2 u h₁ }
    rw [Fintype.card_congr eFib, Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro c _
    let W := W_of (c.1 ⟨j - 1, by omega⟩)
    let b := Module.finBasis F W
    rw [Fintype.card_congr (b.constr F).toEquiv.symm, Fintype.card_fun, Fintype.card_fin,
        linearMatroid_rk]

/-- **Theorem D (Part 2 — Direct-Sum Multiplicativity of `S_M(m, j; q)`):**
For any two finite `F`-linear matroids `M₁ = linearMatroid F v₁` and `M₂ = linearMatroid F v₂`
and their direct sum `M₁₂ = linearMatroid F (Sum.elim (fun e => (v₁ e, 0)) (fun e => (0, v₂ e)))`,
`S_{M₁₂}(m, j; q) = S_{M₁}(m, j; q) * S_{M₂}(m, j; q)`! -/
theorem whittleS_directSum {E₁ E₂ V₁ V₂ : Type*} [Finite E₁] [Finite E₂]
    [AddCommGroup V₁] [Module F V₁] [Module.Finite F V₁]
    [AddCommGroup V₂] [Module F V₂] [Module.Finite F V₂]
    (v₁ : E₁ → V₁) (v₂ : E₂ → V₂) (m j q : ℕ) :
    let v₁₂ : E₁ ⊕ E₂ → V₁ × V₂ := Sum.elim (fun e => (v₁ e, 0)) (fun e => (0, v₂ e))
    whittleS (linearMatroid (F := F) v₁₂) m j q =
      whittleS (linearMatroid (F := F) v₁) m j q * whittleS (linearMatroid (F := F) v₂) m j q := by
  intro v₁₂
  let M₁ := linearMatroid (F := F) v₁
  let M₂ := linearMatroid (F := F) v₂
  let M₁₂ := linearMatroid (F := F) v₁₂
  -- Exact span decomposition on `V₁ × V₂`
  have hspan_prod : ∀ X : Set (E₁ ⊕ E₂),
      Submodule.span F (v₁₂ '' X) =
        (Submodule.span F (v₁ '' (Sum.inl ⁻¹' X))).prod (Submodule.span F (v₂ '' (Sum.inr ⁻¹' X))) := by
    intro X
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rcases x with e₁ | e₂
      · exact ⟨Submodule.subset_span ⟨e₁, hx, rfl⟩, Submodule.zero_mem _⟩
      · exact ⟨Submodule.zero_mem _, Submodule.subset_span ⟨e₂, hx, rfl⟩⟩
    · rintro ⟨a, b⟩ ⟨ha, hb⟩
      have ha' : (a, (0 : V₂)) ∈ Submodule.span F (v₁₂ '' X) := by
        refine Submodule.span_induction (p := fun a _ => (a, (0 : V₂)) ∈ Submodule.span F (v₁₂ '' X))
          ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨e₁, he₁, rfl⟩; exact Submodule.subset_span ⟨Sum.inl e₁, he₁, rfl⟩
        · exact Submodule.zero_mem _
        · intro x y _ _ ihx ihy; simpa using Submodule.add_mem _ ihx ihy
        · intro c x _ ihx; simpa using Submodule.smul_mem _ c ihx
      have hb' : ((0 : V₁), b) ∈ Submodule.span F (v₁₂ '' X) := by
        refine Submodule.span_induction (p := fun b _ => ((0 : V₁), b) ∈ Submodule.span F (v₁₂ '' X))
          ?_ ?_ ?_ ?_ hb
        · rintro _ ⟨e₂, he₂, rfl⟩; exact Submodule.subset_span ⟨Sum.inr e₂, he₂, rfl⟩
        · exact Submodule.zero_mem _
        · intro x y _ _ ihx ihy; simpa using Submodule.add_mem _ ihx ihy
        · intro c x _ ihx; simpa using Submodule.smul_mem _ c ihx
      have : (a, b) = (a, (0 : V₂)) + ((0 : V₁), b) := by ext <;> simp
      rw [this]; exact Submodule.add_mem _ ha' hb'
  have hrk_add : ∀ X : Set (E₁ ⊕ E₂),
      rk M₁₂ X = rk M₁ (Sum.inl ⁻¹' X) + rk M₂ (Sum.inr ⁻¹' X) := fun X => by
    rw [linearMatroid_rk, linearMatroid_rk, linearMatroid_rk, hspan_prod]
    let eP : ((Submodule.span F (v₁ '' (Sum.inl ⁻¹' X))).prod (Submodule.span F (v₂ '' (Sum.inr ⁻¹' X)))) ≃ₗ[F]
        (Submodule.span F (v₁ '' (Sum.inl ⁻¹' X))) × (Submodule.span F (v₂ '' (Sum.inr ⁻¹' X))) :=
      { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
        map_add' := fun _ _ => by ext <;> rfl
        map_smul' := fun _ _ => by ext <;> simp
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact eP.finrank_eq.trans (Module.finrank_prod)
  -- Order-isomorphism `Flat M₁₂ ≃o Flat M₁ × Flat M₂`
  let iso : Flat M₁₂ ≃o Flat M₁ × Flat M₂ :=
    { toFun := fun F =>
        (⟨Sum.inl ⁻¹' F.1, (linearMatroid_isFlat_iff v₁).2 fun e₁ he₁ =>
            (linearMatroid_isFlat_iff v₁₂).1 F.2 (Sum.inl e₁)
              (by rw [hspan_prod]; exact ⟨he₁, Submodule.zero_mem _⟩)⟩,
         ⟨Sum.inr ⁻¹' F.1, (linearMatroid_isFlat_iff v₂).2 fun e₂ he₂ =>
            (linearMatroid_isFlat_iff v₁₂).1 F.2 (Sum.inr e₂)
              (by rw [hspan_prod]; exact ⟨Submodule.zero_mem _, he₂⟩)⟩)
      invFun := fun ⟨F₁, F₂⟩ =>
        ⟨Sum.inl '' F₁.1 ∪ Sum.inr '' F₂.1, (linearMatroid_isFlat_iff v₁₂).2 fun x hx => by
          have h1 : Sum.inl ⁻¹' (Sum.inl '' F₁.1 ∪ Sum.inr '' F₂.1) = F₁.1 := by
            ext e; simp
          have h2 : Sum.inr ⁻¹' (Sum.inl '' F₁.1 ∪ Sum.inr '' F₂.1) = F₂.1 := by
            ext e; simp
          rw [hspan_prod, h1, h2] at hx
          rcases x with e₁ | e₂
          · exact Or.inl ⟨e₁, (linearMatroid_isFlat_iff v₁).1 F₁.2 e₁ hx.1, rfl⟩
          · exact Or.inr ⟨e₂, (linearMatroid_isFlat_iff v₂).1 F₂.2 e₂ hx.2, rfl⟩⟩
      left_inv := fun F => by
        apply Flat.ext; ext x
        rcases x with e₁ | e₂ <;> simp
      right_inv := fun ⟨F₁, F₂⟩ => by
        apply Prod.ext <;> (apply Flat.ext; ext e; simp)
      map_rel_iff' := by
        intro F G
        change (Sum.inl ⁻¹' F.1 ⊆ Sum.inl ⁻¹' G.1 ∧ Sum.inr ⁻¹' F.1 ⊆ Sum.inr ⁻¹' G.1) ↔ F.1 ⊆ G.1
        constructor
        · rintro ⟨h1, h2⟩ (e₁ | e₂) hx
          · exact h1 hx
          · exact h2 hx
        · intro h; exact ⟨fun _ hx => h hx, fun _ hx => h hx⟩ }
  -- Induced bijection on `m`-multichains
  let C₁₂ := { c : Fin m → Flat M₁₂ // Monotone c }
  let C₁ := { c : Fin m → Flat M₁ // Monotone c }
  let C₂ := { c : Fin m → Flat M₂ // Monotone c }
  let eC : C₁₂ ≃ C₁ × C₂ :=
    { toFun := fun c =>
        (⟨fun i => (iso (c.1 i)).1, fun _ _ h => (iso.monotone (c.2 h)).1⟩,
         ⟨fun i => (iso (c.1 i)).2, fun _ _ h => (iso.monotone (c.2 h)).2⟩)
      invFun := fun ⟨c₁, c₂⟩ =>
        ⟨fun i => iso.symm (c₁.1 i, c₂.1 i), fun _ _ h => iso.symm.monotone ⟨c₁.2 h, c₂.2 h⟩⟩
      left_inv := fun c => Subtype.ext (funext fun i => iso.symm_apply_apply (c.1 i))
      right_inv := fun ⟨c₁, c₂⟩ => Prod.ext
        (Subtype.ext (funext fun i => congrArg Prod.fst (iso.apply_symm_apply (c₁.1 i, c₂.1 i))))
        (Subtype.ext (funext fun i => congrArg Prod.snd (iso.apply_symm_apply (c₁.1 i, c₂.1 i)))) }
  unfold whittleS
  let _ : Fintype C₁₂ := Fintype.ofFinite _
  let _ : Fintype C₁ := Fintype.ofFinite _
  let _ : Fintype C₂ := Fintype.ofFinite _
  by_cases hj : j = 0
  · simp only [dif_pos hj, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    rw [Fintype.card_congr eC, Fintype.card_prod]
  · by_cases hjm : j ≤ m
    · simp only [dif_neg hj, dif_pos hjm]
      rw [Fintype.sum_equiv eC _ (fun p =>
          q ^ rk M₁ (p.1.1 ⟨j - 1, by omega⟩).1 * q ^ rk M₂ (p.2.1 ⟨j - 1, by omega⟩).1)]
      · rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        rfl
      · intro c
        rw [← pow_add, hrk_add]; rfl
    · simp [dif_neg hj, dif_neg hjm]

end WhittleQLift

/-! ### Part 5: Concrete Cross-Check Theorems (`𝒜_{4,2}` and `𝒢_{4,2}`) -/

section ConcreteCrossChecks

/-- Concrete cross-check: the real Mathlib rank-4 affine Gabidulin matroid `𝒜_{4,2}` has exact
order-complex `h`-vector `[1, 543, 2187, 637]` (matching brute-force flat-poset DP!). -/
theorem concrete_A4_2_hPoly :
    let M := @affineGabidulinMatroid 4 2 1 ⟨Nat.prime_two⟩ (by omega) (by omega)
    (hPoly M).coeff 0 = 1 ∧
    (hPoly M).coeff 1 = 543 ∧
    (hPoly M).coeff 2 = 2187 ∧
    (hPoly M).coeff 3 = 637 := by
  intro M
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only [M]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [affineGabidulinMatroid_hPoly_coeff 4 2 1 (by omega) (by omega) (by omega)]; decide
  · rw [affineGabidulinMatroid_hPoly_coeff 4 2 1 (by omega) (by omega) (by omega)]; decide
  · rw [affineGabidulinMatroid_hPoly_coeff 4 2 1 (by omega) (by omega) (by omega)]; decide
  · rw [affineGabidulinMatroid_hPoly_coeff 4 2 1 (by omega) (by omega) (by omega)]; decide

/-- Concrete cross-check: projective Gabidulin `𝒢_{4,2}` has exact `h`-vector
`[1, 6090, 38372, 17536]` (matching brute-force flat-poset DP on 71 elements!). -/
theorem concrete_G4_2_hPoly :
    evalG_h 4 2 0 = 1 ∧
    evalG_h 4 2 1 = 6090 ∧
    evalG_h 4 2 2 = 38372 ∧
    evalG_h 4 2 3 = 17536 := by
  decide

end ConcreteCrossChecks

end GeometricLatticeHPoly
