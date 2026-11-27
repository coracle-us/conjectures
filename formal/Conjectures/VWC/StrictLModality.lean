import Conjectures.VWC.Defs
import Conjectures.VWC.BipartiteDisproofs
import Conjectures.VWC.CoronaAndTrimodal
import Conjectures.VWC.UniversalAndFerrers
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Strict `L`-Modality Theorem (Theorem 1.3) for Connected Bipartite VWC & Corona Graphs

Proves Theorem 1.3 completely inside Lean 4 + Mathlib (zero-`sorry`, zero-escape, zero probability
theory / measure theory / real analysis — using pure elementary `ℚ`-mean/variance + Chebyshev
inequality + pigeonhole + two-chain Ferrers tie-breaking):

1. `strict_L_modality_bipartite`: for every `L ≥ 1`, there exists a finite connected bipartite
   very well-covered graph `G` with `HasAtLeastLStrictModes (indepPoly G) L`.
2. `strict_L_modality_corona`: for every `L ≥ 1`, there exists a finite connected corona graph `G`
   (automatically VWC) with `HasAtLeastLStrictModes (indepPoly G) L`.
-/

namespace Conjectures.VWC

open SimpleGraph Polynomial

/-! ### Section 1: Base Case `L = 1` via `P₄ = K₂ ∘ K₁` -/

/-- `P₄ = K₂ ∘ K₁` (`|V| = 4`, `α = 2`, `I(P₄; x) = 1 + 4x + 3x²`) is simultaneously a connected
    bipartite VWC graph and a connected corona graph with a strict interior peak at `k = 1`. -/
theorem p4_strict_unimodal :
    let G := coronaGraph (⊤ : SimpleGraph (Fin 2))
    G.Connected ∧ G.IsBipartite ∧ IsCoronaGraph G ∧ IsVeryWellCovered G ∧
    HasAtLeastLStrictModes (indepPoly G) 1 := by
  intro G
  have hconn : G.Connected := by
    apply coronaGraph_connected
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨(0 : Fin 2), fun ⟨v, hv⟩ => ?_⟩
    match v, hv with
    | 0, _ => exact SimpleGraph.Reachable.refl 0
    | 1, _ => exact SimpleGraph.Adj.reachable (by simp)
  have hbip : G.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun v : Fin 2 × Bool =>
        if (v.1 == (0 : Fin 2)) != v.2 then (0 : Fin 2) else (1 : Fin 2)) ?_⟩
    rintro ⟨⟨i₁, hi₁⟩, b₁⟩ ⟨⟨i₂, hi₂⟩, b₂⟩ hadj
    match i₁, hi₁, i₂, hi₂, b₁, b₂ with
    | 0, _, 0, _, false, false => exact (hadj rfl).elim
    | 0, _, 0, _, false, true  => simp
    | 0, _, 0, _, true,  false => simp
    | 0, _, 0, _, true,  true  => exact hadj.elim
    | 0, _, 1, _, false, false => simp
    | 0, _, 1, _, false, true  => exfalso; simp [G, coronaGraph] at hadj
    | 0, _, 1, _, true,  false => exfalso; simp [G, coronaGraph] at hadj
    | 0, _, 1, _, true,  true  => exact hadj.elim
    | 1, _, 0, _, false, false => simp
    | 1, _, 0, _, false, true  => exfalso; simp [G, coronaGraph] at hadj
    | 1, _, 0, _, true,  false => exfalso; simp [G, coronaGraph] at hadj
    | 1, _, 0, _, true,  true  => exact hadj.elim
    | 1, _, 1, _, false, false => exact (hadj rfl).elim
    | 1, _, 1, _, false, true  => simp
    | 1, _, 1, _, true,  false => simp
    | 1, _, 1, _, true,  true  => exact hadj.elim
  have hpoly : indepPoly G = 1 + Polynomial.C 4 * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2 := by
    have h := indepPoly_corona_top (d := 2) (by omega)
    rw [show G = coronaGraph (⊤ : SimpleGraph (Fin 2)) from rfl, h]
    have h3 : Polynomial.C (3 : ℕ) = (3 : Polynomial ℕ) := rfl
    have h4 : Polynomial.C (4 : ℕ) = (4 : Polynomial ℕ) := rfl
    rw [h3, h4]
    ring
  have hdeg : (indepPoly G).natDegree = 2 := by
    rw [natDegree_indepPoly, coronaGraph_indepNum, Fintype.card_fin]
  have hc0 : (indepPoly G).coeff 0 = 1 := by
    rw [hpoly]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, zero_ne_one, OfNat.zero_ne_ofNat, ↓reduceIte, add_zero]
  have hc1 : (indepPoly G).coeff 1 = 4 := by
    rw [hpoly]
    have h12 : (1 : ℕ) ≠ 2 := by omega
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Nat.one_ne_zero, ↓reduceIte, zero_add,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow, h12, add_zero]
  have hc2 : (indepPoly G).coeff 2 = 3 := by
    rw [hpoly]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte,
      zero_add, Polynomial.coeff_C_mul_X, OfNat.ofNat_ne_one, Polynomial.coeff_C_mul_X_pow]
  have hpeak1 : StrictPeakAt (indepPoly G) 1 := by
    refine ⟨le_refl 1, by omega, ?_, ?_⟩
    · simp [hc0, hc1]
    · simp [hc1, hc2]
  have hmodes : HasAtLeastLStrictModes (indepPoly G) 1 :=
    ⟨fun _ => 1, fun i => Fin.elim0 i, fun _ => hpeak1, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  exact ⟨hconn, hbip, coronaGraph_isCoronaGraph _, coronaGraph_vwc _, hmodes⟩

/-! ### Section 2: Elementary `ℚ`-Mean, Variance, and Chebyshev Toolkit on `Polynomial ℕ` -/

noncomputable def polyMass (P : Polynomial ℕ) : ℚ := ((P.eval 1 : ℕ) : ℚ)

noncomputable def polyMoment1 (P : Polynomial ℕ) : ℚ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), (k : ℚ) * (P.coeff k : ℚ)

noncomputable def polyMean (P : Polynomial ℕ) : ℚ := polyMoment1 P / polyMass P

noncomputable def polyCentMoment2 (P : Polynomial ℕ) (μ : ℚ) : ℚ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), ((k : ℚ) - μ) ^ 2 * (P.coeff k : ℚ)

noncomputable def polyVar (P : Polynomial ℕ) : ℚ :=
  polyCentMoment2 P (polyMean P) / polyMass P

theorem polyMass_eq_sum (P : Polynomial ℕ) {N : ℕ} (hN : P.natDegree < N) :
    polyMass P = ∑ k ∈ Finset.range N, (P.coeff k : ℚ) := by
  rw [polyMass, Polynomial.eval_eq_sum_range' hN 1]
  simp

theorem sum_range_coeff_eq_of_lt (P : Polynomial ℕ) (f : ℕ → ℚ) {N : ℕ} (hN : P.natDegree < N) :
    ∑ k ∈ Finset.range N, f k * (P.coeff k : ℚ) =
      ∑ k ∈ Finset.range (P.natDegree + 1), f k * (P.coeff k : ℚ) := by
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
  rw [Finset.mem_range] at hk
  have h0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp [h0]

theorem sum_mul_coeff_eq_double (P Q : Polynomial ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ Finset.range ((P * Q).natDegree + 1), f k * ((P * Q).coeff k : ℚ) =
      ∑ i ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (Q.natDegree + 1),
        f (i + j) * (P.coeff i : ℚ) * (Q.coeff j : ℚ) := by
  set N := P.natDegree + Q.natDegree + 1
  have hdeg : (P * Q).natDegree < N := lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
  rw [← sum_range_coeff_eq_of_lt (P * Q) f hdeg]
  have hexpand : ∀ k ∈ Finset.range N,
      f k * ((P * Q).coeff k : ℚ) =
      ∑ x ∈ Finset.antidiagonal k, f (x.1 + x.2) * (P.coeff x.1 : ℚ) * (Q.coeff x.2 : ℚ) := by
    intro k _
    rw [Polynomial.coeff_mul, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal.mp hx, Nat.cast_mul]
    ring
  have hsig :
      ∑ k ∈ Finset.range N, ∑ x ∈ Finset.antidiagonal k, f (x.1 + x.2) * (P.coeff x.1 : ℚ) * (Q.coeff x.2 : ℚ) =
      ∑ p ∈ (Finset.range N).sigma (fun k => Finset.antidiagonal k),
        f (p.2.1 + p.2.2) * (P.coeff p.2.1 : ℚ) * (Q.coeff p.2.2 : ℚ) :=
    (Finset.sum_sigma (Finset.range N) (fun k => Finset.antidiagonal k)
      (fun p => f (p.2.1 + p.2.2) * (P.coeff p.2.1 : ℚ) * (Q.coeff p.2.2 : ℚ))).symm
  rw [Finset.sum_congr rfl hexpand, hsig]
  rw [← Finset.sum_product']
  -- Restrict sigma sum to `x.1 ≤ P.natDegree ∧ x.2 ≤ Q.natDegree` (zero outside!)
  let sig := (Finset.range N).sigma (fun k => Finset.antidiagonal k)
  let goodSig := sig.filter (fun p => p.2.1 < P.natDegree + 1 ∧ p.2.2 < Q.natDegree + 1)
  have hfilt :
      ∑ p ∈ sig, f (p.2.1 + p.2.2) * (P.coeff p.2.1 : ℚ) * (Q.coeff p.2.2 : ℚ) =
      ∑ p ∈ goodSig, f (p.2.1 + p.2.2) * (P.coeff p.2.1 : ℚ) * (Q.coeff p.2.2 : ℚ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
    simp only [goodSig, Finset.mem_filter, not_and, not_lt] at hp
    by_cases h1 : P.natDegree < p.2.1
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt h1]
    · have h2 : Q.natDegree < p.2.2 := by
        have := hp ‹_› (by omega); omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt h2]
  rw [hfilt]
  refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [goodSig, Finset.mem_filter] at hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.2.1, Finset.mem_range.mpr hp.2.2⟩
  · intro p₁ hp₁ p₂ hp₂ h
    have h1 := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₁).1).2
    have h2 := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₂).1).2
    rcases p₁ with ⟨k₁, x₁⟩; rcases p₂ with ⟨k₂, x₂⟩
    dsimp only at h h1 h2
    subst h
    have hk : k₁ = k₂ := h1.symm.trans h2
    subst hk; rfl
  · rintro ⟨i, j⟩ hij
    simp only [Finset.mem_product, Finset.mem_range] at hij
    refine ⟨⟨i + j, (i, j)⟩, ?_, rfl⟩
    simp only [goodSig, sig, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_antidiagonal]
    exact ⟨⟨by omega, trivial⟩, hij.1, hij.2⟩
  · intro _ _; rfl

theorem polyMass_mul (P Q : Polynomial ℕ) : polyMass (P * Q) = polyMass P * polyMass Q := by
  simp [polyMass, Polynomial.eval_mul, Nat.cast_mul]

theorem polyMass_pow (P : Polynomial ℕ) (n : ℕ) : polyMass (P ^ n) = (polyMass P) ^ n := by
  simp [polyMass, Polynomial.eval_pow, Nat.cast_pow]

theorem polyMean_mul {P Q : Polynomial ℕ} (hP : 0 < polyMass P) (hQ : 0 < polyMass Q) :
    polyMean (P * Q) = polyMean P + polyMean Q := by
  have hm1 : polyMoment1 (P * Q) = polyMoment1 P * polyMass Q + polyMass P * polyMoment1 Q := by
    rw [polyMoment1, sum_mul_coeff_eq_double P Q (fun k => (k : ℚ))]
    have h1 : ∀ i ∈ Finset.range (P.natDegree + 1), ∀ j ∈ Finset.range (Q.natDegree + 1),
        ((i + j : ℕ) : ℚ) * (P.coeff i : ℚ) * (Q.coeff j : ℚ) =
        ((i : ℚ) * (P.coeff i : ℚ)) * (Q.coeff j : ℚ) +
        (P.coeff i : ℚ) * ((j : ℚ) * (Q.coeff j : ℚ)) := by
      intro i _ j _; push_cast; ring
    calc ∑ i ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (Q.natDegree + 1),
          ((i + j : ℕ) : ℚ) * (P.coeff i : ℚ) * (Q.coeff j : ℚ)
        = ∑ i ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (Q.natDegree + 1),
            (((i : ℚ) * (P.coeff i : ℚ)) * (Q.coeff j : ℚ) +
             (P.coeff i : ℚ) * ((j : ℚ) * (Q.coeff j : ℚ))) :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h1 i hi j hj
      _ = (∑ i ∈ Finset.range (P.natDegree + 1), (i : ℚ) * (P.coeff i : ℚ)) *
            (∑ j ∈ Finset.range (Q.natDegree + 1), (Q.coeff j : ℚ)) +
          (∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℚ)) *
            (∑ j ∈ Finset.range (Q.natDegree + 1), (j : ℚ) * (Q.coeff j : ℚ)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = polyMoment1 P * polyMass Q + polyMass P * polyMoment1 Q := by
          rw [polyMoment1, polyMoment1, ← polyMass_eq_sum P (Nat.lt_succ_self _),
            ← polyMass_eq_sum Q (Nat.lt_succ_self _)]
  rw [polyMean, polyMean, polyMean, polyMass_mul, hm1]
  have hP0 : polyMass P ≠ 0 := ne_of_gt hP
  have hQ0 : polyMass Q ≠ 0 := ne_of_gt hQ
  field_simp

theorem polyVar_mul {P Q : Polynomial ℕ} (hP : 0 < polyMass P) (hQ : 0 < polyMass Q) :
    polyVar (P * Q) = polyVar P + polyVar Q := by
  have hP0 : polyMass P ≠ 0 := ne_of_gt hP
  have hQ0 : polyMass Q ≠ 0 := ne_of_gt hQ
  have hcentP : ∑ i ∈ Finset.range (P.natDegree + 1), ((i : ℚ) - polyMean P) * (P.coeff i : ℚ) = 0 := by
    have hsplit : ∀ i : ℕ, ((i : ℚ) - polyMean P) * (P.coeff i : ℚ) =
        (i : ℚ) * (P.coeff i : ℚ) - polyMean P * (P.coeff i : ℚ) := fun i => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← polyMass_eq_sum P (Nat.lt_succ_self _)]
    rw [show ∑ x ∈ Finset.range (P.natDegree + 1), (x : ℚ) * (P.coeff x : ℚ) = polyMoment1 P from rfl,
      polyMean]
    field_simp
    ring
  have hcentQ : ∑ j ∈ Finset.range (Q.natDegree + 1), ((j : ℚ) - polyMean Q) * (Q.coeff j : ℚ) = 0 := by
    have hsplit : ∀ j : ℕ, ((j : ℚ) - polyMean Q) * (Q.coeff j : ℚ) =
        (j : ℚ) * (Q.coeff j : ℚ) - polyMean Q * (Q.coeff j : ℚ) := fun j => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← polyMass_eq_sum Q (Nat.lt_succ_self _)]
    rw [show ∑ x ∈ Finset.range (Q.natDegree + 1), (x : ℚ) * (Q.coeff x : ℚ) = polyMoment1 Q from rfl,
      polyMean]
    field_simp
    ring
  have hm2 : polyCentMoment2 (P * Q) (polyMean (P * Q)) =
      polyCentMoment2 P (polyMean P) * polyMass Q + polyMass P * polyCentMoment2 Q (polyMean Q) := by
    rw [polyMean_mul hP hQ, polyCentMoment2,
      sum_mul_coeff_eq_double P Q (fun k => ((k : ℚ) - (polyMean P + polyMean Q)) ^ 2)]
    have h1 : ∀ i j : ℕ,
        (((i + j : ℕ) : ℚ) - (polyMean P + polyMean Q)) ^ 2 * (P.coeff i : ℚ) * (Q.coeff j : ℚ) =
        (((i : ℚ) - polyMean P) ^ 2 * (P.coeff i : ℚ)) * (Q.coeff j : ℚ) +
        2 * (((i : ℚ) - polyMean P) * (P.coeff i : ℚ)) * (((j : ℚ) - polyMean Q) * (Q.coeff j : ℚ)) +
        (P.coeff i : ℚ) * (((j : ℚ) - polyMean Q) ^ 2 * (Q.coeff j : ℚ)) := by
      intro i j; push_cast; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hcentQ]
    simp only [mul_zero, add_zero]
    rw [← polyMass_eq_sum P (Nat.lt_succ_self _), ← polyMass_eq_sum Q (Nat.lt_succ_self _)]
    rfl
  rw [polyVar, polyVar, polyVar, polyMass_mul, hm2]
  field_simp

theorem polyMean_one : polyMean 1 = 0 := by
  simp [polyMean, polyMoment1, polyMass]

theorem polyVar_one : polyVar 1 = 0 := by
  simp [polyVar, polyCentMoment2, polyMean_one, polyMass]

theorem polyMean_pow {P : Polynomial ℕ} (hP : 0 < polyMass P) (n : ℕ) :
    polyMean (P ^ n) = (n : ℚ) * polyMean P := by
  induction n with
  | zero => simp [polyMean_one]
  | succ n ih =>
    rw [pow_succ, polyMean_mul (by rw [polyMass_pow]; exact pow_pos hP n) hP, ih]
    push_cast; ring

theorem polyVar_pow {P : Polynomial ℕ} (hP : 0 < polyMass P) (n : ℕ) :
    polyVar (P ^ n) = (n : ℚ) * polyVar P := by
  induction n with
  | zero => simp [polyVar_one]
  | succ n ih =>
    rw [pow_succ, polyVar_mul (by rw [polyMass_pow]; exact pow_pos hP n) hP, ih]
    push_cast; ring

theorem polyVar_nonneg {P : Polynomial ℕ} (hP : 0 < polyMass P) : 0 ≤ polyVar P := by
  rw [polyVar]
  refine div_nonneg ?_ (le_of_lt hP)
  refine Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Elementary Chebyshev single-coefficient upper bound over `ℚ`. -/
theorem chebyshev_single {P : Polynomial ℕ} (hP : 0 < polyMass P) {k : ℕ} {t : ℚ}
    (ht : 0 < t) (hdist : t ≤ |(k : ℚ) - polyMean P|) :
    (P.coeff k : ℚ) ≤ (polyVar P / t ^ 2) * polyMass P := by
  by_cases hk : k < P.natDegree + 1
  · have hsq : t ^ 2 ≤ ((k : ℚ) - polyMean P) ^ 2 := by
      rw [← sq_abs ((k : ℚ) - polyMean P)]
      exact pow_le_pow_left₀ (le_of_lt ht) hdist 2
    have hterm : t ^ 2 * (P.coeff k : ℚ) ≤ polyCentMoment2 P (polyMean P) := by
      calc t ^ 2 * (P.coeff k : ℚ)
          ≤ ((k : ℚ) - polyMean P) ^ 2 * (P.coeff k : ℚ) :=
            mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
        _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), ((j : ℚ) - polyMean P) ^ 2 * (P.coeff j : ℚ) :=
            Finset.single_le_sum (f := fun j : ℕ => ((j : ℚ) - polyMean P) ^ 2 * (P.coeff j : ℚ))
              (fun j _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
              (Finset.mem_range.mpr hk)
    have hvar_eq : polyCentMoment2 P (polyMean P) = polyVar P * polyMass P := by
      rw [polyVar, div_mul_cancel₀ _ (ne_of_gt hP)]
    rw [hvar_eq] at hterm
    have ht2 : 0 < t ^ 2 := pow_pos ht 2
    calc (P.coeff k : ℚ)
        = (t ^ 2 * (P.coeff k : ℚ)) / t ^ 2 := by field_simp
      _ ≤ (polyVar P * polyMass P) / t ^ 2 := div_le_div_of_nonneg_right hterm (le_of_lt ht2)
      _ = (polyVar P / t ^ 2) * polyMass P := by ring
  · have h0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0, Nat.cast_zero]
    exact mul_nonneg (div_nonneg (polyVar_nonneg hP) (sq_nonneg t)) (le_of_lt hP)

/-- Elementary Chebyshev + Pigeonhole peak lower bound over `ℚ`:
    if `4 * polyVar P ≤ R^2`, there exists `a ≤ P.natDegree` with `|a - μ| < R` and
    `P.coeff a ≥ (3 / (4 * (2*R + 1))) * polyMass P`. -/
theorem chebyshev_peak {P : Polynomial ℕ} (hP : 0 < polyMass P) {R : ℕ}
    (hR : 1 ≤ R) (hvar : 4 * polyVar P ≤ (R : ℚ) ^ 2) :
    ∃ a : ℕ, a ≤ P.natDegree ∧ |(a : ℚ) - polyMean P| < (R : ℚ) ∧
      (3 : ℚ) / (4 * (2 * (R : ℚ) + 1)) * polyMass P ≤ (P.coeff a : ℚ) := by
  classical
  let all := Finset.range (P.natDegree + 1)
  let win := all.filter (fun k : ℕ => |(k : ℚ) - polyMean P| < (R : ℚ))
  let out := all.filter (fun k : ℕ => ¬ (|(k : ℚ) - polyMean P| < (R : ℚ)))
  have hRpos : (0 : ℚ) < (R : ℚ) := by exact_mod_cast (show 0 < R by omega)
  have hR2pos : (0 : ℚ) < (R : ℚ) ^ 2 := pow_pos hRpos 2
  have hout_sum : ∑ k ∈ out, (P.coeff k : ℚ) ≤ (1 / 4 : ℚ) * polyMass P := by
    have h1 : (R : ℚ) ^ 2 * ∑ k ∈ out, (P.coeff k : ℚ) ≤ polyCentMoment2 P (polyMean P) := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ out, (R : ℚ) ^ 2 * (P.coeff k : ℚ)
          ≤ ∑ k ∈ out, ((k : ℚ) - polyMean P) ^ 2 * (P.coeff k : ℚ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hge : (R : ℚ) ≤ |(k : ℚ) - polyMean P| := not_lt.mp (Finset.mem_filter.mp hk).2
            have hsq : (R : ℚ) ^ 2 ≤ ((k : ℚ) - polyMean P) ^ 2 := by
              rw [← sq_abs ((k : ℚ) - polyMean P)]
              exact pow_le_pow_left₀ (le_of_lt hRpos) hge 2
            exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
        _ ≤ ∑ k ∈ all, ((k : ℚ) - polyMean P) ^ 2 * (P.coeff k : ℚ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    have hvar_eq : polyCentMoment2 P (polyMean P) = polyVar P * polyMass P := by
      rw [polyVar, div_mul_cancel₀ _ (ne_of_gt hP)]
    rw [hvar_eq] at h1
    have h2 : (R : ℚ) ^ 2 * ∑ k ∈ out, (P.coeff k : ℚ) ≤ ((R : ℚ) ^ 2 / 4) * polyMass P :=
      le_trans h1 (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hP))
    nlinarith
  have hsplit : ∑ k ∈ win, (P.coeff k : ℚ) + ∑ k ∈ out, (P.coeff k : ℚ) = polyMass P := by
    rw [Finset.sum_filter_add_sum_filter_not, ← polyMass_eq_sum P (Nat.lt_succ_self _)]
  have hwin_sum : (3 / 4 : ℚ) * polyMass P ≤ ∑ k ∈ win, (P.coeff k : ℚ) := by linarith
  have hwin_ne : win.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hwin_sum
    linarith
  obtain ⟨amin, hamin_mem, hamin_le⟩ := Finset.exists_min_image win id hwin_ne
  have hwin_sub : win ⊆ Finset.Ico amin (amin + 2 * R) := by
    intro k hk
    rw [Finset.mem_Ico]
    refine ⟨hamin_le k hk, ?_⟩
    have h1 : |(k : ℚ) - polyMean P| < (R : ℚ) := (Finset.mem_filter.mp hk).2
    have h2 : |(amin : ℚ) - polyMean P| < (R : ℚ) := (Finset.mem_filter.mp hamin_mem).2
    have hlt_q : (k : ℚ) < (amin : ℚ) + 2 * (R : ℚ) := by
      have h1' := (abs_lt.mp h1).2
      have h2' := (abs_lt.mp h2).1
      linarith
    exact_mod_cast hlt_q
  have hwin_card : win.card ≤ 2 * R + 1 := by
    have hle := Finset.card_le_card hwin_sub
    rw [Nat.card_Ico] at hle
    omega
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image win (fun k => P.coeff k) hwin_ne
  have hsum_le : ∑ k ∈ win, (P.coeff k : ℚ) ≤ (win.card : ℚ) * (P.coeff a : ℚ) := by
    calc ∑ k ∈ win, (P.coeff k : ℚ)
        ≤ ∑ _k ∈ win, (P.coeff a : ℚ) :=
          Finset.sum_le_sum fun k hk => by exact_mod_cast ha_max k hk
      _ = (win.card : ℚ) * (P.coeff a : ℚ) := by simp
  have hcard_q : (win.card : ℚ) ≤ 2 * (R : ℚ) + 1 := by exact_mod_cast hwin_card
  have hden_pos : (0 : ℚ) < 2 * (R : ℚ) + 1 := by linarith
  have ha_ge : (3 : ℚ) / (4 * (2 * (R : ℚ) + 1)) * polyMass P ≤ (P.coeff a : ℚ) := by
    have hle1 : (3 / 4 : ℚ) * polyMass P ≤ (2 * (R : ℚ) + 1) * (P.coeff a : ℚ) :=
      le_trans hwin_sum (le_trans hsum_le (mul_le_mul_of_nonneg_right hcard_q (Nat.cast_nonneg _)))
    have h1 : ((3 / 4 : ℚ) * polyMass P) / (2 * (R : ℚ) + 1) ≤ (P.coeff a : ℚ) := by
      rw [div_le_iff₀ hden_pos]
      linarith
    calc (3 : ℚ) / (4 * (2 * (R : ℚ) + 1)) * polyMass P
        = ((3 / 4 : ℚ) * polyMass P) / (2 * (R : ℚ) + 1) := by field_simp
      _ ≤ (P.coeff a : ℚ) := h1
  have ha_all := Finset.mem_filter.mp ha_mem
  exact ⟨a, Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_all.1), ha_all.2, ha_ge⟩

/-! ### Section 3: Exact Mean & Variance of the Four Building-Block Polynomials -/

/-- `kcc4Poly = 1 + 8X + 12X² + 8X³ + 2X⁴` (`= 2(1 + X)⁴ - 1`), natively in `ℕ[X]`. -/
noncomputable def kcc4Poly : Polynomial ℕ :=
  1 + Polynomial.C 8 * Polynomial.X + Polynomial.C 12 * Polynomial.X ^ 2 +
  Polynomial.C 8 * Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X ^ 4

theorem kcc4Poly_add_one : kcc4Poly + 1 = 2 * (1 + Polynomial.X : Polynomial ℕ) ^ 4 := by
  dsimp only [kcc4Poly]
  have h8 : Polynomial.C (8 : ℕ) = (8 : Polynomial ℕ) := rfl
  have h12 : Polynomial.C (12 : ℕ) = (12 : Polynomial ℕ) := rfl
  have h2 : Polynomial.C (2 : ℕ) = (2 : Polynomial ℕ) := rfl
  rw [h8, h12, h2]
  ring

theorem eval_kcc4Poly (x : ℕ) : kcc4Poly.eval x = 2 * (1 + x) ^ 4 - 1 := by
  have h := congrArg (Polynomial.eval x) kcc4Poly_add_one
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_X] at h
  omega

/-- Exact mean and variance bounds for `(1 + X)`, `(1 + 2X)`, `kcc4Poly`, and `K₁₀ ∘ K₁`. -/
theorem coeff_one_add_X (k : ℕ) :
    (1 + Polynomial.X : Polynomial ℕ).coeff k = if k = 0 then 1 else if k = 1 then 1 else 0 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
  split_ifs <;> omega

theorem coeff_one_add_two_X (k : ℕ) :
    (1 + 2 * Polynomial.X : Polynomial ℕ).coeff k = if k = 0 then 1 else if k = 1 then 2 else 0 := by
  rw [show (2 : Polynomial ℕ) * Polynomial.X = Polynomial.C 2 * Polynomial.X from rfl]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
  split_ifs <;> omega

theorem coeff_one_add_eleven_X (k : ℕ) :
    (1 + Polynomial.C 11 * Polynomial.X : Polynomial ℕ).coeff k =
      if k = 0 then 1 else if k = 1 then 11 else 0 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
  split_ifs <;> omega

theorem coeff_kcc4Poly (k : ℕ) :
    kcc4Poly.coeff k = match k with | 0 => 1 | 1 => 8 | 2 => 12 | 3 => 8 | 4 => 2 | _ => 0 := by
  dsimp only [kcc4Poly]
  match k with
  | 0 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, zero_ne_one, OfNat.zero_ne_ofNat, ↓reduceIte, add_zero]
  | 1 =>
    have h12 : (1 : ℕ) ≠ 2 := by omega
    have h13 : (1 : ℕ) ≠ 3 := by omega
    have h14 : (1 : ℕ) ≠ 4 := by omega
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Nat.one_ne_zero, ↓reduceIte, zero_add,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow, h12, h13, h14, add_zero]
  | 2 =>
    have h23 : (2 : ℕ) ≠ 3 := by omega
    have h24 : (2 : ℕ) ≠ 4 := by omega
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte,
      zero_add, Polynomial.coeff_C_mul_X, OfNat.ofNat_ne_one, Polynomial.coeff_C_mul_X_pow,
      h23, h24, add_zero]
  | 3 =>
    have h32 : (3 : ℕ) ≠ 2 := by omega
    have h34 : (3 : ℕ) ≠ 4 := by omega
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte,
      zero_add, Polynomial.coeff_C_mul_X, OfNat.ofNat_ne_one, Polynomial.coeff_C_mul_X_pow,
      h32, h34, add_zero]
  | 4 =>
    have h42 : (4 : ℕ) ≠ 2 := by omega
    have h43 : (4 : ℕ) ≠ 3 := by omega
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte,
      zero_add, Polynomial.coeff_C_mul_X, OfNat.ofNat_ne_one, Polynomial.coeff_C_mul_X_pow,
      h42, h43, add_zero]
  | k + 5 =>
    have h0 : k + 5 ≠ 0 := by omega
    have h1 : k + 5 ≠ 1 := by omega
    have h2 : k + 5 ≠ 2 := by omega
    have h3 : k + 5 ≠ 3 := by omega
    have h4 : k + 5 ≠ 4 := by omega
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, h0, h1, h2, h3, h4, ↓reduceIte, add_zero]

theorem natDegree_one_add_two_X : (1 + 2 * Polynomial.X : Polynomial ℕ).natDegree = 1 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_one_add_two_X]
    split_ifs <;> omega
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_one_add_two_X]; norm_num

theorem natDegree_one_add_eleven_X : (1 + Polynomial.C 11 * Polynomial.X : Polynomial ℕ).natDegree = 1 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_one_add_eleven_X]
    split_ifs <;> omega
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_one_add_eleven_X]; norm_num

theorem natDegree_kcc4Poly : kcc4Poly.natDegree = 4 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 5 := ⟨N - 5, by omega⟩
    exact coeff_kcc4Poly (m + 5)
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_kcc4Poly 4]; decide

theorem stats_one_add_X :
    polyMass (1 + Polynomial.X) = 2 ∧
    polyMean (1 + Polynomial.X) = 1 / 2 ∧
    polyVar (1 + Polynomial.X) ≤ 1 := by
  have hdeg : (1 + Polynomial.X : Polynomial ℕ).natDegree = 1 := by
    rw [add_comm]; exact Polynomial.natDegree_X_add_C 1
  have hmass : polyMass (1 + Polynomial.X) = 2 := by
    simp [polyMass]
  have hmom : polyMoment1 (1 + Polynomial.X) = 1 := by
    rw [polyMoment1, hdeg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_one_add_X]
    norm_num
  have hmean : polyMean (1 + Polynomial.X) = 1 / 2 := by
    rw [polyMean, hmom, hmass]
  have hvar : polyVar (1 + Polynomial.X) ≤ 1 := by
    rw [polyVar, hmean, hmass, polyCentMoment2, hdeg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_one_add_X]
    norm_num
  exact ⟨hmass, hmean, hvar⟩

theorem stats_one_add_two_X :
    polyMass (1 + 2 * Polynomial.X) = 3 ∧
    polyMean (1 + 2 * Polynomial.X) = 2 / 3 ∧
    polyVar (1 + 2 * Polynomial.X) ≤ 1 := by
  have hdeg := natDegree_one_add_two_X
  have hmass : polyMass (1 + 2 * Polynomial.X) = 3 := by
    simp [polyMass]
  have hmom : polyMoment1 (1 + 2 * Polynomial.X) = 2 := by
    rw [polyMoment1, hdeg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_one_add_two_X]
    norm_num
  have hmean : polyMean (1 + 2 * Polynomial.X) = 2 / 3 := by
    rw [polyMean, hmom, hmass]
  have hvar : polyVar (1 + 2 * Polynomial.X) ≤ 1 := by
    rw [polyVar, hmean, hmass, polyCentMoment2, hdeg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_one_add_two_X]
    norm_num
  exact ⟨hmass, hmean, hvar⟩

theorem stats_kcc4Poly :
    polyMass kcc4Poly = 31 ∧
    polyMean kcc4Poly = 2 + 2 / 31 ∧
    polyVar kcc4Poly ≤ 16 := by
  have hdeg := natDegree_kcc4Poly
  have hmass : polyMass kcc4Poly = 31 := by
    rw [polyMass, eval_kcc4Poly]; norm_num
  have hmom : polyMoment1 kcc4Poly = 64 := by
    rw [polyMoment1, hdeg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_kcc4Poly]
    norm_num
  have hmean : polyMean kcc4Poly = 2 + 2 / 31 := by
    rw [polyMean, hmom, hmass]; norm_num
  have hvar : polyVar kcc4Poly ≤ 16 := by
    rw [polyVar, hmean, hmass, polyCentMoment2, hdeg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_kcc4Poly]
    norm_num
  exact ⟨hmass, hmean, hvar⟩

theorem stats_one_add_eleven_X :
    polyMass (1 + Polynomial.C 11 * Polynomial.X) = 12 ∧
    polyMean (1 + Polynomial.C 11 * Polynomial.X) = 11 / 12 ∧
    polyVar (1 + Polynomial.C 11 * Polynomial.X) ≤ 1 := by
  have hdeg := natDegree_one_add_eleven_X
  have hmass : polyMass (1 + Polynomial.C 11 * Polynomial.X) = 12 := by
    simp [polyMass]
  have hmom : polyMoment1 (1 + Polynomial.C 11 * Polynomial.X) = 11 := by
    rw [polyMoment1, hdeg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_one_add_eleven_X]
    norm_num
  have hmean : polyMean (1 + Polynomial.C 11 * Polynomial.X) = 11 / 12 := by
    rw [polyMean, hmom, hmass]
  have hvar : polyVar (1 + Polynomial.C 11 * Polynomial.X) ≤ 1 := by
    rw [polyVar, hmean, hmass, polyCentMoment2, hdeg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_one_add_eleven_X]
    norm_num
  exact ⟨hmass, hmean, hvar⟩

/-- Exact stats for `I(K₁₀ ∘ K₁; x) = (1 + X)^9 * (1 + 11 X)`: mass `6 * 2^10`, mean `5 + 5/12`, var `≤ 10`. -/
noncomputable def coronaK10Poly : Polynomial ℕ :=
  (1 + Polynomial.X) ^ 9 * (1 + Polynomial.C 11 * Polynomial.X)

theorem stats_coronaK10Poly :
    polyMass coronaK10Poly = 6 * 2 ^ 10 ∧
    polyMean coronaK10Poly = 5 + 5 / 12 ∧
    polyVar coronaK10Poly ≤ 10 := by
  have h1 := stats_one_add_X
  have h2 := stats_one_add_eleven_X
  have hm1 : 0 < polyMass (1 + Polynomial.X) := by linarith [h1.1]
  have hm2 : 0 < polyMass (1 + Polynomial.C 11 * Polynomial.X) := by linarith [h2.1]
  have hm1p : 0 < polyMass ((1 + Polynomial.X) ^ 9) := by
    rw [polyMass_pow]; exact pow_pos hm1 9
  refine ⟨?_, ?_, ?_⟩
  · rw [coronaK10Poly, polyMass_mul, polyMass_pow, h1.1, h2.1]; norm_num
  · rw [coronaK10Poly, polyMean_mul hm1p hm2, polyMean_pow hm1 9, h1.2.1, h2.2.1]; norm_num
  · rw [coronaK10Poly, polyVar_mul hm1p hm2, polyVar_pow hm1 9]
    have hv1 := h1.2.2; have hv2 := h2.2.2
    push_cast; linarith

/-! ### Section 4: Unified Abstract Separated-Mixture + Tie-Breaking Theorem -/

/-- If a 1-parameter Ferrers family `P(t) = P(0) + C t * X^2 * (1 + X)^(m' - 2)` (even `m' ≥ 4`)
    has `L` separated peak indices `a j` strictly dominating consecutive boundary indices `b j`,
    `b (j + 1)` uniformly for all `t ≤ Tmax` (`Tmax > m'`), then some `t^* ≤ Tmax` gives
    `HasAtLeastLStrictModes (P t^*) L`. -/
theorem exists_strict_modes_of_separated_ferrers {L m' Tmax : ℕ}
    (hL : 2 ≤ L) (hm' : 4 ≤ m') (heven : Even (m' - 2)) (hT : m' < Tmax)
    (P : ℕ → Polynomial ℕ)
    (hdeg : ∀ t ≤ Tmax, (P t).natDegree = m')
    (h0 : (P 0).coeff 0 = 1) (h1 : (P 0).coeff 1 = 2 * m')
    (hshift : ∀ t ≤ Tmax, P t = P 0 + Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2))
    (a : Fin L → ℕ) (b : Fin (L + 1) → ℕ)
    (_hb0 : b ⟨0, by omega⟩ = 0) (hbL : b ⟨L, by omega⟩ = m')
    (hord : ∀ j : Fin L, b ⟨j.val, by omega⟩ < a j ∧ a j < b ⟨j.val + 1, by omega⟩)
    (hsep : ∀ t ≤ Tmax, ∀ j : Fin L,
      (P t).coeff (b ⟨j.val, by omega⟩) < (P t).coeff (a j) ∧
      (P t).coeff (b ⟨j.val + 1, by omega⟩) < (P t).coeff (a j)) :
    ∃ t : ℕ, t ≤ Tmax ∧ HasAtLeastLStrictModes (P t) L := by
  obtain ⟨t, ht_le, hnotie⟩ := exists_tie_free_ferrers_t (P 0) h0 h1 hm' heven hT
  have hPt : P t = P 0 + Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2) :=
    hshift t ht_le
  rw [← hPt] at hnotie
  have hdeg_t : (P t).natDegree = m' := hdeg t ht_le
  -- Check `b` is strictly increasing and bounded by `m'`
  have hstep : ∀ k (hk : k < L), b ⟨k, by omega⟩ < b ⟨k + 1, by omega⟩ := fun k hk =>
    lt_trans (hord ⟨k, hk⟩).1 (hord ⟨k, hk⟩).2
  have hb_mono : ∀ i j : Fin (L + 1), i.val ≤ j.val → b i ≤ b j := by
    intro i j hij
    induction hdiff : j.val - i.val generalizing i j with
    | zero =>
      have : i = j := Fin.ext (by omega)
      subst this; exact le_refl _
    | succ d ih =>
      have hlt : i.val < L := by omega
      have h1 := hstep i.val hlt
      have h2 := ih ⟨i.val + 1, by omega⟩ j (by change i.val + 1 ≤ j.val; omega) (by change j.val - (i.val + 1) = d; omega)
      have heq_i : (⟨i.val, by omega⟩ : Fin (L + 1)) = i := Fin.ext rfl
      rw [heq_i] at h1
      exact le_trans (le_of_lt h1) h2
  have hb_le_m' : ∀ i : Fin (L + 1), b i ≤ m' := fun i =>
    hbL ▸ hb_mono i ⟨L, by omega⟩ (by dsimp; omega)
  -- For each `j : Fin L`, pick `pk j` maximizing `(P t).coeff` on `Icc (b j) (b (j + 1))`
  have hex_pk : ∀ j : Fin L,
      ∃ k : ℕ, b ⟨j.val, by omega⟩ < k ∧ k < b ⟨j.val + 1, by omega⟩ ∧
        StrictPeakAt (P t) k ∧
        (P t).coeff (b ⟨j.val, by omega⟩) < (P t).coeff k ∧
        (P t).coeff (b ⟨j.val + 1, by omega⟩) < (P t).coeff k := by
    intro j
    let lo := b ⟨j.val, by omega⟩
    let hi := b ⟨j.val + 1, by omega⟩
    have hlo_hi : lo < hi := lt_trans (hord j).1 (hord j).2
    have hne : (Finset.Icc lo hi).Nonempty := ⟨a j, Finset.mem_Icc.mpr ⟨le_of_lt (hord j).1, le_of_lt (hord j).2⟩⟩
    obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image (Finset.Icc lo hi) (fun x => (P t).coeff x) hne
    obtain ⟨hlo_le, hhi_le⟩ := Finset.mem_Icc.mp hk_mem
    have ha_mem : a j ∈ Finset.Icc lo hi :=
      Finset.mem_Icc.mpr ⟨le_of_lt (hord j).1, le_of_lt (hord j).2⟩
    have hge_a : (P t).coeff (a j) ≤ (P t).coeff k := hk_max (a j) ha_mem
    have hgt_lo : (P t).coeff lo < (P t).coeff k := lt_of_lt_of_le (hsep t ht_le j).1 hge_a
    have hgt_hi : (P t).coeff hi < (P t).coeff k := lt_of_lt_of_le (hsep t ht_le j).2 hge_a
    have hk_gt_lo : lo < k := lt_of_le_of_ne hlo_le (fun h => ne_of_lt hgt_lo (congrArg _ h))
    have hk_lt_hi : k < hi := lt_of_le_of_ne hhi_le (fun h => ne_of_lt hgt_hi (congrArg _ h.symm))
    have hhi_le_m' : hi ≤ m' := hb_le_m' ⟨j.val + 1, by omega⟩
    have hk1_le : (P t).coeff (k - 1) ≤ (P t).coeff k :=
      hk_max (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hk2_le : (P t).coeff (k + 1) ≤ (P t).coeff k :=
      hk_max (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hneL : (P t).coeff k ≠ (P t).coeff (k - 1) := hnotie k (by omega) (by omega)
    have hneR : (P t).coeff (k + 1) ≠ (P t).coeff k := by
      have := hnotie (k + 1) (by omega) (by omega)
      simpa using this
    exact ⟨k, hk_gt_lo, hk_lt_hi, ⟨by omega, by omega, by omega, by omega⟩, hgt_lo, hgt_hi⟩
  let peaks : Fin L → ℕ := fun j => Classical.choose (hex_pk j)
  have hpeaks_spec : ∀ j : Fin L,
      b ⟨j.val, by omega⟩ < peaks j ∧ peaks j < b ⟨j.val + 1, by omega⟩ ∧
      StrictPeakAt (P t) (peaks j) ∧
      (P t).coeff (b ⟨j.val, by omega⟩) < (P t).coeff (peaks j) ∧
      (P t).coeff (b ⟨j.val + 1, by omega⟩) < (P t).coeff (peaks j) :=
    fun j => Classical.choose_spec (hex_pk j)
  -- For each `j : Fin (L - 1)`, pick `dp j` minimizing `(P t).coeff` on `Icc (peaks j) (peaks (j + 1))`
  have hex_dp : ∀ j : Fin (L - 1),
      ∃ d : ℕ, peaks ⟨j.val, by omega⟩ < d ∧ d < peaks ⟨j.val + 1, by omega⟩ ∧
        StrictDipAt (P t) d := by
    intro j
    let pL := peaks ⟨j.val, by omega⟩
    let pR := peaks ⟨j.val + 1, by omega⟩
    let mid := b ⟨j.val + 1, by omega⟩
    have hspecL := hpeaks_spec ⟨j.val, by omega⟩
    have hspecR := hpeaks_spec ⟨j.val + 1, by omega⟩
    have hpL_mid : pL < mid := hspecL.2.1
    have hmid_pR : mid < pR := hspecR.1
    have hne : (Finset.Icc pL pR).Nonempty :=
      ⟨mid, Finset.mem_Icc.mpr ⟨le_of_lt hpL_mid, le_of_lt hmid_pR⟩⟩
    obtain ⟨d, hd_mem, hd_min⟩ := Finset.exists_min_image (Finset.Icc pL pR) (fun x => (P t).coeff x) hne
    obtain ⟨hpL_le, hpR_le⟩ := Finset.mem_Icc.mp hd_mem
    have hmid_mem : mid ∈ Finset.Icc pL pR :=
      Finset.mem_Icc.mpr ⟨le_of_lt hpL_mid, le_of_lt hmid_pR⟩
    have hle_mid : (P t).coeff d ≤ (P t).coeff mid := hd_min mid hmid_mem
    have hlt_pL : (P t).coeff d < (P t).coeff pL := lt_of_le_of_lt hle_mid hspecL.2.2.2.2
    have hlt_pR : (P t).coeff d < (P t).coeff pR := lt_of_le_of_lt hle_mid hspecR.2.2.2.1
    have hd_gt_pL : pL < d := lt_of_le_of_ne hpL_le (fun h => ne_of_lt hlt_pL (congrArg _ h.symm))
    have hd_lt_pR : d < pR := lt_of_le_of_ne hpR_le (fun h => ne_of_lt hlt_pR (congrArg _ h))
    have hpR_lt_m' : pR < m' := hspecR.2.2.1.2.1.trans_eq hdeg_t
    have hd1_le : (P t).coeff d ≤ (P t).coeff (d - 1) :=
      hd_min (d - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hd2_le : (P t).coeff d ≤ (P t).coeff (d + 1) :=
      hd_min (d + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hneL : (P t).coeff d ≠ (P t).coeff (d - 1) := hnotie d (by omega) (by omega)
    have hneR : (P t).coeff (d + 1) ≠ (P t).coeff d := by
      have := hnotie (d + 1) (by omega) (by omega)
      simpa using this
    exact ⟨d, hd_gt_pL, hd_lt_pR, ⟨by omega, by omega, by omega, by omega⟩⟩
  let dips : Fin (L - 1) → ℕ := fun j => Classical.choose (hex_dp j)
  have hdips_spec : ∀ j : Fin (L - 1),
      peaks ⟨j.val, by omega⟩ < dips j ∧ dips j < peaks ⟨j.val + 1, by omega⟩ ∧
      StrictDipAt (P t) (dips j) :=
    fun j => Classical.choose_spec (hex_dp j)
  exact ⟨t, ht_le, peaks, dips,
    fun j => (hpeaks_spec j).2.2.1,
    fun j => (hdips_spec j).2.2,
    fun j => ⟨(hdips_spec j).1, (hdips_spec j).2.1⟩⟩

/-! ### Section 5: General `(L + 1)`-Layer Bipartite Preorder Chain & Corona Join -/

/-- Vertex index for the `(L + 1)`-layer bipartite preorder chain `G₁ → ⋯ → G_L → H_t`,
    where `G_j = p_j K_{4,4} ∪ q_j K_2` and `H_t = ferrersVWC d₁ d₂ t`. -/
abbrev BipLIdx (L : ℕ) (p q : Fin L → ℕ) (d₁ d₂ : ℕ) :=
  ((j : Fin L) × ((Fin (p j) × Fin 4) ⊕ Fin (q j))) ⊕ FerrersIdx d₁ d₂

/-- Preorder `D` on `BipLIdx`: twin classes within each layer, all arcs from lower to higher layers,
    and `ferrersRel d₁ d₂ t` inside the final Ferrers layer. -/
def bipLD {L : ℕ} {p q : Fin L → ℕ} {d₁ d₂ : ℕ} (t : ℕ) :
    BipLIdx L p q d₁ d₂ → BipLIdx L p q d₁ d₂ → Prop
  | Sum.inl ⟨j₁, v₁⟩, Sum.inl ⟨j₂, v₂⟩ =>
    j₁.val < j₂.val ∨
    (∃ h : j₁ = j₂,
      match h ▸ v₁, v₂ with
      | Sum.inl (a₁, _), Sum.inl (a₂, _) => a₁ = a₂
      | Sum.inr k₁, Sum.inr k₂ => k₁ = k₂
      | _, _ => False)
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr u₁, Sum.inr u₂ => ferrersRel d₁ d₂ t u₁ u₂
  | Sum.inr _, Sum.inl _ => False

def bipLChain (L : ℕ) (p q : Fin L → ℕ) (d₁ d₂ t : ℕ) :
    SimpleGraph (BipLIdx L p q d₁ d₂ × Bool) :=
  vwcGraph (bipLD t) ⊥

private theorem bipLD_refl {L : ℕ} {p q : Fin L → ℕ} {d₁ d₂ t : ℕ}
    (u : BipLIdx L p q d₁ d₂) : bipLD t u u := by
  rcases u with ⟨j, ⟨a, _⟩ | k⟩ | f
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact ferrersRel_refl d₁ d₂ t f

private theorem bipLD_trans {L : ℕ} {p q : Fin L → ℕ} {d₁ d₂ t : ℕ}
    (u v w : BipLIdx L p q d₁ d₂) (h1 : bipLD t u v) (h2 : bipLD t v w) :
    bipLD t u w := by
  rcases u with ⟨j₁, v₁⟩ | f₁ <;>
  rcases v with ⟨j₂, v₂⟩ | f₂ <;>
  rcases w with ⟨j₃, v₃⟩ | f₃
  · rcases h1 with hlt1 | ⟨rfl, heq1⟩ <;> rcases h2 with hlt2 | ⟨rfl, heq2⟩
    · exact Or.inl (lt_trans hlt1 hlt2)
    · exact Or.inl hlt1
    · exact Or.inl hlt2
    · right; refine ⟨rfl, ?_⟩
      rcases v₁ with ⟨a₁, _⟩ | k₁ <;> rcases v₂ with ⟨a₂, _⟩ | k₂ <;> rcases v₃ with ⟨a₃, _⟩ | k₃ <;>
        first | exact heq1.elim | exact heq2.elim | exact heq1.trans heq2
  · trivial
  · exact h2.elim
  · trivial
  · exact h1.elim
  · exact h1.elim
  · exact h2.elim
  · exact ferrersRel_trans d₁ d₂ t f₁ f₂ f₃ h1 h2

theorem bipLChain_vwc (L : ℕ) (p q : Fin L → ℕ) (d₁ d₂ t : ℕ) :
    IsVeryWellCovered (bipLChain L p q d₁ d₂ t) :=
  vwcGraph_vwc _ ⊥ bipLD_refl bipLD_trans (fun _ _ _ h => h) (fun _ _ _ h _ => h)

theorem bipLChain_bipartite (L : ℕ) (p q : Fin L → ℕ) (d₁ d₂ t : ℕ) :
    (bipLChain L p q d₁ d₂ t).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v.2 then (1 : Fin 2) else (0 : Fin 2)) ?_⟩
  rintro ⟨_, bu⟩ ⟨_, bv⟩ hadj
  cases bu <;> cases bv <;> first | exact hadj.elim | simp

theorem bipLChain_indepNum (L : ℕ) (p q : Fin L → ℕ) (d₁ d₂ t : ℕ) :
    (bipLChain L p q d₁ d₂ t).indepNum = (∑ j : Fin L, (4 * p j + q j)) + (d₁ + d₂) := by
  have h := vwcGraph_indepNum (bipLD (L := L) (p := p) (q := q) (d₁ := d₁) (d₂ := d₂) t) ⊥
    bipLD_refl bipLD_trans (fun _ _ _ h => h) (fun _ _ _ h _ => h)
  rw [bipLChain, h, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem bipLChain_connected {L : ℕ} {p q : Fin L → ℕ} {d₁ d₂ t : ℕ}
    (hL : 1 ≤ L) (hp0 : 1 ≤ p ⟨0, hL⟩) (hd1 : 1 ≤ d₁) :
    (bipLChain L p q d₁ d₂ t).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let u0 : BipLIdx L p q d₁ d₂ := Sum.inl ⟨⟨0, hL⟩, Sum.inl (⟨0, hp0⟩, ⟨0, by omega⟩)⟩
  let f0 : BipLIdx L p q d₁ d₂ := Sum.inr (Sum.inl ⟨0, hd1⟩)
  refine ⟨(f0, false), ?_⟩
  have hY : ∀ u : BipLIdx L p q d₁ d₂, (bipLChain L p q d₁ d₂ t).Reachable (f0, false) (u, true) := by
    rintro (⟨j, v⟩ | f)
    · exact SimpleGraph.Adj.reachable (show (bipLChain L p q d₁ d₂ t).Adj (f0, false) (Sum.inl ⟨j, v⟩, true) from trivial)
    · -- (f0, false) ~ (u0, true) ~ (Sum.inr f, false) ~ (Sum.inr f, true)
      exact (SimpleGraph.Adj.reachable (show (bipLChain L p q d₁ d₂ t).Adj (f0, false) (u0, true) from trivial)).trans
        ((SimpleGraph.Adj.reachable (show (bipLChain L p q d₁ d₂ t).Adj (u0, true) (Sum.inr f, false) from trivial)).trans
          (SimpleGraph.Adj.reachable (show (bipLChain L p q d₁ d₂ t).Adj (Sum.inr f, false) (Sum.inr f, true) from bipLD_refl (Sum.inr f : BipLIdx L p q d₁ d₂))))
  rintro ⟨u, b⟩
  cases b
  · exact (hY u).trans (SimpleGraph.Adj.reachable (show (bipLChain L p q d₁ d₂ t).Adj (u, true) (u, false) from bipLD_refl u))
  · exact hY u

private noncomputable def bipLTouched {L : ℕ} {p q : Fin L → ℕ} {d₁ d₂ : ℕ}
    (S : Finset (BipLIdx L p q d₁ d₂)) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter (fun j : Fin L => ∃ v : (Fin (p j) × Fin 4) ⊕ Fin (q j), Sum.inl ⟨j, v⟩ ∈ S)

private theorem mem_bipLTouched {L : ℕ} {p q : Fin L → ℕ} {d₁ d₂ : ℕ}
    (S : Finset (BipLIdx L p q d₁ d₂)) (j : Fin L) :
    j ∈ bipLTouched S ↔ ∃ v : (Fin (p j) × Fin 4) ⊕ Fin (q j), Sum.inl ⟨j, v⟩ ∈ S := by
  unfold bipLTouched; simp

private noncomputable def bipLTopTag {L : ℕ} {p q : Fin L → ℕ} {d₁ d₂ : ℕ}
    (S : Finset (BipLIdx L p q d₁ d₂)) : Fin (L + 2) := by
  classical
  exact if ∃ f : FerrersIdx d₁ d₂, Sum.inr f ∈ S then ⟨L + 1, by omega⟩
    else if hne : (bipLTouched S).Nonempty then ⟨((bipLTouched S).max' hne).val + 1, by omega⟩
    else ⟨0, by omega⟩

private theorem bipLTopTag_eq_zero_iff {L : ℕ} {p q : Fin L → ℕ} {d₁ d₂ : ℕ}
    (S : Finset (BipLIdx L p q d₁ d₂)) :
    bipLTopTag S = ⟨0, by omega⟩ ↔ S = ∅ := by
  constructor
  · intro h
    unfold bipLTopTag at h
    by_cases hF : ∃ f : FerrersIdx d₁ d₂, Sum.inr f ∈ S
    · rw [if_pos hF] at h; have h' := congrArg Fin.val h; dsimp only at h'; omega
    · rw [if_neg hF] at h
      by_cases hne : (bipLTouched S).Nonempty
      · rw [dif_pos hne] at h; have h' := congrArg Fin.val h; dsimp only at h'; omega
      · ext (⟨j, v⟩ | f)
        · simp only [Finset.notMem_empty, iff_false]
          intro hm; exact hne ⟨j, (mem_bipLTouched S j).mpr ⟨v, hm⟩⟩
        · simp only [Finset.notMem_empty, iff_false]
          intro hm; exact hF ⟨f, hm⟩
  · rintro rfl
    unfold bipLTopTag
    have hF : ¬ ∃ f : FerrersIdx d₁ d₂, Sum.inr f ∈ (∅ : Finset (BipLIdx L p q d₁ d₂)) := by simp
    have hne : ¬ (bipLTouched (L := L) (p := p) (q := q) (d₁ := d₁) (d₂ := d₂) ∅).Nonempty := by
      rintro ⟨j, hj⟩; rw [mem_bipLTouched] at hj; simp at hj
    rw [if_neg hF, dif_neg hne]

private theorem bipLTopTag_eq_last_iff {L : ℕ} {p q : Fin L → ℕ} {d₁ d₂ : ℕ}
    (S : Finset (BipLIdx L p q d₁ d₂)) :
    bipLTopTag S = ⟨L + 1, by omega⟩ ↔ ∃ f : FerrersIdx d₁ d₂, Sum.inr f ∈ S := by
  constructor
  · intro h
    unfold bipLTopTag at h
    by_cases hF : ∃ f : FerrersIdx d₁ d₂, Sum.inr f ∈ S
    · exact hF
    · rw [if_neg hF] at h
      by_cases hne : (bipLTouched S).Nonempty
      · rw [dif_pos hne] at h
        have h' := congrArg Fin.val h; dsimp only at h'
        have hlt := ((bipLTouched S).max' hne).isLt
        omega
      · rw [dif_neg hne] at h; have h' := congrArg Fin.val h; dsimp only at h'; omega
  · intro hF; unfold bipLTopTag; rw [if_pos hF]

private theorem bipLTopTag_eq_succ_iff {L : ℕ} {p q : Fin L → ℕ} {d₁ d₂ : ℕ}
    (S : Finset (BipLIdx L p q d₁ d₂)) (j : Fin L) :
    bipLTopTag S = ⟨j.val + 1, by omega⟩ ↔
      (∀ f, Sum.inr f ∉ S) ∧
      (∀ (i : Fin L) (v : (Fin (p i) × Fin 4) ⊕ Fin (q i)), Sum.inl ⟨i, v⟩ ∈ S → i.val ≤ j.val) ∧
      (∃ v : (Fin (p j) × Fin 4) ⊕ Fin (q j), Sum.inl ⟨j, v⟩ ∈ S) := by
  constructor
  · intro h
    unfold bipLTopTag at h
    have hnoF : ¬ ∃ f : FerrersIdx d₁ d₂, Sum.inr f ∈ S := fun hF => by
      rw [if_pos hF] at h; have h' := congrArg Fin.val h; dsimp only at h'; omega
    rw [if_neg hnoF] at h
    have hne : (bipLTouched S).Nonempty := by
      by_contra hno; rw [dif_neg hno] at h; have h' := congrArg Fin.val h; dsimp only at h'; omega
    rw [dif_pos hne] at h
    have hmax : (bipLTouched S).max' hne = j :=
      Fin.ext (by have h' := congrArg Fin.val h; dsimp only at h'; omega)
    refine ⟨fun f hf => hnoF ⟨f, hf⟩, fun i v hiv => ?_, ?_⟩
    · have hle := Finset.le_max' (bipLTouched S) i ((mem_bipLTouched S i).mpr ⟨v, hiv⟩)
      rw [hmax] at hle; exact hle
    · exact (mem_bipLTouched S j).mp (hmax ▸ Finset.max'_mem (bipLTouched S) hne)
  · rintro ⟨hnoF, hle, v₀, hv₀⟩
    have hnoF' : ¬ ∃ f : FerrersIdx d₁ d₂, Sum.inr f ∈ S := fun ⟨f, hf⟩ => hnoF f hf
    have hj_mem : j ∈ bipLTouched S := (mem_bipLTouched S j).mpr ⟨v₀, hv₀⟩
    have hne : (bipLTouched S).Nonempty := ⟨j, hj_mem⟩
    have hmax : (bipLTouched S).max' hne = j :=
      le_antisymm
        ((Finset.max'_le_iff _ _).mpr fun i hi => by
          obtain ⟨v, hv⟩ := (mem_bipLTouched S i).mp hi; exact hle i v hv)
        (Finset.le_max' _ j hj_mem)
    unfold bipLTopTag; rw [if_neg hnoF', dif_pos hne]
    exact Fin.ext (by simp [hmax])

private theorem bipLChain_fiberF {L : ℕ} {p q : Fin L → ℕ} {d₁ d₂ t x : ℕ} :
    let m' := (∑ j : Fin L, (4 * p j + q j)) + (d₁ + d₂)
    ∑ S ∈ (Finset.univ : Finset (BipLIdx L p q d₁ d₂)).powerset.filter
        (fun S => bipLTopTag S = ⟨L + 1, by omega⟩),
      x ^ S.card * (1 + x) ^ (m' - (downClosed (bipLD t) S).card) + (1 + x) ^ m' =
    (1 + x) ^ (∑ j : Fin L, (4 * p j + q j)) * (indepPoly (ferrersVWC d₁ d₂ t)).eval x := by
  classical
  intro m'
  let U := BipLIdx L p q d₁ d₂
  let Ltype := fun j : Fin L => (Fin (p j) × Fin 4) ⊕ Fin (q j)
  let LeftT := (j : Fin L) × Ltype j
  have hcardL : Fintype.card LeftT = ∑ j : Fin L, (4 * p j + q j) := by
    simp only [LeftT, Ltype, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hm'_eq : m' = Fintype.card LeftT + (d₁ + d₂) := by rw [hcardL]
  have hferr_eval := congrArg (Polynomial.eval x) (indepPoly_vwcGraph (ferrersRel d₁ d₂ t) ⊥)
  rw [Polynomial.eval_finsetSum] at hferr_eval
  simp_rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X] at hferr_eval
  have hferr_all :
      (indepPoly (ferrersVWC d₁ d₂ t)).eval x =
      ∑ SF ∈ (Finset.univ : Finset (FerrersIdx d₁ d₂)).powerset,
        x ^ SF.card * (1 + x) ^ ((d₁ + d₂) - (downClosed (ferrersRel d₁ d₂ t) SF).card) := by
    rw [ferrersVWC, hferr_eval]
    refine Finset.sum_congr (by ext S; simp [SimpleGraph.isIndepSet_iff, Set.Pairwise]) ?_
    intro SF _; simp [Fintype.card_sum, Fintype.card_fin]
  have hpowL : ∑ SL ∈ (Finset.univ : Finset LeftT).powerset, x ^ SL.card = (1 + x) ^ Fintype.card LeftT := by
    have := congrArg (Polynomial.eval x) (sum_powerset_X_pow_card (Finset.univ : Finset LeftT))
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X] using this
  let embL : LeftT ↪ U := ⟨Sum.inl, Sum.inl_injective⟩
  let embR : FerrersIdx d₁ d₂ ↪ U := ⟨Sum.inr, Sum.inr_injective⟩
  have hbijF :
      ∑ S ∈ (Finset.univ : Finset U).powerset.filter (fun S => bipLTopTag S = ⟨L + 1, by omega⟩),
        x ^ S.card * (1 + x) ^ (m' - (downClosed (bipLD t) S).card) =
      ∑ SF ∈ (Finset.univ : Finset (FerrersIdx d₁ d₂)).powerset.erase ∅,
        ∑ SL ∈ (Finset.univ : Finset LeftT).powerset,
          x ^ SL.card * (x ^ SF.card * (1 + x) ^ ((d₁ + d₂) - (downClosed (ferrersRel d₁ d₂ t) SF).card)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun S _ =>
      (Finset.univ.filter (fun f => Sum.inr f ∈ S),
       Finset.univ.filter (fun u => Sum.inl u ∈ S))) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
      simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true]
      obtain ⟨f₀, hf₀⟩ := (bipLTopTag_eq_last_iff S).mp hS
      intro hemp
      have hmem : f₀ ∈ Finset.univ.filter (fun f => Sum.inr f ∈ S) := by simp [hf₀]
      rw [hemp] at hmem; exact Finset.notMem_empty f₀ hmem
    · intro S₁ _ S₂ _ h
      obtain ⟨hR, hL'⟩ := Prod.mk.inj h
      ext (u | f)
      · simpa using Finset.ext_iff.mp hL' u
      · simpa using Finset.ext_iff.mp hR f
    · rintro ⟨SF, SL⟩ hSF
      simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true] at hSF
      obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSF
      refine ⟨SL.map embL ∪ SF.map embR, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        exact (bipLTopTag_eq_last_iff _).mpr ⟨f₀, Finset.mem_union_right _ (Finset.mem_map_of_mem embR hf₀)⟩
      · ext x <;> simp [embL, embR]
    · intro S hS
      set SF := Finset.univ.filter (fun f : FerrersIdx d₁ d₂ => Sum.inr f ∈ S)
      set SL := Finset.univ.filter (fun u : LeftT => Sum.inl u ∈ S)
      obtain ⟨f₀, hf₀⟩ := (bipLTopTag_eq_last_iff S).mp (Finset.mem_filter.mp hS).2
      have hdisj : Disjoint (SL.map embL) (SF.map embR) := by
        rw [Finset.disjoint_left]; rintro (u | f) h1 h2 <;> simp [embL, embR] at h1 h2
      have hunion : SL.map embL ∪ SF.map embR = S := by
        ext (u | f) <;> simp [SL, SF, embL, embR]
      have hcardS : S.card = SL.card + SF.card := by
        have := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_map, Finset.card_map] at this; exact this
      have hdc : downClosed (bipLD t) S =
          (Finset.univ : Finset LeftT).map embL ∪ (downClosed (ferrersRel d₁ d₂ t) SF).map embR := by
        ext (u | f)
        · simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, embL, embR, Function.Embedding.coeFn_mk]
          constructor
          · intro _; left; exact ⟨u, rfl⟩
          · intro _; exact ⟨Sum.inr f₀, hf₀, trivial⟩
        · simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, embL, embR, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨w, hwS, hD⟩
            right
            rcases w with u' | f'
            · exact hD.elim
            · exact ⟨f, ⟨f', by simp [SF, hwS], hD⟩, rfl⟩
          · rintro (⟨_, h⟩ | ⟨f', ⟨f'', hf'', hrel⟩, h⟩)
            · cases h
            · cases Sum.inr_injective h
              exact ⟨Sum.inr f'', (Finset.mem_filter.mp hf'').2, hrel⟩
      have hdc_card : (downClosed (bipLD t) S).card =
          Fintype.card LeftT + (downClosed (ferrersRel d₁ d₂ t) SF).card := by
        have hd2 : Disjoint ((Finset.univ : Finset LeftT).map embL)
            ((downClosed (ferrersRel d₁ d₂ t) SF).map embR) := by
          rw [Finset.disjoint_left]; rintro (u | f) h1 h2 <;> simp [embL, embR] at h1 h2
        rw [hdc, Finset.card_union_of_disjoint hd2, Finset.card_map, Finset.card_map,
          Finset.card_univ]
      have hsub : m' - (downClosed (bipLD t) S).card =
          (d₁ + d₂) - (downClosed (ferrersRel d₁ d₂ t) SF).card := by
        rw [hdc_card, hm'_eq]; omega
      rw [hcardS, hsub, pow_add]
      ring
  rw [hbijF, hferr_all, ← hcardL]
  simp_rw [← Finset.sum_mul, hpowL]
  rw [← Finset.mul_sum]
  have hempF : (∅ : Finset (FerrersIdx d₁ d₂)) ∈ (Finset.univ : Finset (FerrersIdx d₁ d₂)).powerset := by simp
  rw [← Finset.add_sum_erase _ _ hempF]
  have hdc0 : downClosed (ferrersRel d₁ d₂ t) ∅ = ∅ := by ext f; simp [downClosed]
  simp only [Finset.card_empty, pow_zero, one_mul, hdc0, Nat.sub_zero]
  rw [hm'_eq, pow_add]
  ring

private theorem bipLChain_fiberJ {L : ℕ} {p q : Fin L → ℕ} {d₁ d₂ t x : ℕ} (j : Fin L) :
    let m' := (∑ i : Fin L, (4 * p i + q i)) + (d₁ + d₂)
    ∑ S ∈ (Finset.univ : Finset (BipLIdx L p q d₁ d₂)).powerset.filter
        (fun S => bipLTopTag S = ⟨j.val + 1, by omega⟩),
      x ^ S.card * (1 + x) ^ (m' - (downClosed (bipLD t) S).card) + (1 + x) ^ m' =
    (1 + x) ^ (m' - (4 * p j + q j)) * ((2 * (1 + x) ^ 4 - 1) ^ p j * (1 + 2 * x) ^ q j) := by
  classical
  intro m'
  let U := BipLIdx L p q d₁ d₂
  let Ltype := fun i : Fin L => (Fin (p i) × Fin 4) ⊕ Fin (q i)
  let m_layer : Fin L → ℕ := fun i => 4 * p i + q i
  have hm_card : ∀ i : Fin L, Fintype.card (Ltype i) = m_layer i := fun i => by
    simp only [Ltype, m_layer, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  let LowT := (i : {i : Fin L // i.val < j.val}) × Ltype i.1
  have hcardLow : Fintype.card LowT = ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < j.val), m_layer i := by
    rw [Fintype.card_sigma]
    simp_rw [hm_card]
    exact (Finset.sum_subtype (Finset.univ.filter (fun i : Fin L => i.val < j.val)) (by simp) m_layer).symm
  let embLow : LowT ↪ U := ⟨fun ⟨i, v⟩ => Sum.inl ⟨i.1, v⟩, fun ⟨i₁, v₁⟩ ⟨i₂, v₂⟩ h => by
    have h' := Sum.inl_injective h
    have hi : i₁ = i₂ := Subtype.ext (congrArg Sigma.fst h')
    cases hi
    exact Sigma.ext rfl (Sigma.mk.inj_iff.mp h').2⟩
  let embCur : Ltype j ↪ U := ⟨fun v => Sum.inl ⟨j, v⟩, fun _ _ h =>
    eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl_injective h)).2⟩
  have hembLow : ∀ u : LowT, embLow u = Sum.inl ⟨u.1.1, u.2⟩ := fun _ => rfl
  have hembCur : ∀ v : Ltype j, embCur v = Sum.inl ⟨j, v⟩ := fun _ => rfl
  have hpowLow : ∑ SL ∈ (Finset.univ : Finset LowT).powerset, x ^ SL.card = (1 + x) ^ Fintype.card LowT := by
    have := congrArg (Polynomial.eval x) (sum_powerset_X_pow_card (Finset.univ : Finset LowT))
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X] using this
  have hlow_plus_cur : Fintype.card LowT + m_layer j ≤ m' := by
    rw [hcardLow]
    have hsub : insert j (Finset.univ.filter (fun i : Fin L => i.val < j.val)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hnotmem : j ∉ Finset.univ.filter (fun i : Fin L => i.val < j.val) := by simp
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := m_layer) hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert hnotmem] at hsum_le
    dsimp only [m', m_layer] at hsum_le ⊢
    omega
  let dcJ : Finset (Ltype j) → ℕ := fun SJ =>
    4 * ((Finset.univ.filter (fun a : Fin (p j) × Fin 4 => Sum.inl a ∈ SJ)).image Prod.fst).card +
    (Finset.univ.filter (fun k : Fin (q j) => Sum.inr k ∈ SJ)).card
  have hbijJ :
      ∑ S ∈ (Finset.univ : Finset U).powerset.filter (fun S => bipLTopTag S = ⟨j.val + 1, by omega⟩),
        x ^ S.card * (1 + x) ^ (m' - (downClosed (bipLD t) S).card) =
      ∑ SJ ∈ (Finset.univ : Finset (Ltype j)).powerset.erase ∅,
        ∑ SL ∈ (Finset.univ : Finset LowT).powerset,
          x ^ SL.card * ((1 + x) ^ (m' - m_layer j - Fintype.card LowT) *
            (x ^ SJ.card * (1 + x) ^ (m_layer j - dcJ SJ))) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun S _ =>
      (Finset.univ.filter (fun v : Ltype j => Sum.inl ⟨j, v⟩ ∈ S),
       Finset.univ.filter (fun u : LowT => embLow u ∈ S))) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
      simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true]
      obtain ⟨_, _, v₀, hv₀⟩ := (bipLTopTag_eq_succ_iff S j).mp hS
      intro hemp
      have hv_in : v₀ ∈ Finset.univ.filter (fun v : Ltype j => Sum.inl ⟨j, v⟩ ∈ S) := by simp [hv₀]
      rw [hemp] at hv_in; exact Finset.notMem_empty v₀ hv_in
    · intro S₁ hS₁ S₂ hS₂ h
      obtain ⟨hJ, hL'⟩ := Prod.mk.inj h
      obtain ⟨hnoF1, hle1, _⟩ := (bipLTopTag_eq_succ_iff S₁ j).mp (Finset.mem_filter.mp hS₁).2
      obtain ⟨hnoF2, hle2, _⟩ := (bipLTopTag_eq_succ_iff S₂ j).mp (Finset.mem_filter.mp hS₂).2
      ext (⟨i, v⟩ | f)
      · by_cases hij : i = j
        · subst hij; simpa using Finset.ext_iff.mp hJ v
        · by_cases hlt : i.val < j.val
          · simpa [hembLow] using Finset.ext_iff.mp hL' ⟨⟨i, hlt⟩, v⟩
          · constructor
            · intro h1; have := hle1 i v h1; exact (hij (Fin.ext (by omega))).elim
            · intro h2; have := hle2 i v h2; exact (hij (Fin.ext (by omega))).elim
      · simp [hnoF1 f, hnoF2 f]
    · rintro ⟨SJ, SL⟩ hSJ
      simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true] at hSJ
      obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSJ
      let S := SL.map embLow ∪ SJ.map embCur
      refine ⟨S, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        rw [bipLTopTag_eq_succ_iff]
        refine ⟨fun f hf => by simp [S, embLow, embCur] at hf, fun i v hiv => ?_,
          ⟨v₀, Finset.mem_union_right _ (Finset.mem_map_of_mem embCur hv₀)⟩⟩
        simp only [S, Finset.mem_union, Finset.mem_map, hembLow, hembCur] at hiv
        rcases hiv with ⟨⟨⟨i', hi'⟩, _⟩, _, h⟩ | ⟨_, _, h⟩
        · have : i' = i := congrArg Sigma.fst (Sum.inl_injective h)
          subst this; exact le_of_lt hi'
        · have : j = i := congrArg Sigma.fst (Sum.inl_injective h)
          subst this; exact le_refl _
      · ext v
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, hembLow, hembCur]
          constructor
          · rintro (⟨⟨⟨i', hi'⟩, _⟩, _, h⟩ | ⟨v', hv', h⟩)
            · have : i' = j := congrArg Sigma.fst (Sum.inl_injective h)
              omega
            · have hv'eq : v' = v := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl_injective h)).2
              exact hv'eq ▸ hv'
          · intro hv; right; exact ⟨v, hv, rfl⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, hembLow, hembCur]
          rcases v with ⟨⟨i, hi⟩, v'⟩
          constructor
          · rintro (⟨⟨⟨i', hi'⟩, v''⟩, hSL, h⟩ | ⟨_, _, h⟩)
            · have h' := Sum.inl_injective h
              have hieq : i' = i := congrArg Sigma.fst h'
              subst hieq
              have hveq : v'' = v' := eq_of_heq (Sigma.mk.inj_iff.mp h').2
              exact hveq ▸ hSL
            · have : j = i := congrArg Sigma.fst (Sum.inl_injective h)
              omega
          · intro hSL; left; exact ⟨⟨⟨i, hi⟩, v'⟩, hSL, rfl⟩
    · intro S hS
      set SJ := Finset.univ.filter (fun v : Ltype j => Sum.inl ⟨j, v⟩ ∈ S)
      set SL := Finset.univ.filter (fun u : LowT => embLow u ∈ S)
      obtain ⟨hnoF, hleJ, v₀, hv₀⟩ := (bipLTopTag_eq_succ_iff S j).mp (Finset.mem_filter.mp hS).2
      have hdisj : Disjoint (SL.map embLow) (SJ.map embCur) := by
        rw [Finset.disjoint_left]
        rintro (⟨i, v⟩ | f) h1 h2
        · simp only [Finset.mem_map, hembLow, hembCur] at h1 h2
          obtain ⟨⟨⟨i', hi'⟩, _⟩, _, h1'⟩ := h1
          obtain ⟨_, _, h2'⟩ := h2
          have : i' = j := (congrArg Sigma.fst (Sum.inl_injective h1')).trans
            (congrArg Sigma.fst (Sum.inl_injective h2')).symm
          omega
        · simp [embCur] at h2
      have hunion : SL.map embLow ∪ SJ.map embCur = S := by
        ext (⟨i, v⟩ | f)
        · simp only [Finset.mem_union, Finset.mem_map, SL, SJ, Finset.mem_filter,
            Finset.mem_univ, true_and, hembLow, hembCur]
          constructor
          · rintro (⟨u, hu, h⟩ | ⟨v', hv', h⟩)
            · exact h ▸ hu
            · exact h ▸ hv'
          · intro hiv
            have hle := hleJ i v hiv
            by_cases hij : i = j
            · subst hij; right; exact ⟨v, hiv, rfl⟩
            · left; exact ⟨⟨⟨i, by omega⟩, v⟩, hiv, rfl⟩
        · simp [hnoF f, embLow, embCur]
      have hcardS : S.card = SL.card + SJ.card := by
        have := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_map, Finset.card_map] at this; exact this
      set AJ := Finset.univ.filter (fun a : Fin (p j) × Fin 4 => Sum.inl a ∈ SJ)
      set BJ := Finset.univ.filter (fun k : Fin (q j) => Sum.inr k ∈ SJ)
      let eLJ : Fin (p j) × Fin 4 ↪ Ltype j := ⟨Sum.inl, Sum.inl_injective⟩
      let eRJ : Fin (q j) ↪ Ltype j := ⟨Sum.inr, Sum.inr_injective⟩
      set dcJSet : Finset (Ltype j) :=
        ((AJ.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin 4))).map eLJ ∪ BJ.map eRJ
      have hdcJSet_card : dcJSet.card = dcJ SJ := by
        have hd : Disjoint (((AJ.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin 4))).map eLJ) (BJ.map eRJ) := by
          rw [Finset.disjoint_left]; rintro (a | k) h1 h2 <;> simp [eLJ, eRJ] at h1 h2
        rw [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map,
          Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm _ 4]
      have hdc_eq : downClosed (bipLD t) S =
          (Finset.univ : Finset LowT).map embLow ∪ dcJSet.map embCur := by
        ext (⟨i, v⟩ | f)
        · simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, hembLow, hembCur]
          constructor
          · rintro ⟨w, hwS, hD⟩
            rcases w with ⟨i', v'⟩ | f'
            · have hi'le : i'.val ≤ j.val := hleJ i' v' hwS
              rcases hD with hlt | ⟨rfl, hsame⟩
              · left; exact ⟨⟨⟨i, by omega⟩, v⟩, rfl⟩
              · by_cases hij : i = j
                · subst hij; right
                  refine ⟨v, ?_, rfl⟩
                  rcases v with ⟨a, q1⟩ | k <;> rcases v' with ⟨a', q2⟩ | k'
                  · cases hsame
                    simp only [dcJSet, Finset.mem_union, Finset.mem_map, Finset.mem_product,
                      Finset.mem_image, Finset.mem_univ, and_true, eLJ, eRJ,
                      Function.Embedding.coeFn_mk]
                    left; exact ⟨(a, q1), ⟨(a, q2), by simp [AJ, SJ, hwS], rfl⟩, rfl⟩
                  · exact hsame.elim
                  · exact hsame.elim
                  · cases hsame
                    simp only [dcJSet, Finset.mem_union, Finset.mem_map, eLJ, eRJ,
                      Function.Embedding.coeFn_mk]
                    right; exact ⟨k, by simp [BJ, SJ, hwS], rfl⟩
                · left; exact ⟨⟨⟨i, by omega⟩, v⟩, rfl⟩
            · exact (hnoF f' hwS).elim
          · rintro (⟨⟨⟨i', hi'⟩, v'⟩, h⟩ | ⟨v', hv', h⟩)
            · have h' := Sum.inl_injective h
              have hieq : i' = i := congrArg Sigma.fst h'
              subst hieq
              exact ⟨Sum.inl ⟨j, v₀⟩, hv₀, Or.inl hi'⟩
            · have h' := Sum.inl_injective h
              have hjeq : j = i := congrArg Sigma.fst h'
              subst hjeq
              have hveq : v' = v := eq_of_heq (Sigma.mk.inj_iff.mp h').2
              subst hveq
              simp only [dcJSet, Finset.mem_union, Finset.mem_map, Finset.mem_product,
                Finset.mem_image, Finset.mem_univ, and_true, eLJ, eRJ,
                Function.Embedding.coeFn_mk] at hv'
              rcases hv' with ⟨⟨a, q1⟩, ⟨⟨a', q2⟩, hA, ha⟩, rfl⟩ | ⟨k, hB, rfl⟩
              · simp only [AJ, SJ, Finset.mem_filter, Finset.mem_univ, true_and] at hA
                exact ⟨Sum.inl ⟨j, Sum.inl (a', q2)⟩, hA, Or.inr ⟨rfl, ha.symm⟩⟩
              · simp only [BJ, SJ, Finset.mem_filter, Finset.mem_univ, true_and] at hB
                exact ⟨Sum.inl ⟨j, Sum.inr k⟩, hB, Or.inr ⟨rfl, rfl⟩⟩
        · simp only [downClosed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, hembLow, hembCur]
          constructor
          · rintro ⟨w, hwS, hD⟩
            rcases w with ⟨_, _⟩ | f'
            · exact hD.elim
            · exact (hnoF f' hwS).elim
          · rintro (⟨_, h⟩ | ⟨_, _, h⟩) <;> cases h
      have hdc_card : (downClosed (bipLD t) S).card = Fintype.card LowT + dcJ SJ := by
        have hd2 : Disjoint ((Finset.univ : Finset LowT).map embLow) (dcJSet.map embCur) := by
          rw [Finset.disjoint_left]
          rintro (⟨i, v⟩ | f) h1 h2
          · simp only [Finset.mem_map, hembLow, hembCur] at h1 h2
            obtain ⟨⟨⟨i', hi'⟩, _⟩, _, h1'⟩ := h1
            obtain ⟨_, _, h2'⟩ := h2
            have : i' = j := (congrArg Sigma.fst (Sum.inl_injective h1')).trans
              (congrArg Sigma.fst (Sum.inl_injective h2')).symm
            omega
          · simp [embCur] at h2
        rw [hdc_eq, Finset.card_union_of_disjoint hd2, Finset.card_map, Finset.card_map,
          Finset.card_univ, hdcJSet_card]
      have hdcJ_le : dcJ SJ ≤ m_layer j := by
        have h1 : (AJ.image Prod.fst).card ≤ p j := by simpa using Finset.card_le_univ (AJ.image Prod.fst)
        have h2 : BJ.card ≤ q j := by simpa using Finset.card_le_univ BJ
        change 4 * (AJ.image Prod.fst).card + BJ.card ≤ 4 * p j + q j
        omega
      have hexp : m' - (downClosed (bipLD t) S).card =
          (m' - m_layer j - Fintype.card LowT) + (m_layer j - dcJ SJ) := by
        rw [hdc_card]; omega
      rw [hcardS, hexp, pow_add, pow_add]
      ring
  rw [hbijJ]
  simp_rw [← Finset.sum_mul, hpowLow, ← Finset.mul_sum]
  have hL2 := sum_layer2_eval (p j) (q j) x
  have hempJ : (∅ : Finset (Ltype j)) ∈ (Finset.univ : Finset (Ltype j)).powerset := by simp
  rw [← Finset.add_sum_erase _ _ hempJ] at hL2
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.notMem_empty, Finset.filter_false,
    Finset.image_empty, Nat.mul_zero, Nat.add_zero, Nat.sub_zero] at hL2
  have hpow_comb : (1 + x) ^ Fintype.card LowT * (1 + x) ^ (m' - m_layer j - Fintype.card LowT) =
      (1 + x) ^ (m' - m_layer j) := by
    rw [← pow_add]; congr 1; omega
  have hm'_ge : m_layer j ≤ m' := by omega
  calc (1 + x) ^ Fintype.card LowT *
        ((1 + x) ^ (m' - m_layer j - Fintype.card LowT) *
          ∑ SJ ∈ (Finset.univ : Finset (Ltype j)).powerset.erase ∅,
            x ^ SJ.card * (1 + x) ^ (m_layer j - dcJ SJ)) +
        (1 + x) ^ m'
      = (1 + x) ^ (m' - m_layer j) *
          ((1 + x) ^ m_layer j +
           ∑ SJ ∈ (Finset.univ : Finset (Ltype j)).powerset.erase ∅,
             x ^ SJ.card * (1 + x) ^ (m_layer j - dcJ SJ)) := by
        rw [← mul_assoc, hpow_comb, mul_add, ← pow_add, Nat.sub_add_cancel hm'_ge]; ring
    _ = (1 + x) ^ (m' - m_layer j) * ((2 * (1 + x) ^ 4 - 1) ^ p j * (1 + 2 * x) ^ q j) := by
        rw [hL2]

/-- Exact polynomial identity for `bipLChain L p q d₁ d₂ t` (`L ≥ 1`, `d₁, d₂ ≥ 1`, `t ≤ d₁ * d₂`):
    `I(bipLChain; X) + (L - 1) * (1 + X)^m' =
      (∑ j, (1+X)^(m' - m_j) * kcc4Poly^(p j) * (1+2X)^(q j)) + r X (1+X)^(m'-1) + t X^2 (1+X)^(m'-2)`. -/
theorem indepPoly_bipLChain {L : ℕ} {p q : Fin L → ℕ} {d₁ d₂ t : ℕ}
    (hL : 1 ≤ L) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (ht : t ≤ d₁ * d₂) :
    let m' := (∑ j : Fin L, (4 * p j + q j)) + (d₁ + d₂)
    indepPoly (bipLChain L p q d₁ d₂ t) + Polynomial.C (L - 1) * (1 + Polynomial.X) ^ m' =
      (∑ j : Fin L, (1 + Polynomial.X) ^ (m' - (4 * p j + q j)) *
        (kcc4Poly ^ p j * (1 + 2 * Polynomial.X) ^ q j)) +
      Polynomial.C (d₁ + d₂) * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1) +
      Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2) := by
  intro m'
  classical
  have heval : ∀ x : ℕ,
      (indepPoly (bipLChain L p q d₁ d₂ t) + Polynomial.C (L - 1) * (1 + Polynomial.X) ^ m').eval x =
      ((∑ j : Fin L, (1 + Polynomial.X) ^ (m' - (4 * p j + q j)) *
        (kcc4Poly ^ p j * (1 + 2 * Polynomial.X) ^ q j)) +
        Polynomial.C (d₁ + d₂) * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1) +
        Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2)).eval x := by
    intro x
    let U := BipLIdx L p q d₁ d₂
    let m_layer : Fin L → ℕ := fun j => 4 * p j + q j
    have hcardU : Fintype.card U = m' := by
      simp only [U, m', Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by
        simp only [Fintype.card_prod, Fintype.card_fin]; ring
    have hmaster : (indepPoly (vwcGraph (bipLD (L := L) (p := p) (q := q) (d₁ := d₁) (d₂ := d₂) t) ⊥)).eval x =
        ∑ S ∈ (Finset.univ : Finset U).powerset,
          x ^ S.card * (1 + x) ^ (m' - (downClosed (bipLD t) S).card) := by
      have hm := congrArg (Polynomial.eval x)
        (indepPoly_vwcGraph (bipLD (L := L) (p := p) (q := q) (d₁ := d₁) (d₂ := d₂) t) ⊥)
      rw [Polynomial.eval_finsetSum] at hm
      simp_rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X] at hm
      rw [hm]
      exact Finset.sum_congr (by ext S; simp [SimpleGraph.isIndepSet_iff, Set.Pairwise])
        (fun _ _ => by rw [show Fintype.card (BipLIdx L p q d₁ d₂) = m' from hcardU])
    let term : Finset U → ℕ := fun S => x ^ S.card * (1 + x) ^ (m' - (downClosed (bipLD t) S).card)
    have hfib := (Finset.sum_fiberwise (Finset.univ : Finset U).powerset bipLTopTag term).symm
    have hsplit_tag :
        ∑ tag : Fin (L + 2), ∑ S ∈ (Finset.univ : Finset U).powerset.filter (fun S => bipLTopTag S = tag), term S =
        (∑ S ∈ (Finset.univ : Finset U).powerset.filter (fun S => bipLTopTag S = ⟨0, by omega⟩), term S) +
        (∑ j : Fin L, ∑ S ∈ (Finset.univ : Finset U).powerset.filter (fun S => bipLTopTag S = ⟨j.val + 1, by omega⟩), term S) +
        (∑ S ∈ (Finset.univ : Finset U).powerset.filter (fun S => bipLTopTag S = ⟨L + 1, by omega⟩), term S) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      have h0 : Fin.castSucc (0 : Fin (L + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp)
      have hlast : Fin.last (L + 1) = ⟨L + 1, by omega⟩ := Fin.ext (by simp)
      have hmid : ∀ j : Fin L, Fin.castSucc j.succ = ⟨j.val + 1, by omega⟩ := fun j => Fin.ext (by simp)
      simp_rw [h0, hlast, hmid]
    have htag0 :
        ∑ S ∈ (Finset.univ : Finset U).powerset.filter (fun S => bipLTopTag S = ⟨0, by omega⟩), term S =
        (1 + x) ^ m' := by
      have heq : (Finset.univ : Finset U).powerset.filter (fun S => bipLTopTag S = ⟨0, by omega⟩) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          Finset.mem_singleton, bipLTopTag_eq_zero_iff]
      rw [heq, Finset.sum_singleton]
      have hdc : downClosed (bipLD (L := L) (p := p) (q := q) (d₁ := d₁) (d₂ := d₂) t) ∅ = ∅ := by
        ext u; simp [downClosed]
      simp [term, hdc]
    have htagF :
        ∑ S ∈ (Finset.univ : Finset U).powerset.filter (fun S => bipLTopTag S = ⟨L + 1, by omega⟩), term S +
        (1 + x) ^ m' =
        (1 + x) ^ (∑ j : Fin L, m_layer j) * (indepPoly (ferrersVWC d₁ d₂ t)).eval x :=
      bipLChain_fiberF
    have htagJ : ∀ j : Fin L,
        ∑ S ∈ (Finset.univ : Finset U).powerset.filter (fun S => bipLTopTag S = ⟨j.val + 1, by omega⟩), term S +
        (1 + x) ^ m' =
        (1 + x) ^ (m' - m_layer j) * ((2 * (1 + x) ^ 4 - 1) ^ p j * (1 + 2 * x) ^ q j) :=
      fun j => bipLChain_fiberJ j
    have hsum_tags := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => htagJ j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_tags
    have hferr_val := congrArg (Polynomial.eval x) (indepPoly_ferrers_vwc hd₁ hd₂ ht)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C] at hferr_val
    have hferr_mul :
        (1 + x) ^ (∑ j : Fin L, m_layer j) * (indepPoly (ferrersVWC d₁ d₂ t)).eval x =
        (1 + x) ^ m' + (d₁ + d₂) * x * (1 + x) ^ (m' - 1) + t * x ^ 2 * (1 + x) ^ (m' - 2) := by
      rw [hferr_val]
      have h1 : (∑ j : Fin L, m_layer j) + (d₁ + d₂) = m' := rfl
      have h2 : (∑ j : Fin L, m_layer j) + (d₁ + d₂ - 1) = m' - 1 := by omega
      have h3 : (∑ j : Fin L, m_layer j) + (d₁ + d₂ - 2) = m' - 2 := by omega
      rw [mul_add, mul_add]
      have e1 : (1 + x) ^ (∑ j : Fin L, m_layer j) * (1 + x) ^ (d₁ + d₂) = (1 + x) ^ m' := by
        rw [← pow_add, h1]
      have e2 : (1 + x) ^ (∑ j : Fin L, m_layer j) * ((d₁ + d₂) * x * (1 + x) ^ (d₁ + d₂ - 1)) =
          (d₁ + d₂) * x * (1 + x) ^ (m' - 1) := by
        calc (1 + x) ^ (∑ j : Fin L, m_layer j) * ((d₁ + d₂) * x * (1 + x) ^ (d₁ + d₂ - 1))
            = (d₁ + d₂) * x * ((1 + x) ^ (∑ j : Fin L, m_layer j) * (1 + x) ^ (d₁ + d₂ - 1)) := by ring
          _ = (d₁ + d₂) * x * (1 + x) ^ (m' - 1) := by rw [← pow_add, h2]
      have e3 : (1 + x) ^ (∑ j : Fin L, m_layer j) * (t * x ^ 2 * (1 + x) ^ (d₁ + d₂ - 2)) =
          t * x ^ 2 * (1 + x) ^ (m' - 2) := by
        calc (1 + x) ^ (∑ j : Fin L, m_layer j) * (t * x ^ 2 * (1 + x) ^ (d₁ + d₂ - 2))
            = t * x ^ 2 * ((1 + x) ^ (∑ j : Fin L, m_layer j) * (1 + x) ^ (d₁ + d₂ - 2)) := by ring
          _ = t * x ^ 2 * (1 + x) ^ (m' - 2) := by rw [← pow_add, h3]
      rw [e1, e2, e3]
    rw [hferr_mul] at htagF
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_ofNat,
      eval_kcc4Poly]
    rw [bipLChain, hmaster, hfib, hsplit_tag, htag0]
    have hLsub : (L - 1) * (1 + x) ^ m' + (1 + x) ^ m' = L * (1 + x) ^ m' := by
      have : L - 1 + 1 = L := Nat.sub_add_cancel hL
      calc (L - 1) * (1 + x) ^ m' + (1 + x) ^ m'
          = (L - 1 + 1) * (1 + x) ^ m' := by ring
        _ = L * (1 + x) ^ m' := by rw [this]
    dsimp only [m_layer] at hsum_tags
    omega
  -- Conclude polynomial equality in `ℕ[X]` directly via `coeff_eq_eval_div_mod`!
  ext k
  set Lhs := indepPoly (bipLChain L p q d₁ d₂ t) + Polynomial.C (L - 1) * (1 + Polynomial.X) ^ m'
  set Rhs := (∑ j : Fin L, (1 + Polynomial.X) ^ (m' - (4 * p j + q j)) *
        (kcc4Poly ^ p j * (1 + 2 * Polynomial.X) ^ q j)) +
      Polynomial.C (d₁ + d₂) * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1) +
      Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2)
  set B := Lhs.eval 1 + 1
  have hLhs : Lhs.eval 1 < B := Nat.lt_succ_self _
  have hRhs : Rhs.eval 1 < B := by rw [← heval 1]; exact hLhs
  rw [coeff_eq_eval_div_mod Lhs B hLhs k, coeff_eq_eval_div_mod Rhs B hRhs k, heval B]

/-! ### Section 6: General `(L + 1)`-Partite Corona Join `coronaLJoin` -/

/-- Vertex index for the `(L + 1)`-partite corona skeleton
    `(⋁_{j=0}^{L-1} (p_j K₁₀ ∪ E_{q_j})) ∨ W_t`. -/
abbrev CorLIdx (L : ℕ) (p q : Fin L → ℕ) (d₁ d₂ : ℕ) :=
  ((j : Fin L) × ((Fin (p j) × Fin 10) ⊕ Fin (q j))) ⊕ FerrersIdx d₁ d₂

/-- Skeleton graph `H'_L(p, q, d₁, d₂, t)`: complete `(L + 1)`-partite join of `L` layers
    `p_j K₁₀ ∪ E_{q_j}` and the Ferrers comparability graph `W_t = ferrersComp d₁ d₂ t`. -/
def corLSkeleton (L : ℕ) (p q : Fin L → ℕ) (d₁ d₂ t : ℕ) : SimpleGraph (CorLIdx L p q d₁ d₂) where
  Adj u v :=
    match u, v with
    | Sum.inl ⟨j₁, v₁⟩, Sum.inl ⟨j₂, v₂⟩ =>
      j₁ ≠ j₂ ∨
      (∃ h : j₁ = j₂,
        match h ▸ v₁, v₂ with
        | Sum.inl (a₁, r₁), Sum.inl (a₂, r₂) => a₁ = a₂ ∧ r₁ ≠ r₂
        | _, _ => False)
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr f₁, Sum.inr f₂ => (ferrersComp d₁ d₂ t).Adj f₁ f₂
  symm := ⟨by
    rintro (⟨j₁, v₁⟩ | f₁) (⟨j₂, v₂⟩ | f₂) h
    · rcases h with hne | ⟨rfl, hsame⟩
      · exact Or.inl hne.symm
      · right; refine ⟨rfl, ?_⟩
        rcases v₁ with ⟨a₁, r₁⟩ | k₁ <;> rcases v₂ with ⟨a₂, r₂⟩ | k₂ <;>
          first | exact hsame.elim | exact ⟨hsame.1.symm, hsame.2.symm⟩
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    rintro (⟨j, ⟨a, r⟩ | k⟩ | f) h
    · rcases h with hne | ⟨_, _, hne⟩
      · exact hne rfl
      · exact hne rfl
    · rcases h with hne | ⟨_, hf⟩
      · exact hne rfl
      · exact hf
    · exact (ferrersComp d₁ d₂ t).loopless.irrefl f h⟩

/-- The connected `(L + 1)`-partite corona graph `corLSkeleton ∘ K₁`. -/
def coronaLJoin (L : ℕ) (p q : Fin L → ℕ) (d₁ d₂ t : ℕ) :
    SimpleGraph (CorLIdx L p q d₁ d₂ × Bool) :=
  coronaGraph (corLSkeleton L p q d₁ d₂ t)

theorem coronaLJoin_isCoronaGraph (L : ℕ) (p q : Fin L → ℕ) (d₁ d₂ t : ℕ) :
    IsCoronaGraph (coronaLJoin L p q d₁ d₂ t) :=
  coronaGraph_isCoronaGraph _

theorem coronaLJoin_vwc (L : ℕ) (p q : Fin L → ℕ) (d₁ d₂ t : ℕ) :
    IsVeryWellCovered (coronaLJoin L p q d₁ d₂ t) :=
  coronaGraph_vwc _

theorem coronaLJoin_indepNum (L : ℕ) (p q : Fin L → ℕ) (d₁ d₂ t : ℕ) :
    (coronaLJoin L p q d₁ d₂ t).indepNum = (∑ j : Fin L, (10 * p j + q j)) + (d₁ + d₂) := by
  rw [coronaLJoin, coronaGraph_indepNum, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem coronaLJoin_connected {L : ℕ} {p q : Fin L → ℕ} {d₁ d₂ t : ℕ}
    (hL : 1 ≤ L) (hp0 : 1 ≤ p ⟨0, hL⟩) (hd1 : 1 ≤ d₁) :
    (coronaLJoin L p q d₁ d₂ t).Connected := by
  apply coronaGraph_connected
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let u0 : CorLIdx L p q d₁ d₂ := Sum.inl ⟨⟨0, hL⟩, Sum.inl (⟨0, hp0⟩, ⟨0, by omega⟩)⟩
  let f0 : CorLIdx L p q d₁ d₂ := Sum.inr (Sum.inl ⟨0, hd1⟩)
  refine ⟨f0, ?_⟩
  rintro (⟨j, v⟩ | f)
  · exact SimpleGraph.Adj.reachable (show (corLSkeleton L p q d₁ d₂ t).Adj f0 (Sum.inl ⟨j, v⟩) from trivial)
  · exact (SimpleGraph.Adj.reachable (show (corLSkeleton L p q d₁ d₂ t).Adj f0 u0 from trivial)).trans
      (SimpleGraph.Adj.reachable (show (corLSkeleton L p q d₁ d₂ t).Adj u0 (Sum.inr f) from trivial))

/-- Exact polynomial identity for `coronaLJoin L p q d₁ d₂ t` (`L ≥ 1`, `d₁, d₂ ≥ 1`, `t ≤ d₁ * d₂`). -/
theorem indepPoly_coronaLJoin {L : ℕ} {p q : Fin L → ℕ} {d₁ d₂ t : ℕ}
    (hL : 1 ≤ L) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (ht : t ≤ d₁ * d₂) :
    let m' := (∑ j : Fin L, (10 * p j + q j)) + (d₁ + d₂)
    indepPoly (coronaLJoin L p q d₁ d₂ t) + Polynomial.C (L - 1) * (1 + Polynomial.X) ^ m' =
      (∑ j : Fin L, (1 + Polynomial.X) ^ (m' - (10 * p j + q j)) *
        (coronaK10Poly ^ p j * (1 + 2 * Polynomial.X) ^ q j)) +
      Polynomial.C (d₁ + d₂) * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1) +
      Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2) := by
  classical
  intro m'
  let U := CorLIdx L p q d₁ d₂
  let H := corLSkeleton L p q d₁ d₂ t
  let Ltype := fun j : Fin L => (Fin (p j) × Fin 10) ⊕ Fin (q j)
  let m_layer : Fin L → ℕ := fun j => 10 * p j + q j
  have hm_card : ∀ j : Fin L, Fintype.card (Ltype j) = m_layer j := fun j => by
    simp only [Ltype, m_layer, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hcardU : Fintype.card U = m' := by
    simp only [U, m', Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by
      simp only [Fintype.card_prod, Fintype.card_fin]; ring
  -- Every nonempty independent set of `H` lies inside a UNIQUE part (`0..L-1` or Ferrers `L`)!
  let indH := Finset.univ.powerset.filter (fun S : Finset U => H.IsIndepSet (S : Set U))
  let partTag : Finset U → Fin (L + 2) := fun S =>
    if hF : ∃ f : FerrersIdx d₁ d₂, Sum.inr f ∈ S then ⟨L + 1, by omega⟩
    else if hJ : ∃ j : Fin L, ∃ v : Ltype j, Sum.inl ⟨j, v⟩ ∈ S then
      ⟨(Classical.choose hJ).val + 1, by omega⟩
    else ⟨0, by omega⟩
  let term : Finset U → Polynomial ℕ :=
    fun S => (Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (m' - S.card)
  have hconv : indepPoly (coronaLJoin L p q d₁ d₂ t) = ∑ S ∈ indH, term S := by
    rw [coronaLJoin, indepPoly_coronaGraph]
    exact Finset.sum_congr (by ext S; simp [indH, H])
      (fun _ _ => by simp [term, show Fintype.card (CorLIdx L p q d₁ d₂) = m' from hcardU])
  rw [hconv, ← Finset.sum_fiberwise indH partTag term]
  have hsplit_tag :
      ∑ tag : Fin (L + 2), ∑ S ∈ indH.filter (fun S => partTag S = tag), term S =
      (∑ S ∈ indH.filter (fun S => partTag S = ⟨0, by omega⟩), term S) +
      (∑ j : Fin L, ∑ S ∈ indH.filter (fun S => partTag S = ⟨j.val + 1, by omega⟩), term S) +
      (∑ S ∈ indH.filter (fun S => partTag S = ⟨L + 1, by omega⟩), term S) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have h0 : Fin.castSucc (0 : Fin (L + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp)
    have hlast : Fin.last (L + 1) = ⟨L + 1, by omega⟩ := Fin.ext (by simp)
    have hmid : ∀ j : Fin L, Fin.castSucc j.succ = ⟨j.val + 1, by omega⟩ := fun j => Fin.ext (by simp)
    simp_rw [h0, hlast, hmid]
  rw [hsplit_tag]
  -- Tag `0`: solely `S = ∅`
  have htag0 : ∑ S ∈ indH.filter (fun S => partTag S = ⟨0, by omega⟩), term S =
      (1 + Polynomial.X) ^ m' := by
    have heq : indH.filter (fun S => partTag S = ⟨0, by omega⟩) = {∅} := by
      ext S
      simp only [indH, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, htag⟩
        ext (⟨j, v⟩ | f)
        · simp only [Finset.notMem_empty, iff_false]
          intro hm
          dsimp only [partTag] at htag
          by_cases hF : ∃ f : FerrersIdx d₁ d₂, Sum.inr f ∈ S
          · rw [dif_pos hF] at htag; have h' := congrArg Fin.val htag; dsimp only at h'; omega
          · rw [dif_neg hF, dif_pos ⟨j, v, hm⟩] at htag
            have h' := congrArg Fin.val htag; dsimp only at h'; omega
        · simp only [Finset.notMem_empty, iff_false]
          intro hm
          dsimp only [partTag] at htag
          rw [dif_pos ⟨f, hm⟩] at htag
          have h' := congrArg Fin.val htag; dsimp only at h'; omega
      · rintro rfl
        exact ⟨by simp [SimpleGraph.isIndepSet_iff], by simp [partTag]⟩
    rw [heq, Finset.sum_singleton]
    simp [term]
  -- Tag `L + 1`: nonempty independent sets of `W_t = ferrersComp d₁ d₂ t`
  have htagF :
      ∑ S ∈ indH.filter (fun S => partTag S = ⟨L + 1, by omega⟩), term S +
      (1 + Polynomial.X) ^ m' =
      (1 + Polynomial.X) ^ m' +
      Polynomial.C (d₁ + d₂) * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1) +
      Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2) := by
    let embF : FerrersIdx d₁ d₂ ↪ U := ⟨Sum.inr, Sum.inr_injective⟩
    let indF := (Finset.univ : Finset (FerrersIdx d₁ d₂)).powerset.filter
      (fun S : Finset (FerrersIdx d₁ d₂) => (ferrersComp d₁ d₂ t).IsIndepSet (S : Set (FerrersIdx d₁ d₂)))
    have hbijF :
        ∑ S ∈ indH.filter (fun S => partTag S = ⟨L + 1, by omega⟩), term S =
        ∑ SF ∈ indF.erase ∅,
          (1 + Polynomial.X) ^ (∑ j : Fin L, m_layer j) *
            ((Polynomial.X : Polynomial ℕ) ^ SF.card * (1 + Polynomial.X) ^ ((d₁ + d₂) - SF.card)) := by
      refine Finset.sum_bij (fun S _ => Finset.univ.filter (fun f => Sum.inr f ∈ S)) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [indH, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro hemp
          have hnoF : ¬ ∃ f : FerrersIdx d₁ d₂, Sum.inr f ∈ S := by
            rintro ⟨f, hf⟩
            have : f ∈ Finset.univ.filter (fun f => Sum.inr f ∈ S) := by simp [hf]
            rw [hemp] at this; exact Finset.notMem_empty f this
          have htag := hS.2
          dsimp only [partTag] at htag
          rw [dif_neg hnoF] at htag
          split_ifs at htag with hJ
          · have hlt := (Classical.choose hJ).isLt
            have h' := congrArg Fin.val htag; dsimp only at h'; omega
          · have h' := congrArg Fin.val htag; dsimp only at h'; omega
        · simp only [indF, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
          rw [SimpleGraph.isIndepSet_iff]
          intro a ha b hb hab
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at ha hb
          exact hS.1 ha hb (fun h => hab (Sum.inr_injective h))
      · intro S₁ hS₁ S₂ hS₂ h
        have hnoL : ∀ (S : Finset U), S ∈ indH.filter (fun S => partTag S = ⟨L + 1, by omega⟩) →
            ∀ u, Sum.inl u ∉ S := by
          intro S hS u hu
          simp only [indH, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
          have hF : ∃ f : FerrersIdx d₁ d₂, Sum.inr f ∈ S := by
            by_contra hno
            have htag := hS.2; dsimp only [partTag] at htag; rw [dif_neg hno] at htag
            split_ifs at htag with hJ
            · have hlt := (Classical.choose hJ).isLt; have h' := congrArg Fin.val htag; dsimp only at h'; omega
            · have h' := congrArg Fin.val htag; dsimp only at h'; omega
          obtain ⟨f, hf⟩ := hF
          exact hS.1 hu hf (by simp) trivial
        ext (u | f)
        · simp [hnoL S₁ hS₁ u, hnoL S₂ hS₂ u]
        · simpa using Finset.ext_iff.mp h f
      · intro SF hSF
        rw [Finset.mem_erase] at hSF
        obtain ⟨hne, hSF_ind⟩ := hSF
        simp only [indF, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hSF_ind
        obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        refine ⟨SF.map embF, ?_, ?_⟩
        · simp only [indH, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
          refine ⟨?_, ?_⟩
          · rw [SimpleGraph.isIndepSet_iff]
            intro a ha b hb hab
            simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, embF,
              Function.Embedding.coeFn_mk] at ha hb
            obtain ⟨f₁, hf₁, rfl⟩ := ha
            obtain ⟨f₂, hf₂, rfl⟩ := hb
            exact hSF_ind hf₁ hf₂ (fun h => hab (by rw [h]))
          · dsimp only [partTag]
            rw [dif_pos ⟨f₀, Finset.mem_map_of_mem embF hf₀⟩]
        · ext f; simp [embF]
      · intro S hS
        have hnoL : ∀ u, Sum.inl u ∉ S := by
          intro u hu
          simp only [indH, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
          have hF : ∃ f : FerrersIdx d₁ d₂, Sum.inr f ∈ S := by
            by_contra hno
            have htag := hS.2; dsimp only [partTag] at htag; rw [dif_neg hno] at htag
            split_ifs at htag with hJ
            · have hlt := (Classical.choose hJ).isLt; have h' := congrArg Fin.val htag; dsimp only at h'; omega
            · have h' := congrArg Fin.val htag; dsimp only at h'; omega
          obtain ⟨f, hf⟩ := hF
          exact hS.1 hu hf (by simp) trivial
        have hmap : (Finset.univ.filter (fun f => Sum.inr f ∈ S)).map embF = S := by
          ext (u | f)
          · simp [embF, hnoL u]
          · simp [embF]
        have hcard : S.card = (Finset.univ.filter (fun f => Sum.inr f ∈ S)).card := by
          conv_lhs => rw [← hmap]
          rw [Finset.card_map]
        have hle : (Finset.univ.filter (fun f => Sum.inr f ∈ S)).card ≤ d₁ + d₂ := by
          simpa [Fintype.card_sum, Fintype.card_fin] using
            Finset.card_le_univ (Finset.univ.filter (fun f : FerrersIdx d₁ d₂ => Sum.inr f ∈ S))
        have hexp : m' - S.card = (∑ j : Fin L, m_layer j) + ((d₁ + d₂) - S.card) := by
          dsimp only [m', m_layer]; omega
        dsimp only [term]
        rw [hexp, hcard, pow_add]
        ring
    rw [hbijF, ← Finset.mul_sum]
    have hferr := indepPoly_ferrers_corona hd₁ hd₂ ht
    rw [indepPoly_coronaGraph] at hferr
    have hconvF :
        ∑ SF ∈ Finset.univ.powerset.filter (fun SF : Finset (FerrersIdx d₁ d₂) =>
            (ferrersComp d₁ d₂ t).IsIndepSet (SF : Set (FerrersIdx d₁ d₂))),
          (Polynomial.X : Polynomial ℕ) ^ SF.card *
            (1 + Polynomial.X) ^ (Fintype.card (FerrersIdx d₁ d₂) - SF.card) =
        ∑ SF ∈ indF,
          (Polynomial.X : Polynomial ℕ) ^ SF.card * (1 + Polynomial.X) ^ ((d₁ + d₂) - SF.card) :=
      Finset.sum_congr (by ext S; simp [indF]) (fun _ _ => by simp [Fintype.card_sum, Fintype.card_fin])
    rw [hconvF] at hferr
    have hempF : (∅ : Finset (FerrersIdx d₁ d₂)) ∈ indF := by simp [indF, SimpleGraph.isIndepSet_iff]
    rw [← Finset.add_sum_erase _ _ hempF] at hferr
    simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero] at hferr
    have hsum_eq :
        (1 + Polynomial.X) ^ (∑ j : Fin L, m_layer j) *
          ∑ SF ∈ indF.erase ∅, (Polynomial.X : Polynomial ℕ) ^ SF.card * (1 + Polynomial.X) ^ ((d₁ + d₂) - SF.card) +
        (1 + Polynomial.X) ^ m' =
        (1 + Polynomial.X) ^ (∑ j : Fin L, m_layer j) *
          ((1 + Polynomial.X) ^ (d₁ + d₂) +
           ∑ SF ∈ indF.erase ∅, (Polynomial.X : Polynomial ℕ) ^ SF.card * (1 + Polynomial.X) ^ ((d₁ + d₂) - SF.card)) := by
      rw [mul_add, ← pow_add, add_comm]
    rw [hsum_eq, hferr, mul_add, mul_add]
    have h1 : (∑ j : Fin L, m_layer j) + (d₁ + d₂) = m' := rfl
    have h2 : (∑ j : Fin L, m_layer j) + (d₁ + d₂ - 1) = m' - 1 := by omega
    have h3 : (∑ j : Fin L, m_layer j) + (d₁ + d₂ - 2) = m' - 2 := by omega
    have e1 : (1 + Polynomial.X : Polynomial ℕ) ^ (∑ j : Fin L, m_layer j) * (1 + Polynomial.X) ^ (d₁ + d₂) =
        (1 + Polynomial.X) ^ m' := by rw [← pow_add, h1]
    have e2 : (1 + Polynomial.X : Polynomial ℕ) ^ (∑ j : Fin L, m_layer j) *
        (Polynomial.C (d₁ + d₂) * Polynomial.X * (1 + Polynomial.X) ^ (d₁ + d₂ - 1)) =
        Polynomial.C (d₁ + d₂) * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1) := by
      calc (1 + Polynomial.X : Polynomial ℕ) ^ (∑ j : Fin L, m_layer j) *
            (Polynomial.C (d₁ + d₂) * Polynomial.X * (1 + Polynomial.X) ^ (d₁ + d₂ - 1))
          = Polynomial.C (d₁ + d₂) * Polynomial.X *
              ((1 + Polynomial.X) ^ (∑ j : Fin L, m_layer j) * (1 + Polynomial.X) ^ (d₁ + d₂ - 1)) := by ring
        _ = Polynomial.C (d₁ + d₂) * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1) := by rw [← pow_add, h2]
    have e3 : (1 + Polynomial.X : Polynomial ℕ) ^ (∑ j : Fin L, m_layer j) *
        (Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (d₁ + d₂ - 2)) =
        Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2) := by
      calc (1 + Polynomial.X : Polynomial ℕ) ^ (∑ j : Fin L, m_layer j) *
            (Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (d₁ + d₂ - 2))
          = Polynomial.C t * Polynomial.X ^ 2 *
              ((1 + Polynomial.X) ^ (∑ j : Fin L, m_layer j) * (1 + Polynomial.X) ^ (d₁ + d₂ - 2)) := by ring
        _ = Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2) := by rw [← pow_add, h3]
    rw [e1, e2, e3]
  -- Tag `j.val + 1`: nonempty independent sets of layer `j` (`p_j K₁₀ ∪ E_{q_j}`)
  have htagJ : ∀ j : Fin L,
      ∑ S ∈ indH.filter (fun S => partTag S = ⟨j.val + 1, by omega⟩), term S +
      (1 + Polynomial.X) ^ m' =
      (1 + Polynomial.X) ^ (m' - m_layer j) * (coronaK10Poly ^ p j * (1 + 2 * Polynomial.X) ^ q j) := by
    intro j
    let Hj : SimpleGraph (Ltype j) :=
      disjointUnion (multiDisjointUnion (p j) (⊤ : SimpleGraph (Fin 10))) (⊥ : SimpleGraph (Fin (q j)))
    let embJ : Ltype j ↪ U := ⟨fun v => Sum.inl ⟨j, v⟩, fun _ _ h =>
      eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl_injective h)).2⟩
    let indJ := (Finset.univ : Finset (Ltype j)).powerset.filter
      (fun S : Finset (Ltype j) => Hj.IsIndepSet (S : Set (Ltype j)))
    have hmj_le : m_layer j ≤ m' := by
      have hle : m_layer j ≤ ∑ i : Fin L, m_layer i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      dsimp only [m', m_layer] at hle ⊢; omega
    have hlayer_only : ∀ S ∈ indH.filter (fun S => partTag S = ⟨j.val + 1, by omega⟩),
        (∀ f, Sum.inr f ∉ S) ∧ (∀ (i : Fin L) (v : Ltype i), Sum.inl ⟨i, v⟩ ∈ S → i = j) ∧
        ∃ v : Ltype j, Sum.inl ⟨j, v⟩ ∈ S := by
      intro S hS
      simp only [indH, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
      obtain ⟨hSind, htag⟩ := hS
      have hnoF : ∀ f, Sum.inr f ∉ S := by
        intro f hf; dsimp only [partTag] at htag
        rw [dif_pos ⟨f, hf⟩] at htag; have h' := congrArg Fin.val htag; dsimp only at h'; omega
      have hJ : ∃ i : Fin L, ∃ v : Ltype i, Sum.inl ⟨i, v⟩ ∈ S := by
        by_contra hno
        dsimp only [partTag] at htag
        rw [dif_neg (fun ⟨f, hf⟩ => hnoF f hf), dif_neg hno] at htag
        have h' := congrArg Fin.val htag; dsimp only at h'; omega
      dsimp only [partTag] at htag
      rw [dif_neg (fun ⟨f, hf⟩ => hnoF f hf), dif_pos hJ] at htag
      have hch_eq : Classical.choose hJ = j := Fin.ext (by have h' := congrArg Fin.val htag; dsimp only at h'; omega)
      have hv0 : ∃ v : Ltype j, Sum.inl ⟨j, v⟩ ∈ S := hch_eq ▸ Classical.choose_spec hJ
      obtain ⟨v₀, hv₀⟩ := hv0
      refine ⟨hnoF, fun i v hiv => ?_, ⟨v₀, hv₀⟩⟩
      by_contra hne
      exact hSind hiv hv₀ (by intro h; exact hne (congrArg Sigma.fst (Sum.inl_injective h))) (Or.inl hne)
    have hbijJ :
        ∑ S ∈ indH.filter (fun S => partTag S = ⟨j.val + 1, by omega⟩), term S =
        ∑ SJ ∈ indJ.erase ∅,
          (1 + Polynomial.X) ^ (m' - m_layer j) *
            ((Polynomial.X : Polynomial ℕ) ^ SJ.card * (1 + Polynomial.X) ^ (m_layer j - SJ.card)) := by
      refine Finset.sum_bij (fun S _ => Finset.univ.filter (fun v : Ltype j => Sum.inl ⟨j, v⟩ ∈ S)) ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨_, _, v₀, hv₀⟩ := hlayer_only S hS
        have hSind : H.IsIndepSet (S : Set U) := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
        rw [Finset.mem_erase]
        refine ⟨Finset.nonempty_iff_ne_empty.mp ⟨v₀, by simp [hv₀]⟩, ?_⟩
        simp only [indJ, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        rw [SimpleGraph.isIndepSet_iff]
        intro a ha b hb hab hadj
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at ha hb
        have hne : (Sum.inl ⟨j, a⟩ : U) ≠ Sum.inl ⟨j, b⟩ := fun h =>
          hab (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl_injective h)).2)
        refine hSind ha hb hne (Or.inr ⟨rfl, ?_⟩)
        rcases a with ⟨a₁, r₁⟩ | k₁ <;> rcases b with ⟨a₂, r₂⟩ | k₂
        · exact hadj
        · exact hadj
        · exact hadj
        · exact hadj
      · intro S₁ hS₁ S₂ hS₂ h
        obtain ⟨hnoF1, hsame1, _⟩ := hlayer_only S₁ hS₁
        obtain ⟨hnoF2, hsame2, _⟩ := hlayer_only S₂ hS₂
        ext (⟨i, v⟩ | f)
        · by_cases hij : i = j
          · subst hij; simpa using Finset.ext_iff.mp h v
          · constructor
            · intro h1; exact (hij (hsame1 i v h1)).elim
            · intro h2; exact (hij (hsame2 i v h2)).elim
        · simp [hnoF1 f, hnoF2 f]
      · intro SJ hSJ
        rw [Finset.mem_erase] at hSJ
        obtain ⟨hne, hSJ_ind⟩ := hSJ
        simp only [indJ, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hSJ_ind
        obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        refine ⟨SJ.map embJ, ?_, ?_⟩
        · simp only [indH, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
          refine ⟨?_, ?_⟩
          · rw [SimpleGraph.isIndepSet_iff]
            intro a ha b hb hab
            simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, embJ] at ha hb
            obtain ⟨v₁, hv₁, rfl⟩ := ha
            obtain ⟨v₂, hv₂, rfl⟩ := hb
            rintro (hneq | ⟨_, hsame⟩)
            · exact hneq rfl
            · have hvne : v₁ ≠ v₂ := fun h => hab (by rw [h])
              refine hSJ_ind hv₁ hv₂ hvne ?_
              rcases v₁ with ⟨a₁, r₁⟩ | k₁ <;> rcases v₂ with ⟨a₂, r₂⟩ | k₂ <;> exact hsame
          · have hnoF : ¬ ∃ f : FerrersIdx d₁ d₂, Sum.inr f ∈ SJ.map embJ := by
              rintro ⟨f, hf⟩; simp [embJ] at hf
            have hJ : ∃ i : Fin L, ∃ v : Ltype i, Sum.inl ⟨i, v⟩ ∈ SJ.map embJ :=
              ⟨j, v₀, Finset.mem_map_of_mem embJ hv₀⟩
            dsimp only [partTag]
            rw [dif_neg hnoF, dif_pos hJ]
            have hch := Classical.choose_spec hJ
            obtain ⟨v', hv'⟩ := hch
            simp only [Finset.mem_map, embJ] at hv'
            obtain ⟨_, _, heq⟩ := hv'
            have hjeq : j = Classical.choose hJ := congrArg Sigma.fst (Sum.inl_injective heq)
            exact Fin.ext (by change (Classical.choose hJ).val + 1 = j.val + 1; rw [← hjeq])
        · ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, embJ]
          constructor
          · rintro ⟨v', hv', h⟩
            have : v' = v := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl_injective h)).2
            exact this ▸ hv'
          · intro hv; exact ⟨v, hv, rfl⟩
      · intro S hS
        obtain ⟨hnoF, hsame, _⟩ := hlayer_only S hS
        have hmap : (Finset.univ.filter (fun v : Ltype j => Sum.inl ⟨j, v⟩ ∈ S)).map embJ = S := by
          ext (⟨i, v⟩ | f)
          · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embJ]
            constructor
            · rintro ⟨v', hv', h⟩; exact h ▸ hv'
            · intro hi
              have hij := hsame i v hi
              subst hij; exact ⟨v, hi, rfl⟩
          · simp [embJ, hnoF f]
        have hcard : S.card = (Finset.univ.filter (fun v : Ltype j => Sum.inl ⟨j, v⟩ ∈ S)).card := by
          conv_lhs => rw [← hmap]
          rw [Finset.card_map]
        have hle : (Finset.univ.filter (fun v : Ltype j => Sum.inl ⟨j, v⟩ ∈ S)).card ≤ m_layer j := by
          rw [← hm_card j]; exact Finset.card_le_univ _
        have hexp : m' - S.card = (m' - m_layer j) + (m_layer j - S.card) := by omega
        dsimp only [term]
        rw [hexp, hcard, pow_add]
        ring
    rw [hbijJ, ← Finset.mul_sum]
    have hcorJ : indepPoly (coronaGraph Hj) = coronaK10Poly ^ p j * (1 + 2 * Polynomial.X) ^ q j := by
      dsimp only [Hj]
      rw [indepPoly_corona_disjointUnion, indepPoly_corona_multiDisjointUnion,
        indepPoly_corona_top (d := 10) (by omega), indepPoly_corona_bot, Fintype.card_fin]
      rfl
    rw [indepPoly_coronaGraph] at hcorJ
    have hconvJ :
        ∑ SJ ∈ Finset.univ.powerset.filter (fun SJ : Finset (Ltype j) => Hj.IsIndepSet (SJ : Set (Ltype j))),
          (Polynomial.X : Polynomial ℕ) ^ SJ.card * (1 + Polynomial.X) ^ (Fintype.card (Ltype j) - SJ.card) =
        ∑ SJ ∈ indJ, (Polynomial.X : Polynomial ℕ) ^ SJ.card * (1 + Polynomial.X) ^ (m_layer j - SJ.card) :=
      Finset.sum_congr (by ext S; simp [indJ]) (fun _ _ => by rw [hm_card j])
    rw [hconvJ] at hcorJ
    have hempJ : (∅ : Finset (Ltype j)) ∈ indJ := by simp [indJ, SimpleGraph.isIndepSet_iff]
    rw [← Finset.add_sum_erase _ _ hempJ] at hcorJ
    simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero] at hcorJ
    calc (1 + Polynomial.X) ^ (m' - m_layer j) *
          ∑ SJ ∈ indJ.erase ∅, (Polynomial.X : Polynomial ℕ) ^ SJ.card * (1 + Polynomial.X) ^ (m_layer j - SJ.card) +
        (1 + Polynomial.X) ^ m'
        = (1 + Polynomial.X) ^ (m' - m_layer j) *
            ((1 + Polynomial.X) ^ m_layer j +
             ∑ SJ ∈ indJ.erase ∅, (Polynomial.X : Polynomial ℕ) ^ SJ.card * (1 + Polynomial.X) ^ (m_layer j - SJ.card)) := by
          rw [mul_add, ← pow_add, Nat.sub_add_cancel hmj_le]; ring
      _ = (1 + Polynomial.X) ^ (m' - m_layer j) * (coronaK10Poly ^ p j * (1 + 2 * Polynomial.X) ^ q j) := by
          rw [hcorJ]
  -- Combine all fibers!
  have hsum_tags := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => htagJ j)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_tags
  have hC_sub : Polynomial.C (L - 1) * (1 + Polynomial.X) ^ m' + (1 + Polynomial.X) ^ m' =
      (L : Polynomial ℕ) * (1 + Polynomial.X) ^ m' := by
    have h1 : (L - 1 : ℕ) + 1 = L := Nat.sub_add_cancel hL
    have hC : Polynomial.C (L - 1 : ℕ) = ((L - 1 : ℕ) : Polynomial ℕ) := rfl
    rw [hC]
    calc ((L - 1 : ℕ) : Polynomial ℕ) * (1 + Polynomial.X) ^ m' + (1 + Polynomial.X) ^ m'
        = (((L - 1 : ℕ) + 1 : ℕ) : Polynomial ℕ) * (1 + Polynomial.X) ^ m' := by push_cast; ring
      _ = (L : Polynomial ℕ) * (1 + Polynomial.X) ^ m' := by rw [h1]
  -- Add `(1 + X)^m'` to both sides and cancel!
  have hplus :
      ((∑ S ∈ indH.filter (fun S => partTag S = ⟨0, by omega⟩), term S) +
       (∑ j : Fin L, ∑ S ∈ indH.filter (fun S => partTag S = ⟨j.val + 1, by omega⟩), term S) +
       (∑ S ∈ indH.filter (fun S => partTag S = ⟨L + 1, by omega⟩), term S) +
       Polynomial.C (L - 1) * (1 + Polynomial.X) ^ m') + (1 + Polynomial.X) ^ m' =
      ((∑ j : Fin L, (1 + Polynomial.X) ^ (m' - m_layer j) *
        (coronaK10Poly ^ p j * (1 + 2 * Polynomial.X) ^ q j)) +
       Polynomial.C (d₁ + d₂) * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1) +
       Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2)) + (1 + Polynomial.X) ^ m' := by
    rw [htag0]
    calc (1 + Polynomial.X) ^ m' +
          (∑ j : Fin L, ∑ S ∈ indH.filter (fun S => partTag S = ⟨j.val + 1, by omega⟩), term S) +
          (∑ S ∈ indH.filter (fun S => partTag S = ⟨L + 1, by omega⟩), term S) +
          Polynomial.C (L - 1) * (1 + Polynomial.X) ^ m' + (1 + Polynomial.X) ^ m'
        = ((∑ j : Fin L, ∑ S ∈ indH.filter (fun S => partTag S = ⟨j.val + 1, by omega⟩), term S) +
            (Polynomial.C (L - 1) * (1 + Polynomial.X) ^ m' + (1 + Polynomial.X) ^ m')) +
          ((∑ S ∈ indH.filter (fun S => partTag S = ⟨L + 1, by omega⟩), term S) +
            (1 + Polynomial.X) ^ m') := by ring
      _ = (∑ j : Fin L, (1 + Polynomial.X) ^ (m' - m_layer j) *
            (coronaK10Poly ^ p j * (1 + 2 * Polynomial.X) ^ q j)) +
          ((1 + Polynomial.X) ^ m' +
            Polynomial.C (d₁ + d₂) * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1) +
            Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2)) := by
          rw [hC_sub, hsum_tags, htagF]
      _ = _ := by ring
  exact Polynomial.ext fun k => by
    have hk := congrArg (fun p : Polynomial ℕ => p.coeff k) hplus
    simp only [Polynomial.coeff_add] at hk ⊢
    dsimp only [m_layer] at hk
    omega

/-! ### Section 7: Elementary Growth Lemmas & Unified Chebyshev Separation Engine -/

/-- `(3 / 2 : ℚ) ^ n ≥ n ^ 2 / 8` for all `n ≥ 4` (elementary 6-line induction). -/
theorem three_halves_pow_ge_sq_div_eight {n : ℕ} (hn : 4 ≤ n) :
    ((n : ℚ) ^ 2) / 8 ≤ (3 / 2 : ℚ) ^ n := by
  by_cases hn4 : n = 4
  · subst hn4; norm_num
  have hn5 : 5 ≤ n := by omega
  induction n, hn5 using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ (3 / 2 : ℚ) k]
    have hk_q : (5 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hstep : (((k + 1 : ℕ) : ℚ) ^ 2) / 8 ≤ ((k : ℚ) ^ 2 / 8) * (3 / 2 : ℚ) := by
      push_cast; nlinarith
    exact le_trans hstep (mul_le_mul_of_nonneg_right (ih (by omega) (by omega)) (by norm_num : (0 : ℚ) ≤ 3 / 2))

/-- `2 ^ n ≥ n` for all `n : ℕ`. -/
theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega

/-- Basic degree-0 and degree-1 coefficients of any graph's independence polynomial. -/
theorem coeff_indepPoly_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (indepPoly G).coeff 0 = 1 := by
  classical
  rw [coeff_indepPoly]
  have heq : Finset.univ.powerset.filter (fun s : Finset V => G.IsNIndepSet 0 s) = {∅} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_singleton, SimpleGraph.isNIndepSet_iff, Finset.card_eq_zero]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; simp [SimpleGraph.isIndepSet_iff], h⟩⟩
  rw [heq, Finset.card_singleton]

theorem coeff_indepPoly_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (indepPoly G).coeff 1 = Fintype.card V := by
  classical
  rw [coeff_indepPoly]
  have heq : Finset.univ.powerset.filter (fun s : Finset V => G.IsNIndepSet 1 s) =
      Finset.univ.image (fun v : V => ({v} : Finset V)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_image, Finset.mem_univ, SimpleGraph.isNIndepSet_iff, Finset.card_eq_one]
    constructor
    · rintro ⟨_, v, rfl⟩; exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩; exact ⟨by simp [SimpleGraph.isIndepSet_iff], v, rfl⟩
  rw [heq, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

/-- Coefficient upper bound on `(1 + X)^n`: every coefficient is `≤ 2^n`. -/
theorem coeff_one_add_X_pow_le (n k : ℕ) :
    ((1 + Polynomial.X : Polynomial ℕ) ^ n).coeff k ≤ 2 ^ n := by
  rw [Polynomial.coeff_one_add_X_pow]
  have hle : Nat.choose n k ≤ ∑ i ∈ Finset.range (n + 1), Nat.choose n i := by
    by_cases hk : k < n + 1
    · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  rw [Nat.sum_range_choose] at hle
  exact hle

/-- Helper: numerical separation margins for `K = 10^6 * L^4`, `L ≥ 2`, `M_ref ≥ 10^3 L K`. -/
private theorem chebyshev_margins_aux {L K : ℕ} {M_ref : ℚ}
    (hL : 2 ≤ L) (hK : K = 10 ^ 6 * L ^ 4) (hM_pos : 0 < M_ref)
    (hM_big : (10 ^ 3 : ℚ) * (L : ℚ) * (K : ℚ) ≤ M_ref) :
    ((2048 * (L : ℚ) ^ 3 / (K : ℚ) ^ 2 + 20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref <
      M_ref / (100 * (L : ℚ) * (K : ℚ)) - (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref) ∧
    ((1 : ℚ) < M_ref / (100 * (L : ℚ) * (K : ℚ)) - (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref) := by
  have hL_q : (2 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  have hL2_q : (4 : ℚ) ≤ (L : ℚ) ^ 2 := by nlinarith only [hL_q]
  have hL3_q : (8 : ℚ) ≤ (L : ℚ) ^ 3 := by nlinarith only [hL_q, hL2_q]
  have hL4_q : (16 : ℚ) ≤ (L : ℚ) ^ 4 := by nlinarith only [hL_q, hL3_q]
  have hK_q : (K : ℚ) = 10 ^ 6 * (L : ℚ) ^ 4 := by exact_mod_cast hK
  have hK_ge : (10 ^ 6 : ℚ) ≤ (K : ℚ) := by linarith only [hK_q, hL4_q]
  have hK_pos : (0 : ℚ) < (K : ℚ) := by linarith only [hK_ge]
  have hL_pos : (0 : ℚ) < (L : ℚ) := by linarith only [hL_q]
  have h34 : (L : ℚ) ^ 3 ≤ (L : ℚ) ^ 4 := by nlinarith only [hL_q, hL3_q]
  constructor
  · have h1 : (2048 * (L : ℚ) ^ 3 + 40 * (L : ℚ) ^ 2) * (100 * (L : ℚ)) < (K : ℚ) := by
      have hrew : (2048 * (L : ℚ) ^ 3 + 40 * (L : ℚ) ^ 2) * (100 * (L : ℚ)) =
          204800 * (L : ℚ) ^ 4 + 4000 * (L : ℚ) ^ 3 := by ring
      rw [hrew, hK_q]
      linarith only [h34, hL4_q]
    have h2 : (2048 * (L : ℚ) ^ 3 + 40 * (L : ℚ) ^ 2) / (K : ℚ) ^ 2 < 1 / (100 * (L : ℚ) * (K : ℚ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hrew : (2048 * (L : ℚ) ^ 3 + 40 * (L : ℚ) ^ 2) * (100 * (L : ℚ) * (K : ℚ)) =
          ((2048 * (L : ℚ) ^ 3 + 40 * (L : ℚ) ^ 2) * (100 * (L : ℚ))) * (K : ℚ) := by ring
      rw [hrew, one_mul, sq (K : ℚ)]
      exact mul_lt_mul_of_pos_right h1 hK_pos
    have h3 := mul_lt_mul_of_pos_right h2 hM_pos
    have hl : (2048 * (L : ℚ) ^ 3 / (K : ℚ) ^ 2 + 20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref +
        (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref =
        (2048 * (L : ℚ) ^ 3 + 40 * (L : ℚ) ^ 2) / (K : ℚ) ^ 2 * M_ref := by ring
    have hr : 1 / (100 * (L : ℚ) * (K : ℚ)) * M_ref = M_ref / (100 * (L : ℚ) * (K : ℚ)) := by ring
    linarith only [h3, hl, hr]
  · have h1 : (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref ≤ M_ref / (200 * (L : ℚ) * (K : ℚ)) := by
      have hdiv : (20 * (L : ℚ) ^ 2) / (K : ℚ) ^ 2 ≤ 1 / (200 * (L : ℚ) * (K : ℚ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h4000 : 4000 * (L : ℚ) ^ 3 ≤ (K : ℚ) := by rw [hK_q]; linarith only [h34, hL4_q]
        have hrew1 : 20 * (L : ℚ) ^ 2 * (200 * (L : ℚ) * (K : ℚ)) = (4000 * (L : ℚ) ^ 3) * (K : ℚ) := by ring
        rw [hrew1, one_mul, sq (K : ℚ)]
        exact mul_le_mul_of_nonneg_right h4000 (le_of_lt hK_pos)
      have hmul := mul_le_mul_of_nonneg_right hdiv (le_of_lt hM_pos)
      have hrew2 : 1 / (200 * (L : ℚ) * (K : ℚ)) * M_ref = M_ref / (200 * (L : ℚ) * (K : ℚ)) := by ring
      linarith only [hmul, hrew2]
    have h2 : (5 : ℚ) ≤ M_ref / (200 * (L : ℚ) * (K : ℚ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hM_big]
    have h3 : M_ref / (100 * (L : ℚ) * (K : ℚ)) = 2 * (M_ref / (200 * (L : ℚ) * (K : ℚ))) := by ring
    linarith only [h1, h2, h3]

/-- Helper: Chebyshev upper bound at any index `idx` separated by `≥ K^2 / 4` from all layer means. -/
private theorem chebyshev_far_coeff_bound {L m' r Tmax K : ℕ}
    (P : ℕ → Polynomial ℕ) (T : Fin L → Polynomial ℕ) (M_ref : ℚ)
    (hK_pos : (0 : ℚ) < (K : ℚ))
    (hdecomp : ∀ t ≤ Tmax,
      P t + Polynomial.C (L - 1) * (1 + Polynomial.X) ^ m' =
        (∑ j : Fin L, T j) +
        Polynomial.C r * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1) +
        Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2))
    (hmass_lo : ∀ j : Fin L, (2 / 3 : ℚ) * M_ref ≤ polyMass (T j))
    (hmass_hi : ∀ j : Fin L, polyMass (T j) ≤ M_ref)
    (hvar_hi : ∀ j : Fin L, polyVar (T j) ≤ 128 * (L : ℚ) ^ 2 * (K : ℚ) ^ 2)
    (herr_hi : ((L + r + Tmax : ℕ) : ℚ) * (2 : ℚ) ^ m' ≤
      (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref)
    (hM_pos : 0 < M_ref)
    {t idx : ℕ} (ht : t ≤ Tmax)
    (hdist_all : ∀ u : Fin L, (K : ℚ) ^ 2 / 4 ≤ |(idx : ℚ) - polyMean (T u)|) :
    ((P t).coeff idx : ℚ) ≤
      (2048 * (L : ℚ) ^ 3 / (K : ℚ) ^ 2 + 20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref := by
  have hTu_hi : ∀ u : Fin L, ((T u).coeff idx : ℚ) ≤ (2048 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref := by
    intro u
    have hmu_pos : 0 < polyMass (T u) := by linarith only [hmass_lo u, hM_pos]
    have hch := chebyshev_single hmu_pos (t := (K : ℚ) ^ 2 / 4) (by positivity) (hdist_all u)
    have hvar_u := hvar_hi u
    have hmass_u := hmass_hi u
    have h1 : polyVar (T u) / ((K : ℚ) ^ 2 / 4) ^ 2 ≤ 2048 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2 := by
      have hK4 : (0 : ℚ) < ((K : ℚ) ^ 2 / 4) ^ 2 := by positivity
      rw [div_le_iff₀ hK4]
      have hrew : 2048 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2 * ((K : ℚ) ^ 2 / 4) ^ 2 =
          128 * (L : ℚ) ^ 2 * (K : ℚ) ^ 2 := by field_simp; ring
      rw [hrew]; exact hvar_u
    calc ((T u).coeff idx : ℚ)
        ≤ (polyVar (T u) / ((K : ℚ) ^ 2 / 4) ^ 2) * polyMass (T u) := hch
      _ ≤ (2048 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref :=
          mul_le_mul h1 hmass_u (le_of_lt hmu_pos) (by positivity)
  have hsum_Tu : (∑ u : Fin L, ((T u).coeff idx : ℚ)) ≤
      (2048 * (L : ℚ) ^ 3 / (K : ℚ) ^ 2) * M_ref := by
    calc ∑ u : Fin L, ((T u).coeff idx : ℚ)
        ≤ ∑ _u : Fin L, (2048 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref := Finset.sum_le_sum fun u _ => hTu_hi u
      _ = (L : ℚ) * ((2048 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref) := by simp
      _ = (2048 * (L : ℚ) ^ 3 / (K : ℚ) ^ 2) * M_ref := by ring
  have hcoeff := congrArg (fun p : Polynomial ℕ => p.coeff idx) (hdecomp t ht)
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff] at hcoeff
  have hferr1 : (Polynomial.C r * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1)).coeff idx ≤ r * 2 ^ m' := by
    rw [show Polynomial.C r * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1) =
        Polynomial.C r * (Polynomial.X ^ 1 * (1 + Polynomial.X) ^ (m' - 1)) by ring,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs
    · calc r * ((1 + Polynomial.X : Polynomial ℕ) ^ (m' - 1)).coeff (idx - 1)
          ≤ r * 2 ^ (m' - 1) := Nat.mul_le_mul_left r (coeff_one_add_X_pow_le _ _)
        _ ≤ r * 2 ^ m' := Nat.mul_le_mul_left r (Nat.pow_le_pow_right (by omega) (Nat.sub_le m' 1))
    · simp
  have hferr2 : (Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2)).coeff idx ≤ Tmax * 2 ^ m' := by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs
    · calc t * ((1 + Polynomial.X : Polynomial ℕ) ^ (m' - 2)).coeff (idx - 2)
          ≤ Tmax * 2 ^ (m' - 2) := Nat.mul_le_mul ht (coeff_one_add_X_pow_le _ _)
        _ ≤ Tmax * 2 ^ m' := Nat.mul_le_mul_left Tmax (Nat.pow_le_pow_right (by omega) (Nat.sub_le m' 2))
    · simp
  have hnat_hi : (P t).coeff idx ≤
      (∑ u : Fin L, (T u).coeff idx) + (L + r + Tmax) * 2 ^ m' := by
    have : r * 2 ^ m' + Tmax * 2 ^ m' ≤ (L + r + Tmax) * 2 ^ m' := by
      calc r * 2 ^ m' + Tmax * 2 ^ m' = (r + Tmax) * 2 ^ m' := by ring
        _ ≤ (L + r + Tmax) * 2 ^ m' := Nat.mul_le_mul_right _ (by omega)
    omega
  have hq_hi : ((P t).coeff idx : ℚ) ≤
      (∑ u : Fin L, ((T u).coeff idx : ℚ)) + ((L + r + Tmax : ℕ) : ℚ) * (2 : ℚ) ^ m' := by
    exact_mod_cast hnat_hi
  have hadd : (2048 * (L : ℚ) ^ 3 / (K : ℚ) ^ 2 + 20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref =
      (2048 * (L : ℚ) ^ 3 / (K : ℚ) ^ 2) * M_ref + (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref := by ring
  linarith only [hq_hi, hsum_Tu, herr_hi, hadd]

/-- Unified Chebyshev separation engine: applies to BOTH `bipLChain` AND `coronaLJoin`. -/
theorem strict_modes_of_chebyshev_mixture {L m' r Tmax K : ℕ}
    (hL : 2 ≤ L) (hm' : 4 ≤ m') (heven : Even (m' - 2)) (hT : m' < Tmax)
    (hK : K = 10 ^ 6 * L ^ 4)
    (P : ℕ → Polynomial ℕ) (T : Fin L → Polynomial ℕ) (M_ref : ℚ)
    (hM_pos : 0 < M_ref)
    (hdeg : ∀ t ≤ Tmax, (P t).natDegree = m')
    (h0 : ∀ t ≤ Tmax, (P t).coeff 0 = 1)
    (h1 : (P 0).coeff 1 = 2 * m')
    (hdecomp : ∀ t ≤ Tmax,
      P t + Polynomial.C (L - 1) * (1 + Polynomial.X) ^ m' =
        (∑ j : Fin L, T j) +
        Polynomial.C r * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1) +
        Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2))
    (hmass_lo : ∀ j : Fin L, (2 / 3 : ℚ) * M_ref ≤ polyMass (T j))
    (hmass_hi : ∀ j : Fin L, polyMass (T j) ≤ M_ref)
    (hmean_gap : ∀ j : Fin (L - 1),
      ((K : ℚ) ^ 2) ≤ polyMean (T ⟨j.val + 1, by omega⟩) - polyMean (T ⟨j.val, by omega⟩))
    (hmean_lo : (4 * (K : ℚ) ^ 2) ≤ polyMean (T ⟨0, by omega⟩))
    (hmean_hi : polyMean (T ⟨L - 1, by omega⟩) + 4 * (K : ℚ) ^ 2 ≤ (m' : ℚ))
    (hvar_hi : ∀ j : Fin L, polyVar (T j) ≤ 128 * (L : ℚ) ^ 2 * (K : ℚ) ^ 2)
    (herr_hi : ((L + r + Tmax : ℕ) : ℚ) * (2 : ℚ) ^ m' ≤
      (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref)
    (hend_hi : ∀ t ≤ Tmax, ((P t).coeff m' : ℚ) ≤ (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref)
    (hM_big : (10 ^ 3 : ℚ) * (L : ℚ) * (K : ℚ) ≤ M_ref) :
    ∃ t : ℕ, t ≤ Tmax ∧ HasAtLeastLStrictModes (P t) L := by
  have hL_q : (2 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  have hL2_q : (4 : ℚ) ≤ (L : ℚ) ^ 2 := by nlinarith only [hL_q]
  have hL3_q : (8 : ℚ) ≤ (L : ℚ) ^ 3 := by nlinarith only [hL_q, hL2_q]
  have hL4_q : (16 : ℚ) ≤ (L : ℚ) ^ 4 := by nlinarith only [hL_q, hL3_q]
  have hK_q : (K : ℚ) = 10 ^ 6 * (L : ℚ) ^ 4 := by exact_mod_cast hK
  have hK_ge : (10 ^ 6 : ℚ) ≤ (K : ℚ) := by linarith only [hK_q, hL4_q]
  have hK2_ge : (10 ^ 12 : ℚ) ≤ (K : ℚ) ^ 2 := by nlinarith only [hK_ge]
  have hK_pos : (0 : ℚ) < (K : ℚ) := by linarith only [hK_ge]
  have hL_pos : (0 : ℚ) < (L : ℚ) := by linarith only [hL_q]
  -- Verify `P t = P 0 + C t * X^2 * (1 + X)^(m' - 2)` from `hdecomp`
  have hshift : ∀ t ≤ Tmax,
      P t = P 0 + Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2) := by
    intro t ht
    have hd0 := hdecomp 0 (Nat.zero_le Tmax)
    have hdt := hdecomp t ht
    simp only [map_zero, zero_mul, add_zero] at hd0
    have hadd : P t + Polynomial.C (L - 1) * (1 + Polynomial.X) ^ m' =
        (P 0 + Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2)) +
          Polynomial.C (L - 1) * (1 + Polynomial.X) ^ m' := by
      rw [hdt, ← hd0]; ring
    exact Polynomial.ext fun k => by
      have hk := congrArg (fun p : Polynomial ℕ => p.coeff k) hadd
      simp only [Polynomial.coeff_add] at hk ⊢
      omega
  -- Set Chebyshev radius `R = 24 * L * K`
  let R : ℕ := 24 * L * K
  have hR_pos : 1 ≤ R := by
    dsimp only [R]; subst hK
    have h1 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L (by omega)
    nlinarith only [hL, h1]
  have hR_q : (R : ℚ) = 24 * (L : ℚ) * (K : ℚ) := by dsimp only [R]; push_cast; ring
  have hR_small : (R : ℚ) < (K : ℚ) ^ 2 / 4 := by
    have h14 : (L : ℚ) ≤ (L : ℚ) ^ 4 := by nlinarith only [hL_q, hL2_q, hL3_q]
    have hLK : 96 * (L : ℚ) < (K : ℚ) := by rw [hK_q]; linarith only [h14, hL4_q]
    rw [hR_q]; nlinarith only [hLK, hK_pos]
  -- Monotonicity of `polyMean (T j)`
  have hmean_mono : ∀ i j : Fin L, i.val ≤ j.val → polyMean (T i) ≤ polyMean (T j) := by
    intro i j hij
    induction hdiff : j.val - i.val generalizing i j with
    | zero =>
      have : i = j := Fin.ext (by omega)
      subst this; exact le_refl _
    | succ d ih =>
      have hgap := hmean_gap ⟨i.val, by omega⟩
      have h2 := ih ⟨i.val + 1, by omega⟩ j (by dsimp; omega) (by dsimp; omega)
      have hi_eq : (⟨i.val, by omega⟩ : Fin L) = i := Fin.ext rfl
      rw [hi_eq] at hgap
      linarith only [hgap, h2, hK2_ge]
  -- Choose peak indices `a j` via `chebyshev_peak`
  have hex_a : ∀ j : Fin L,
      ∃ a : ℕ, |(a : ℚ) - polyMean (T j)| < (R : ℚ) ∧
        (M_ref / (100 * (L : ℚ) * (K : ℚ))) ≤ ((T j).coeff a : ℚ) := by
    intro j
    have hmj_pos : 0 < polyMass (T j) := by linarith only [hmass_lo j, hM_pos]
    have hvar_R : 4 * polyVar (T j) ≤ (R : ℚ) ^ 2 := by
      have hsq : 4 * (128 * (L : ℚ) ^ 2 * (K : ℚ) ^ 2) ≤ (24 * (L : ℚ) * (K : ℚ)) ^ 2 := by
        have hnn : (0 : ℚ) ≤ (L : ℚ) ^ 2 * (K : ℚ) ^ 2 := by positivity
        have hrew : (24 * (L : ℚ) * (K : ℚ)) ^ 2 = 576 * ((L : ℚ) ^ 2 * (K : ℚ) ^ 2) := by ring
        rw [hrew]; linarith only [hnn]
      rw [hR_q]; linarith only [hsq, hvar_hi j]
    obtain ⟨a, _, ha_dist, ha_ge⟩ := chebyshev_peak hmj_pos hR_pos hvar_R
    refine ⟨a, ha_dist, ?_⟩
    have hLK_ge : (1 : ℚ) ≤ (L : ℚ) * (K : ℚ) := by nlinarith only [hL_q, hK_ge]
    have hden_le : 2 * (2 * (R : ℚ) + 1) ≤ 100 * (L : ℚ) * (K : ℚ) := by
      rw [hR_q]; linarith only [hLK_ge]
    have hpos_d : (0 : ℚ) < 2 * (R : ℚ) + 1 := by rw [hR_q]; linarith only [hLK_ge]
    have h1 : M_ref / (2 * (2 * (R : ℚ) + 1)) ≤ (3 : ℚ) / (4 * (2 * (R : ℚ) + 1)) * polyMass (T j) := by
      have hrew : (3 : ℚ) / (4 * (2 * (R : ℚ) + 1)) * ((2 / 3 : ℚ) * M_ref) =
          M_ref / (2 * (2 * (R : ℚ) + 1)) := by field_simp; ring
      rw [← hrew]
      exact mul_le_mul_of_nonneg_left (hmass_lo j) (by positivity)
    have h2 : M_ref / (100 * (L : ℚ) * (K : ℚ)) ≤ M_ref / (2 * (2 * (R : ℚ) + 1)) :=
      div_le_div_of_nonneg_left (le_of_lt hM_pos) (by positivity) hden_le
    linarith only [ha_ge, h1, h2]
  let a : Fin L → ℕ := fun j => Classical.choose (hex_a j)
  have ha_dist : ∀ j : Fin L, |(a j : ℚ) - polyMean (T j)| < (R : ℚ) :=
    fun j => (Classical.choose_spec (hex_a j)).1
  have ha_ge : ∀ j : Fin L, M_ref / (100 * (L : ℚ) * (K : ℚ)) ≤ ((T j).coeff (a j) : ℚ) :=
    fun j => (Classical.choose_spec (hex_a j)).2
  -- Define boundary / midpoint indices `b : Fin (L + 1) → ℕ`
  let b : Fin (L + 1) → ℕ := fun j =>
    if h0 : j.val = 0 then 0
    else if hL' : j.val = L then m'
    else Nat.floor ((polyMean (T ⟨j.val - 1, by omega⟩) + polyMean (T ⟨j.val, by omega⟩)) / 2)
  have hb0 : b ⟨0, by omega⟩ = 0 := by simp [b]
  have hbL : b ⟨L, by omega⟩ = m' := by simp [b, show L ≠ 0 by omega]
  have hb_mid_bounds : ∀ (j : Fin (L + 1)) (hj1 : 1 ≤ j.val) (hjL : j.val < L),
      let mid := (polyMean (T ⟨j.val - 1, by omega⟩) + polyMean (T ⟨j.val, by omega⟩)) / 2
      mid - 1 < (b j : ℚ) ∧ (b j : ℚ) ≤ mid := by
    intro j hj1 hjL mid
    have hne0 : j.val ≠ 0 := by omega
    have hneL : j.val ≠ L := by omega
    have hbj : b j = Nat.floor mid := by
      dsimp only [b]; rw [dif_neg hne0, dif_neg hneL]
    have hmid_nn : 0 ≤ mid := by
      have h1 : 0 ≤ polyMean (T ⟨j.val - 1, by omega⟩) :=
        le_trans (by linarith only [hK2_ge]) (le_trans hmean_lo (hmean_mono ⟨0, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega)))
      have h2 : 0 ≤ polyMean (T ⟨j.val, by omega⟩) :=
        le_trans (by linarith only [hK2_ge]) (le_trans hmean_lo (hmean_mono ⟨0, by omega⟩ ⟨j.val, by omega⟩ (by dsimp; omega)))
      dsimp only [mid]; linarith only [h1, h2]
    rw [hbj]
    exact ⟨by linarith only [Nat.lt_floor_add_one mid], Nat.floor_le hmid_nn⟩
  -- Ordering `b j < a j < b (j + 1)`
  have hord : ∀ j : Fin L, b ⟨j.val, by omega⟩ < a j ∧ a j < b ⟨j.val + 1, by omega⟩ := by
    intro j
    have ha_bounds := abs_lt.mp (ha_dist j)
    constructor
    · by_cases hj0 : j.val = 0
      · have hbj : b ⟨j.val, by omega⟩ = 0 := by dsimp only [b]; rw [dif_pos hj0]
        rw [hbj]
        have hmu : 4 * (K : ℚ) ^ 2 ≤ polyMean (T j) := by
          have : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [this]; exact hmean_lo
        have hpos : (0 : ℚ) < (a j : ℚ) := by linarith only [ha_bounds.1, hR_small, hmu, hK2_ge]
        exact_mod_cast hpos
      · have hmb := hb_mid_bounds ⟨j.val, by omega⟩ (by dsimp; omega) (by dsimp; exact j.isLt)
        dsimp only at hmb
        have hgap := hmean_gap ⟨j.val - 1, by omega⟩
        have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
        rw [hjeq] at hgap
        have hj_self : (⟨j.val, by omega⟩ : Fin L) = j := Fin.ext rfl
        rw [hj_self] at hmb
        have hlt_q : (b ⟨j.val, by omega⟩ : ℚ) < (a j : ℚ) := by
          linarith only [hmb.2, hgap, ha_bounds.1, hR_small]
        exact_mod_cast hlt_q
    · by_cases hjL : j.val + 1 = L
      · have hbj : b ⟨j.val + 1, by omega⟩ = m' := by
          dsimp only [b]; rw [dif_neg (by omega), dif_pos hjL]
        rw [hbj]
        have hmu : polyMean (T j) + 4 * (K : ℚ) ^ 2 ≤ (m' : ℚ) := by
          have : j = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; exact hmean_hi
        have hlt_q : (a j : ℚ) < (m' : ℚ) := by linarith only [ha_bounds.2, hR_small, hmu, hK2_ge]
        exact_mod_cast hlt_q
      · have hmb := hb_mid_bounds ⟨j.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        dsimp only at hmb
        have hgap := hmean_gap ⟨j.val, by omega⟩
        have hj1 : (⟨j.val + 1 - 1, by omega⟩ : Fin L) = j := Fin.ext rfl
        have hj_self : (⟨j.val, by omega⟩ : Fin L) = j := Fin.ext rfl
        rw [hj1] at hmb
        rw [hj_self] at hgap
        have hlt_q : (a j : ℚ) < (b ⟨j.val + 1, by omega⟩ : ℚ) := by
          linarith only [hmb.1, hgap, ha_bounds.2, hR_small, hK2_ge]
        exact_mod_cast hlt_q
  -- Lower bound on `(P t).coeff (a j)` and upper bound on `(P t).coeff (b i)` uniformly in `t ≤ Tmax`
  have hPt_lo : ∀ t ≤ Tmax, ∀ j : Fin L,
      M_ref / (100 * (L : ℚ) * (K : ℚ)) - (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref ≤
        ((P t).coeff (a j) : ℚ) := by
    intro t ht j
    have hcoeff := congrArg (fun p : Polynomial ℕ => p.coeff (a j)) (hdecomp t ht)
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff] at hcoeff
    have hTj_le : (T j).coeff (a j) ≤ ∑ u : Fin L, (T u).coeff (a j) :=
      Finset.single_le_sum (f := fun u : Fin L => (T u).coeff (a j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hsub_le : (L - 1) * ((1 + Polynomial.X : Polynomial ℕ) ^ m').coeff (a j) ≤
        (L + r + Tmax) * 2 ^ m' := by
      have h1 := coeff_one_add_X_pow_le m' (a j)
      have h2 : L - 1 ≤ L + r + Tmax := by omega
      exact Nat.mul_le_mul h2 h1
    have hq_eq : ((T j).coeff (a j) : ℚ) ≤
        ((P t).coeff (a j) : ℚ) + (((L - 1) * ((1 + Polynomial.X : Polynomial ℕ) ^ m').coeff (a j) : ℕ) : ℚ) := by
      have hnat : (T j).coeff (a j) ≤ (P t).coeff (a j) + (L - 1) * ((1 + Polynomial.X : Polynomial ℕ) ^ m').coeff (a j) := by
        omega
      exact_mod_cast hnat
    have hq_sub : (((L - 1) * ((1 + Polynomial.X : Polynomial ℕ) ^ m').coeff (a j) : ℕ) : ℚ) ≤
        (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref := by
      have hnat_q : (((L - 1) * ((1 + Polynomial.X : Polynomial ℕ) ^ m').coeff (a j) : ℕ) : ℚ) ≤
          ((L + r + Tmax : ℕ) : ℚ) * (2 : ℚ) ^ m' := by exact_mod_cast hsub_le
      exact le_trans hnat_q herr_hi
    linarith only [hq_eq, hq_sub, ha_ge j]
  have hPt_hi_mid : ∀ t ≤ Tmax, ∀ i : Fin (L + 1), 1 ≤ i.val → i.val < L →
      ((P t).coeff (b i) : ℚ) ≤
        (2048 * (L : ℚ) ^ 3 / (K : ℚ) ^ 2 + 20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref := by
    intro t ht i hi1 hiL
    have hmb := hb_mid_bounds i hi1 hiL
    dsimp only at hmb
    have hgap := hmean_gap ⟨i.val - 1, by omega⟩
    have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin L) = ⟨i.val, hiL⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq] at hgap
    refine chebyshev_far_coeff_bound P T M_ref hK_pos hdecomp hmass_lo hmass_hi hvar_hi herr_hi hM_pos ht ?_
    intro u
    by_cases hu : u.val ≤ i.val - 1
    · have hle := hmean_mono u ⟨i.val - 1, by omega⟩ (by dsimp; exact hu)
      have hpos : (K : ℚ) ^ 2 / 4 ≤ (b i : ℚ) - polyMean (T u) := by
        linarith only [hmb.1, hgap, hle, hK2_ge]
      exact le_trans hpos (le_abs_self _)
    · have hge := hmean_mono ⟨i.val, hiL⟩ u (by dsimp; omega)
      have hpos : (K : ℚ) ^ 2 / 4 ≤ polyMean (T u) - (b i : ℚ) := by
        linarith only [hmb.2, hgap, hge, hK2_ge]
      rw [abs_sub_comm]
      exact le_trans hpos (le_abs_self _)
  obtain ⟨hmargin, hpos_rhs⟩ := chebyshev_margins_aux hL hK hM_pos hM_big
  -- Check strict separation `hsep` at EVERY `b j` and `b (j + 1)`
  have hsep : ∀ t ≤ Tmax, ∀ j : Fin L,
      (P t).coeff (b ⟨j.val, by omega⟩) < (P t).coeff (a j) ∧
      (P t).coeff (b ⟨j.val + 1, by omega⟩) < (P t).coeff (a j) := by
    intro t ht j
    have hlo := hPt_lo t ht j
    constructor
    · by_cases hj0 : j.val = 0
      · have hbj : b ⟨j.val, by omega⟩ = 0 := by dsimp only [b]; rw [dif_pos hj0]
        rw [hbj, h0 t ht]
        have hlt_q : (1 : ℚ) < ((P t).coeff (a j) : ℚ) := lt_of_lt_of_le hpos_rhs hlo
        exact_mod_cast hlt_q
      · have hhi := hPt_hi_mid t ht ⟨j.val, by omega⟩ (by dsimp; omega) (by dsimp; exact j.isLt)
        have hlt_q : ((P t).coeff (b ⟨j.val, by omega⟩) : ℚ) < ((P t).coeff (a j) : ℚ) := by linarith only [hhi, hlo, hmargin]
        exact_mod_cast hlt_q
    · by_cases hjL : j.val + 1 = L
      · have hbj : b ⟨j.val + 1, by omega⟩ = m' := by
          dsimp only [b]; rw [dif_neg (by omega), dif_pos hjL]
        rw [hbj]
        have hhi := hend_hi t ht
        have hlt_q : ((P t).coeff m' : ℚ) < ((P t).coeff (a j) : ℚ) := by
          have hnn : (0 : ℚ) ≤ (2048 * (L : ℚ) ^ 3 / (K : ℚ) ^ 2) * M_ref := by positivity
          have hle_m : (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref ≤
              (2048 * (L : ℚ) ^ 3 / (K : ℚ) ^ 2 + 20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref := by
            have hadd : (2048 * (L : ℚ) ^ 3 / (K : ℚ) ^ 2 + 20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref =
                (2048 * (L : ℚ) ^ 3 / (K : ℚ) ^ 2) * M_ref + (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref := by ring
            linarith only [hnn, hadd]
          linarith only [hhi, hlo, hmargin, hle_m]
        exact_mod_cast hlt_q
      · have hhi := hPt_hi_mid t ht ⟨j.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hlt_q : ((P t).coeff (b ⟨j.val + 1, by omega⟩) : ℚ) < ((P t).coeff (a j) : ℚ) := by linarith only [hhi, hlo, hmargin]
        exact_mod_cast hlt_q
  exact exists_strict_modes_of_separated_ferrers hL hm' heven hT P hdeg (h0 0 (Nat.zero_le _)) h1
    hshift a b hb0 hbL hord hsep

/-! ### Section 8: Zero-Log Rational Height Matching (`bipQ`, `corQ`) & Theorem 1.3 Proofs -/

/-- Largest integer `q` with `(3/2)^q ≤ (31/16)^k` (`2^q * 31^k ≥ 3^q * 16^k`). -/
private theorem bipQ_exists (k : ℕ) : ∃ q : ℕ, 2 ^ (q + 1) * 31 ^ k < 3 ^ (q + 1) * 16 ^ k := by
  refine ⟨2 * k, ?_⟩
  have h1 : 2 ^ (2 * k) * 31 ^ k ≤ 3 ^ (2 * k) * 16 ^ k := by
    have hl : 2 ^ (2 * k) * 31 ^ k = (2 ^ 2 * 31) ^ k := by rw [mul_pow, pow_mul]
    have hr : 3 ^ (2 * k) * 16 ^ k = (3 ^ 2 * 16) ^ k := by rw [mul_pow, pow_mul]
    rw [hl, hr]
    exact Nat.pow_le_pow_left (by omega) k
  rw [pow_succ, pow_succ]
  have hpos : 0 < 3 ^ (2 * k) * 16 ^ k := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  nlinarith

noncomputable def bipQ (k : ℕ) : ℕ := Nat.find (bipQ_exists k)

theorem bipQ_le (k : ℕ) : (3 / 2 : ℚ) ^ bipQ k ≤ (31 / 16 : ℚ) ^ k := by
  cases hq : bipQ k with
  | zero =>
    rw [pow_zero]; exact one_le_pow₀ (by norm_num)
  | succ q' =>
    have hnot : ¬ (2 ^ (q' + 1) * 31 ^ k < 3 ^ (q' + 1) * 16 ^ k) :=
      Nat.find_min (bipQ_exists k) (by change q' < bipQ k; rw [hq]; exact Nat.lt_succ_self q')
    have hnat : 3 ^ (q' + 1) * 16 ^ k ≤ 2 ^ (q' + 1) * 31 ^ k := by omega
    have hq_ineq : (3 : ℚ) ^ (q' + 1) * (16 : ℚ) ^ k ≤ (2 : ℚ) ^ (q' + 1) * (31 : ℚ) ^ k := by
      exact_mod_cast hnat
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

theorem bipQ_gt (k : ℕ) : (31 / 16 : ℚ) ^ k < (3 / 2 : ℚ) ^ (bipQ k + 1) := by
  have hspec : 2 ^ (bipQ k + 1) * 31 ^ k < 3 ^ (bipQ k + 1) * 16 ^ k := Nat.find_spec (bipQ_exists k)
  have hq_ineq : (2 : ℚ) ^ (bipQ k + 1) * (31 : ℚ) ^ k < (3 : ℚ) ^ (bipQ k + 1) * (16 : ℚ) ^ k := by
    exact_mod_cast hspec
  rw [div_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem bipQ_le_two_mul (k : ℕ) : bipQ k ≤ 2 * k := by
  apply Nat.find_min' (bipQ_exists k)
  have h1 : 2 ^ (2 * k) * 31 ^ k ≤ 3 ^ (2 * k) * 16 ^ k := by
    have hl : 2 ^ (2 * k) * 31 ^ k = (2 ^ 2 * 31) ^ k := by rw [mul_pow, pow_mul]
    have hr : 3 ^ (2 * k) * 16 ^ k = (3 ^ 2 * 16) ^ k := by rw [mul_pow, pow_mul]
    rw [hl, hr]
    exact Nat.pow_le_pow_left (by omega) k
  rw [pow_succ, pow_succ]
  have hpos : 0 < 3 ^ (2 * k) * 16 ^ k := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  nlinarith

theorem bipQ_step_ge (k d : ℕ) (hd : 1 ≤ d) : bipQ k + 8 * d ≤ bipQ (k + 5 * d) := by
  have h5 : (3 / 2 : ℚ) ^ 8 < (31 / 16 : ℚ) ^ 5 := by norm_num
  have hpow : (3 / 2 : ℚ) ^ (8 * d) < (31 / 16 : ℚ) ^ (5 * d) := by
    rw [pow_mul, pow_mul]
    exact pow_lt_pow_left₀ h5 (by positivity) (by omega)
  have hlt : (3 / 2 : ℚ) ^ (bipQ k + 8 * d) < (3 / 2 : ℚ) ^ (bipQ (k + 5 * d) + 1) := by
    calc (3 / 2 : ℚ) ^ (bipQ k + 8 * d)
        = (3 / 2 : ℚ) ^ bipQ k * (3 / 2 : ℚ) ^ (8 * d) := pow_add _ _ _
      _ < (31 / 16 : ℚ) ^ k * (31 / 16 : ℚ) ^ (5 * d) :=
          mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (bipQ_le k) hpow (by positivity) (by positivity)
      _ = (31 / 16 : ℚ) ^ (k + 5 * d) := (pow_add _ _ _).symm
      _ < (3 / 2 : ℚ) ^ (bipQ (k + 5 * d) + 1) := bipQ_gt (k + 5 * d)
  by_contra hge
  have hle : bipQ (k + 5 * d) + 1 ≤ bipQ k + 8 * d := by omega
  have hpow_le : (3 / 2 : ℚ) ^ (bipQ (k + 5 * d) + 1) ≤ (3 / 2 : ℚ) ^ (bipQ k + 8 * d) :=
    pow_le_pow_right₀ (by norm_num) hle
  linarith

/-- Largest integer `q` with `(3/2)^q ≤ 6^k`. -/
private theorem corQ_exists (k : ℕ) : ∃ q : ℕ, 2 ^ (q + 1) * 6 ^ k < 3 ^ (q + 1) := by
  refine ⟨5 * k, ?_⟩
  have h1 : 2 ^ (5 * k) * 6 ^ k ≤ 3 ^ (5 * k) := by
    have hl : 2 ^ (5 * k) * 6 ^ k = (2 ^ 5 * 6) ^ k := by rw [mul_pow, pow_mul]
    have hr : 3 ^ (5 * k) = (3 ^ 5) ^ k := by rw [pow_mul]
    rw [hl, hr]
    exact Nat.pow_le_pow_left (by omega) k
  rw [pow_succ, pow_succ]
  have hpos : 0 < 3 ^ (5 * k) := Nat.pow_pos (by omega)
  nlinarith

noncomputable def corQ (k : ℕ) : ℕ := Nat.find (corQ_exists k)

theorem corQ_le (k : ℕ) : (3 / 2 : ℚ) ^ corQ k ≤ (6 : ℚ) ^ k := by
  cases hq : corQ k with
  | zero => rw [pow_zero]; exact one_le_pow₀ (by norm_num)
  | succ q' =>
    have hnot : ¬ (2 ^ (q' + 1) * 6 ^ k < 3 ^ (q' + 1)) :=
      Nat.find_min (corQ_exists k) (by change q' < corQ k; rw [hq]; exact Nat.lt_succ_self q')
    have hnat : 3 ^ (q' + 1) ≤ 2 ^ (q' + 1) * 6 ^ k := by omega
    have hq_ineq : (3 : ℚ) ^ (q' + 1) ≤ (2 : ℚ) ^ (q' + 1) * (6 : ℚ) ^ k := by exact_mod_cast hnat
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith

theorem corQ_gt (k : ℕ) : (6 : ℚ) ^ k < (3 / 2 : ℚ) ^ (corQ k + 1) := by
  have hspec : 2 ^ (corQ k + 1) * 6 ^ k < 3 ^ (corQ k + 1) := Nat.find_spec (corQ_exists k)
  have hq_ineq : (2 : ℚ) ^ (corQ k + 1) * (6 : ℚ) ^ k < (3 : ℚ) ^ (corQ k + 1) := by exact_mod_cast hspec
  rw [div_pow, lt_div_iff₀ (by positivity)]
  linarith

theorem corQ_le_five_mul (k : ℕ) : corQ k ≤ 5 * k := by
  apply Nat.find_min' (corQ_exists k)
  have h1 : 2 ^ (5 * k) * 6 ^ k ≤ 3 ^ (5 * k) := by
    have hl : 2 ^ (5 * k) * 6 ^ k = (2 ^ 5 * 6) ^ k := by rw [mul_pow, pow_mul]
    have hr : 3 ^ (5 * k) = (3 ^ 5) ^ k := by rw [pow_mul]
    rw [hl, hr]
    exact Nat.pow_le_pow_left (by omega) k
  rw [pow_succ, pow_succ]
  have hpos : 0 < 3 ^ (5 * k) := Nat.pow_pos (by omega)
  nlinarith

theorem corQ_step_ge (k d : ℕ) (hd : 1 ≤ d) : corQ k + 4 * d ≤ corQ (k + d) := by
  have h4 : (3 / 2 : ℚ) ^ 4 < (6 : ℚ) := by norm_num
  have hpow : (3 / 2 : ℚ) ^ (4 * d) < (6 : ℚ) ^ d := by
    rw [pow_mul]
    exact pow_lt_pow_left₀ h4 (by positivity) (by omega)
  have hlt : (3 / 2 : ℚ) ^ (corQ k + 4 * d) < (3 / 2 : ℚ) ^ (corQ (k + d) + 1) := by
    calc (3 / 2 : ℚ) ^ (corQ k + 4 * d)
        = (3 / 2 : ℚ) ^ corQ k * (3 / 2 : ℚ) ^ (4 * d) := pow_add _ _ _
      _ < (6 : ℚ) ^ k * (6 : ℚ) ^ d :=
          mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (corQ_le k) hpow (by positivity) (by positivity)
      _ = (6 : ℚ) ^ (k + d) := (pow_add _ _ _).symm
      _ < (3 / 2 : ℚ) ^ (corQ (k + d) + 1) := corQ_gt (k + d)
  by_contra hge
  have hle : corQ (k + d) + 1 ≤ corQ k + 4 * d := by omega
  have hpow_le : (3 / 2 : ℚ) ^ (corQ (k + d) + 1) ≤ (3 / 2 : ℚ) ^ (corQ k + 4 * d) :=
    pow_le_pow_right₀ (by norm_num) hle
  linarith

/-- **Theorem 1.3(a) (Arbitrary Strict `L`-Modality for Connected Bipartite VWC Graphs)**:
    For every `L ≥ 1`, there exists a finite connected bipartite very well-covered graph `G`
    whose independence polynomial has at least `L` strict interior local maxima separated by
    `L - 1` strict interior local minima. -/
theorem strict_L_modality_bipartite (L : ℕ) (hL : 1 ≤ L) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.IsBipartite ∧ IsVeryWellCovered G ∧
      HasAtLeastLStrictModes (indepPoly G) L := by
  by_cases hL1 : L = 1
  · subst hL1
    exact ⟨Fin 2 × Bool, inferInstance, coronaGraph (⊤ : SimpleGraph (Fin 2)),
      p4_strict_unimodal.1, p4_strict_unimodal.2.1, p4_strict_unimodal.2.2.2.1,
      p4_strict_unimodal.2.2.2.2⟩
  have hL2 : 2 ≤ L := by omega
  let K : ℕ := 10 ^ 6 * L ^ 4
  have hK_ge : 10 ^ 6 ≤ K := by dsimp only [K]; have : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L (by omega); nlinarith
  let p : Fin L → ℕ := fun j => (L - 1 - j.val) * (5 * K ^ 2)
  let q : Fin L → ℕ := fun j => bipQ (j.val * (5 * K ^ 2))
  let m : ℕ := ∑ j : Fin L, (4 * p j + q j)
  let d₁ : ℕ := 6 * L * K + 2
  let d₂ : ℕ := if Even m then d₁ else d₁ + 1
  let r : ℕ := d₁ + d₂
  let m' : ℕ := m + r
  let Tmax : ℕ := d₁ * d₂
  have hq_le : ∀ j : Fin L, q j ≤ 10 * j.val * K ^ 2 := fun j => by
    calc q j ≤ 2 * (j.val * (5 * K ^ 2)) := bipQ_le_two_mul _
      _ = 10 * j.val * K ^ 2 := by ring
  have hlayer_le : ∀ j : Fin L, 4 * p j + q j ≤ 30 * L * K ^ 2 := fun j => by
    have h1 : p j ≤ L * (5 * K ^ 2) := Nat.mul_le_mul_right _ (by omega)
    have h2 : q j ≤ 10 * L * K ^ 2 :=
      le_trans (hq_le j) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 (le_of_lt j.isLt)))
    calc 4 * p j + q j ≤ 4 * (L * (5 * K ^ 2)) + 10 * L * K ^ 2 := by omega
      _ = 30 * L * K ^ 2 := by ring
  have hm_le : m ≤ 30 * L ^ 2 * K ^ 2 := by
    calc m ≤ ∑ _j : Fin L, 30 * L * K ^ 2 := Finset.sum_le_sum fun j _ => hlayer_le j
      _ = L * (30 * L * K ^ 2) := by simp
      _ = 30 * L ^ 2 * K ^ 2 := by ring
  have hm_ge : 20 * (L - 1) * K ^ 2 ≤ m := by
    have h0 : 4 * p ⟨0, by omega⟩ + q ⟨0, by omega⟩ ≤ m :=
      Finset.single_le_sum (f := fun j : Fin L => 4 * p j + q j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin L))
    dsimp only [p] at h0
    have : 4 * ((L - 1 - 0) * (5 * K ^ 2)) = 20 * (L - 1) * K ^ 2 := by rw [Nat.sub_zero]; ring
    omega
  have hr_le : r ≤ 12 * L * K + 5 := by
    have h26 : 6 * L * K + 6 * L * K = 12 * L * K := by ring
    dsimp only [r, d₂, d₁]; split_ifs <;> omega
  have hm'_ge4 : 4 ≤ m' := by dsimp only [m', r, d₁, d₂]; split_ifs <;> omega
  have hm'_even : Even (m' - 2) := by
    dsimp only [m', r, d₂]
    by_cases hm : Even m
    · rw [if_pos hm]; obtain ⟨k, hk⟩ := hm; refine ⟨k + d₁ - 1, ?_⟩; dsimp only [d₁] at *; omega
    · rw [if_neg hm]
      have hodd : Odd m := Nat.not_even_iff_odd.mp hm
      obtain ⟨k, hk⟩ := hodd
      refine ⟨k + d₁, ?_⟩; dsimp only [d₁] at *; omega
  have hLK_le : 12 * L * K + 5 ≤ 2 * L ^ 2 * K ^ 2 := by
    have hLK_ge : 10 ≤ L * K := by nlinarith only [hL2, hK_ge]
    have hsq : 12 * (L * K) + 5 ≤ 2 * (L * K) * (L * K) := by nlinarith only [hLK_ge]
    have hrew : 2 * (L * K) * (L * K) = 2 * L ^ 2 * K ^ 2 := by ring
    have hrew1 : 12 * (L * K) = 12 * L * K := by ring
    omega
  have hm'_le : m' ≤ 32 * L ^ 2 * K ^ 2 := by
    have hrew : 30 * L ^ 2 * K ^ 2 + 2 * L ^ 2 * K ^ 2 = 32 * L ^ 2 * K ^ 2 := by ring
    dsimp only [m']; omega
  have hTmax_gt : m' < Tmax := by
    have hd2_ge : d₁ ≤ d₂ := by dsimp only [d₂]; split_ifs <;> omega
    have hsq : d₁ * d₁ ≤ Tmax := Nat.mul_le_mul_left d₁ hd2_ge
    have h1 : 36 * L ^ 2 * K ^ 2 + 24 * L * K + 4 = d₁ * d₁ := by dsimp only [d₁]; ring
    have h32 : 32 * L ^ 2 * K ^ 2 ≤ 36 * L ^ 2 * K ^ 2 := by
      have : 32 * (L ^ 2 * K ^ 2) ≤ 36 * (L ^ 2 * K ^ 2) := Nat.mul_le_mul_right _ (by omega)
      have r1 : 32 * (L ^ 2 * K ^ 2) = 32 * L ^ 2 * K ^ 2 := by ring
      have r2 : 36 * (L ^ 2 * K ^ 2) = 36 * L ^ 2 * K ^ 2 := by ring
      omega
    omega
  -- Polynomial family `P t = indepPoly (bipLChain L p q d₁ d₂ t)`
  let P : ℕ → Polynomial ℕ := fun t => indepPoly (bipLChain L p q d₁ d₂ t)
  let T : Fin L → Polynomial ℕ := fun j =>
    (1 + Polynomial.X) ^ (m' - (4 * p j + q j)) * (kcc4Poly ^ p j * (1 + 2 * Polynomial.X) ^ q j)
  let M_ref : ℚ := (2 : ℚ) ^ m' * (31 / 16 : ℚ) ^ ((L - 1) * (5 * K ^ 2))
  have hM_pos : 0 < M_ref := by positivity
  -- Verify all hypotheses of `strict_modes_of_chebyshev_mixture`!
  have hdeg : ∀ t ≤ Tmax, (P t).natDegree = m' := fun t _ => by
    rw [natDegree_indepPoly, bipLChain_indepNum]
  have h0 : ∀ t ≤ Tmax, (P t).coeff 0 = 1 := fun t _ => coeff_indepPoly_zero _
  have h1 : (P 0).coeff 1 = 2 * m' := by
    rw [coeff_indepPoly_one, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum,
      Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hsum_eq : ∑ j : Fin L, Fintype.card ((Fin (p j) × Fin 4) ⊕ Fin (q j)) = m := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    rw [hsum_eq]; dsimp only [m', r]; ring
  have hd1_ge : 1 ≤ d₁ := by dsimp only [d₁]; omega
  have hd2_ge1 : 1 ≤ d₂ := by dsimp only [d₂, d₁]; split_ifs <;> omega
  have hdecomp : ∀ t ≤ Tmax,
      P t + Polynomial.C (L - 1) * (1 + Polynomial.X) ^ m' =
        (∑ j : Fin L, T j) +
        Polynomial.C r * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1) +
        Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2) :=
    fun t ht => indepPoly_bipLChain (by omega) hd1_ge hd2_ge1 ht
  -- Mass, mean, and variance of `T j`
  have h1s := stats_one_add_X
  have h2s := stats_one_add_two_X
  have h4s := stats_kcc4Poly
  have hm1 : 0 < polyMass (1 + Polynomial.X) := by linarith [h1s.1]
  have hm2 : 0 < polyMass (1 + 2 * Polynomial.X) := by linarith [h2s.1]
  have hm4 : 0 < polyMass kcc4Poly := by linarith [h4s.1]
  have hlayer_le_m' : ∀ j : Fin L, 4 * p j + q j ≤ m' := fun j => by
    have : 4 * p j + q j ≤ m :=
      Finset.single_le_sum (f := fun j : Fin L => 4 * p j + q j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hmass_T : ∀ j : Fin L,
      polyMass (T j) = (2 : ℚ) ^ m' * (31 / 16 : ℚ) ^ p j * (3 / 2 : ℚ) ^ q j := by
    intro j
    dsimp only [T]
    rw [polyMass_mul, polyMass_mul, polyMass_pow, polyMass_pow, polyMass_pow, h1s.1, h4s.1, h2s.1]
    have hsplit : (2 : ℚ) ^ m' = (2 : ℚ) ^ (m' - (4 * p j + q j)) * (2 : ℚ) ^ (4 * p j) * (2 : ℚ) ^ q j := by
      rw [← pow_add, ← pow_add]; congr 1; have := hlayer_le_m' j; omega
    have h16 : (16 : ℚ) ^ p j = (2 : ℚ) ^ (4 * p j) := by
      rw [show (16 : ℚ) = (2 : ℚ) ^ 4 by norm_num, ← pow_mul]
    rw [hsplit, div_pow, div_pow, h16]
    field_simp
  have hmass_lo : ∀ j : Fin L, (2 / 3 : ℚ) * M_ref ≤ polyMass (T j) := by
    intro j
    rw [hmass_T j]
    have hgt := bipQ_gt (j.val * (5 * K ^ 2))
    rw [pow_succ (3 / 2 : ℚ)] at hgt
    have hpq : p j + j.val * (5 * K ^ 2) = (L - 1) * (5 * K ^ 2) := by
      dsimp only [p]; rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h1 : (2 / 3 : ℚ) * (31 / 16 : ℚ) ^ (j.val * (5 * K ^ 2)) ≤ (3 / 2 : ℚ) ^ q j := by
      dsimp only [q]; linarith only [hgt]
    calc (2 / 3 : ℚ) * M_ref
        = (2 : ℚ) ^ m' * (31 / 16 : ℚ) ^ p j * ((2 / 3 : ℚ) * (31 / 16 : ℚ) ^ (j.val * (5 * K ^ 2))) := by
          dsimp only [M_ref]; rw [← hpq, pow_add]; ring
      _ ≤ (2 : ℚ) ^ m' * (31 / 16 : ℚ) ^ p j * (3 / 2 : ℚ) ^ q j :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hmass_hi : ∀ j : Fin L, polyMass (T j) ≤ M_ref := by
    intro j
    rw [hmass_T j]
    have hle := bipQ_le (j.val * (5 * K ^ 2))
    have hpq : p j + j.val * (5 * K ^ 2) = (L - 1) * (5 * K ^ 2) := by
      dsimp only [p]; rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    calc (2 : ℚ) ^ m' * (31 / 16 : ℚ) ^ p j * (3 / 2 : ℚ) ^ q j
        ≤ (2 : ℚ) ^ m' * (31 / 16 : ℚ) ^ p j * (31 / 16 : ℚ) ^ (j.val * (5 * K ^ 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = M_ref := by dsimp only [M_ref]; rw [← hpq, pow_add]; ring
  have hmean_T : ∀ j : Fin L,
      polyMean (T j) = (m' : ℚ) / 2 + (2 / 31 : ℚ) * (p j : ℚ) + (1 / 6 : ℚ) * (q j : ℚ) := by
    intro j
    dsimp only [T]
    have hpa : 0 < polyMass ((1 + Polynomial.X) ^ (m' - (4 * p j + q j))) := by
      rw [polyMass_pow]; exact pow_pos hm1 _
    have hpb : 0 < polyMass (kcc4Poly ^ p j) := by rw [polyMass_pow]; exact pow_pos hm4 _
    have hpc : 0 < polyMass ((1 + 2 * Polynomial.X) ^ q j) := by rw [polyMass_pow]; exact pow_pos hm2 _
    rw [polyMean_mul hpa (by rw [polyMass_mul]; exact mul_pos hpb hpc),
      polyMean_mul hpb hpc, polyMean_pow hm1, polyMean_pow hm4, polyMean_pow hm2,
      h1s.2.1, h4s.2.1, h2s.2.1]
    have hsub_q : ((m' - (4 * p j + q j) : ℕ) : ℚ) = (m' : ℚ) - 4 * (p j : ℚ) - (q j : ℚ) := by
      have := hlayer_le_m' j
      rw [Nat.cast_sub this]; push_cast; ring
    rw [hsub_q]; ring
  have hmean_gap : ∀ j : Fin (L - 1),
      ((K : ℚ) ^ 2) ≤ polyMean (T ⟨j.val + 1, by omega⟩) - polyMean (T ⟨j.val, by omega⟩) := by
    intro j
    rw [hmean_T, hmean_T]
    have hp_diff : p ⟨j.val, by omega⟩ = p ⟨j.val + 1, by omega⟩ + 5 * K ^ 2 := by
      dsimp only [p]
      have : L - 1 - j.val = (L - 1 - (j.val + 1)) + 1 := by omega
      rw [this, Nat.add_mul, one_mul]
    have hq_diff : q ⟨j.val, by omega⟩ + 8 * K ^ 2 ≤ q ⟨j.val + 1, by omega⟩ := by
      dsimp only [q]
      have : (j.val + 1) * (5 * K ^ 2) = j.val * (5 * K ^ 2) + 5 * K ^ 2 := by ring
      rw [this]
      exact bipQ_step_ge (j.val * (5 * K ^ 2)) (K ^ 2) (by nlinarith only [hK_ge])
    have hp_q : (p ⟨j.val, by omega⟩ : ℚ) = (p ⟨j.val + 1, by omega⟩ : ℚ) + 5 * (K : ℚ) ^ 2 := by
      exact_mod_cast hp_diff
    have hq_q : (q ⟨j.val, by omega⟩ : ℚ) + 8 * (K : ℚ) ^ 2 ≤ (q ⟨j.val + 1, by omega⟩ : ℚ) := by
      exact_mod_cast hq_diff
    linarith only [hp_q, hq_q, sq_nonneg (K : ℚ)]
  have hmean_lo : 4 * (K : ℚ) ^ 2 ≤ polyMean (T ⟨0, by omega⟩) := by
    rw [hmean_T]
    have hm'_q : (20 : ℚ) * (K : ℚ) ^ 2 ≤ (m' : ℚ) := by
      have : 20 * K ^ 2 ≤ m' := by
        have : 1 ≤ L - 1 := by omega
        calc 20 * K ^ 2 ≤ 20 * (L - 1) * K ^ 2 := by nlinarith only [this]
          _ ≤ m := hm_ge
          _ ≤ m' := Nat.le_add_right m r
      exact_mod_cast this
    linarith only [hm'_q, Nat.cast_nonneg (α := ℚ) (p ⟨0, by omega⟩), Nat.cast_nonneg (α := ℚ) (q ⟨0, by omega⟩)]
  have hmean_hi : polyMean (T ⟨L - 1, by omega⟩) + 4 * (K : ℚ) ^ 2 ≤ (m' : ℚ) := by
    rw [hmean_T]
    have hp_last : p ⟨L - 1, by omega⟩ = 0 := by dsimp only [p]; simp
    have hq_last_le : q ⟨L - 1, by omega⟩ ≤ m - 20 * (L - 1) * K ^ 2 := by
      have h0 : 4 * p ⟨0, by omega⟩ + q ⟨L - 1, by omega⟩ ≤ m := by
        have hpair : ({⟨0, by omega⟩, ⟨L - 1, by omega⟩} : Finset (Fin L)) ⊆ Finset.univ := Finset.subset_univ _
        have hne : (⟨0, by omega⟩ : Fin L) ≠ ⟨L - 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin L => 4 * p j + q j) hpair (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hne] at hs
        dsimp only [m]; omega
      have hp0 : 4 * p ⟨0, by omega⟩ = 20 * (L - 1) * K ^ 2 := by dsimp only [p]; rw [Nat.sub_zero]; ring
      omega
    have hq_q : (q ⟨L - 1, by omega⟩ : ℚ) + 20 * (K : ℚ) ^ 2 ≤ (m' : ℚ) := by
      have h1 : q ⟨L - 1, by omega⟩ + 20 * K ^ 2 ≤ m' := by
        have : 1 ≤ L - 1 := by omega
        have : 20 * K ^ 2 ≤ 20 * (L - 1) * K ^ 2 := by nlinarith only [this]
        omega
      exact_mod_cast h1
    rw [hp_last, Nat.cast_zero]
    linarith only [hq_q, sq_nonneg (K : ℚ)]
  have hvar_hi : ∀ j : Fin L, polyVar (T j) ≤ 128 * (L : ℚ) ^ 2 * (K : ℚ) ^ 2 := by
    intro j
    dsimp only [T]
    have hpa : 0 < polyMass ((1 + Polynomial.X) ^ (m' - (4 * p j + q j))) := by
      rw [polyMass_pow]; exact pow_pos hm1 _
    have hpb : 0 < polyMass (kcc4Poly ^ p j) := by rw [polyMass_pow]; exact pow_pos hm4 _
    have hpc : 0 < polyMass ((1 + 2 * Polynomial.X) ^ q j) := by rw [polyMass_pow]; exact pow_pos hm2 _
    rw [polyVar_mul hpa (by rw [polyMass_mul]; exact mul_pos hpb hpc),
      polyVar_mul hpb hpc, polyVar_pow hm1, polyVar_pow hm4, polyVar_pow hm2]
    have h1 := h1s.2.2; have h2 := h2s.2.2; have h4 := h4s.2.2
    have hm'_q : (m' : ℚ) ≤ 32 * (L : ℚ) ^ 2 * (K : ℚ) ^ 2 := by exact_mod_cast hm'_le
    have htight : ((m' - (4 * p j + q j) : ℕ) : ℚ) + 16 * (p j : ℚ) + (q j : ℚ) ≤ 4 * (m' : ℚ) := by
      have hnat : (m' - (4 * p j + q j)) + 16 * p j + q j ≤ 4 * m' := by
        have := hlayer_le_m' j; omega
      exact_mod_cast hnat
    have hcomb : ((m' - (4 * p j + q j) : ℕ) : ℚ) * polyVar (1 + Polynomial.X) +
        (p j : ℚ) * polyVar kcc4Poly + (q j : ℚ) * polyVar (1 + 2 * Polynomial.X) ≤
        ((m' - (4 * p j + q j) : ℕ) : ℚ) + 16 * (p j : ℚ) + (q j : ℚ) := by
      nlinarith only [h1, h2, h4, Nat.cast_nonneg (α := ℚ) (m' - (4 * p j + q j)),
        Nat.cast_nonneg (α := ℚ) (p j), Nat.cast_nonneg (α := ℚ) (q j)]
    linarith only [hcomb, htight, hm'_q]
  -- Exponential growth bound `(31/16)^((L-1)*5*K^2) ≥ 3 * K^4`
  have hexp_growth : 3 * (K : ℚ) ^ 4 ≤ (31 / 16 : ℚ) ^ ((L - 1) * (5 * K ^ 2)) := by
    have h1 : 5 * K ^ 2 ≤ (L - 1) * (5 * K ^ 2) := by
      have : 1 ≤ L - 1 := by omega
      nlinarith only [this]
    have h2 : (3 / 2 : ℚ) ^ (5 * K ^ 2) ≤ (31 / 16 : ℚ) ^ ((L - 1) * (5 * K ^ 2)) :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (pow_le_pow_right₀ (by norm_num) h1)
    have h3 := three_halves_pow_ge_sq_div_eight (n := 5 * K ^ 2) (by nlinarith only [hK_ge])
    have hK4_nn : (0 : ℚ) ≤ (K : ℚ) ^ 4 := by positivity
    have h4 : 3 * (K : ℚ) ^ 4 ≤ ((5 * K ^ 2 : ℕ) : ℚ) ^ 2 / 8 := by
      have hrew : ((5 * K ^ 2 : ℕ) : ℚ) ^ 2 / 8 = (25 / 8 : ℚ) * (K : ℚ) ^ 4 := by push_cast; ring
      rw [hrew]; linarith only [hK4_nn]
    linarith only [h2, h3, h4]
  have herr_hi : ((L + r + Tmax : ℕ) : ℚ) * (2 : ℚ) ^ m' ≤
      (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref := by
    have hsum_le : L + r + Tmax ≤ 40 * L ^ 2 * K ^ 2 := by
      have hd2_le : d₂ ≤ d₁ + 1 := by dsimp only [d₂]; split_ifs <;> omega
      have hT_le : Tmax ≤ d₁ * (d₁ + 1) := Nat.mul_le_mul_left d₁ hd2_le
      have h1 : d₁ * (d₁ + 1) = 36 * L ^ 2 * K ^ 2 + 30 * L * K + 6 := by dsimp only [d₁]; ring
      have hLK_ge : 20 ≤ L * K := by nlinarith only [hL2, hK_ge]
      have hLK2 : 43 * L * K + 11 ≤ 4 * L ^ 2 * K ^ 2 := by
        have hsq : 43 * (L * K) + 11 ≤ 4 * (L * K) * (L * K) := by nlinarith only [hLK_ge]
        have hrew : 4 * (L * K) * (L * K) = 4 * L ^ 2 * K ^ 2 := by ring
        have hrew1 : 43 * (L * K) = 43 * L * K := by ring
        omega
      have hL_le_LK : L ≤ L * K := Nat.le_mul_of_pos_right L (by omega)
      have hrew40 : 36 * L ^ 2 * K ^ 2 + 4 * L ^ 2 * K ^ 2 = 40 * L ^ 2 * K ^ 2 := by ring
      have hrew43 : L * K + 12 * L * K + 30 * L * K = 43 * L * K := by ring
      omega
    have hsum_q : ((L + r + Tmax : ℕ) : ℚ) ≤ 40 * (L : ℚ) ^ 2 * (K : ℚ) ^ 2 := by exact_mod_cast hsum_le
    have hK_qpos : (0 : ℚ) < (K : ℚ) ^ 2 := by positivity
    have hLK2_nn : (0 : ℚ) ≤ (L : ℚ) ^ 2 * (K : ℚ) ^ 2 := by positivity
    calc ((L + r + Tmax : ℕ) : ℚ) * (2 : ℚ) ^ m'
        ≤ (40 * (L : ℚ) ^ 2 * (K : ℚ) ^ 2) * (2 : ℚ) ^ m' :=
          mul_le_mul_of_nonneg_right hsum_q (by positivity)
      _ ≤ (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * ((2 : ℚ) ^ m' * (3 * (K : ℚ) ^ 4)) := by
          have hrew : (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * ((2 : ℚ) ^ m' * (3 * (K : ℚ) ^ 4)) =
              (60 * (L : ℚ) ^ 2 * (K : ℚ) ^ 2) * (2 : ℚ) ^ m' := by field_simp; ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (by linarith only [hLK2_nn]) (by positivity)
      _ ≤ (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref := by
          dsimp only [M_ref]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_growth (by positivity)) (by positivity)
  have hend_hi : ∀ t ≤ Tmax, ((P t).coeff m' : ℚ) ≤ (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref := by
    intro t ht
    have hcoeff := congrArg (fun p : Polynomial ℕ => p.coeff m') (hdecomp t ht)
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff] at hcoeff
    have hTu_lead : ∀ u : Fin L, (T u).coeff m' ≤ 2 ^ (p u + q u) := by
      intro u
      have hmul_top : ∀ (A B : Polynomial ℕ) (dA dB : ℕ), A.natDegree ≤ dA → B.natDegree ≤ dB →
          (A * B).coeff (dA + dB) = A.coeff dA * B.coeff dB := by
        intro A B dA dB hA hB
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (dA, dB)]
        · intro x hx hne
          rw [Finset.mem_antidiagonal] at hx
          by_cases h1 : dA < x.1
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA h1)]
          · have h2 : dB < x.2 := by
              by_contra hle
              exact hne (Prod.ext (by omega) (by omega))
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB h2)]
        · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
      have hpow_top : ∀ (A : Polynomial ℕ) (d n : ℕ), A.natDegree ≤ d →
          (A ^ n).coeff (n * d) = (A.coeff d) ^ n := by
        intro A d n hA
        induction n with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_succ, show (k + 1) * d = k * d + d by ring,
            hmul_top _ _ (k * d) d (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k hA)) hA, ih]
      have hm'_split : m' = (m' - (4 * p u + q u)) * 1 + (p u * 4 + q u * 1) := by
        have := hlayer_le_m' u; omega
      have hdeg1 : (1 + Polynomial.X : Polynomial ℕ).natDegree ≤ 1 := by
        rw [add_comm]; exact le_of_eq (Polynomial.natDegree_X_add_C 1)
      have hdegk : kcc4Poly.natDegree ≤ 4 := le_of_eq natDegree_kcc4Poly
      have hdeg2 : (1 + 2 * Polynomial.X : Polynomial ℕ).natDegree ≤ 1 := le_of_eq natDegree_one_add_two_X
      rw [show (T u).coeff m' = (T u).coeff ((m' - (4 * p u + q u)) * 1 + (p u * 4 + q u * 1)) by rw [← hm'_split]]
      dsimp only [T]
      rw [hmul_top _ _ ((m' - (4 * p u + q u)) * 1) (p u * 4 + q u * 1)
          (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ hdeg1))
          (le_trans Polynomial.natDegree_mul_le (add_le_add
            (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ hdegk))
            (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ hdeg2)))),
        hmul_top _ _ (p u * 4) (q u * 1)
          (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ hdegk))
          (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ hdeg2)),
        hpow_top (1 + Polynomial.X) 1 _ hdeg1,
        hpow_top kcc4Poly 4 _ hdegk,
        hpow_top (1 + 2 * Polynomial.X) 1 _ hdeg2]
      have c1 : (1 + Polynomial.X : Polynomial ℕ).coeff 1 = 1 := by rw [coeff_one_add_X]; rfl
      have ck : kcc4Poly.coeff 4 = 2 := coeff_kcc4Poly 4
      have c2 : (1 + 2 * Polynomial.X : Polynomial ℕ).coeff 1 = 2 := by rw [coeff_one_add_two_X]; rfl
      rw [c1, ck, c2, one_pow, one_mul, ← pow_add]
    have hTu_bound : ∀ u : Fin L, (T u).coeff m' ≤ 2 ^ m' := fun u => by
      refine le_trans (hTu_lead u) (Nat.pow_le_pow_right (by omega) ?_)
      have hu_le : u.val ≤ L - 1 := by have := u.isLt; omega
      have h1 : p u ≤ (L - 1) * (5 * K ^ 2) := Nat.mul_le_mul_right _ (by omega)
      have h2 : q u ≤ 10 * (L - 1) * K ^ 2 :=
        le_trans (hq_le u) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 hu_le))
      have hpq_le : p u + q u ≤ 15 * (L - 1) * K ^ 2 := by
        calc p u + q u ≤ (L - 1) * (5 * K ^ 2) + 10 * (L - 1) * K ^ 2 := Nat.add_le_add h1 h2
          _ = 15 * (L - 1) * K ^ 2 := by ring
      have h15_20 : 15 * (L - 1) * K ^ 2 ≤ 20 * (L - 1) * K ^ 2 := by
        have hle := Nat.mul_le_mul_right ((L - 1) * K ^ 2) (show 15 ≤ 20 by omega)
        have r1 : 15 * ((L - 1) * K ^ 2) = 15 * (L - 1) * K ^ 2 := by ring
        have r2 : 20 * ((L - 1) * K ^ 2) = 20 * (L - 1) * K ^ 2 := by ring
        omega
      omega
    have hsum_lead : ∑ u : Fin L, (T u).coeff m' ≤ L * 2 ^ m' := by
      calc ∑ u : Fin L, (T u).coeff m'
          ≤ ∑ _u : Fin L, 2 ^ m' := Finset.sum_le_sum fun u _ => hTu_bound u
        _ = L * 2 ^ m' := by simp
    have hferr1 : (Polynomial.C r * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1)).coeff m' ≤ r * 2 ^ m' := by
      rw [show Polynomial.C r * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1) =
          Polynomial.C r * (Polynomial.X ^ 1 * (1 + Polynomial.X) ^ (m' - 1)) by ring,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact Nat.mul_le_mul_left r (le_trans (coeff_one_add_X_pow_le _ _)
          (Nat.pow_le_pow_right (by omega) (Nat.sub_le m' 1)))
      · simp
    have hferr2 : (Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2)).coeff m' ≤ Tmax * 2 ^ m' := by
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact Nat.mul_le_mul ht (le_trans (coeff_one_add_X_pow_le _ _)
          (Nat.pow_le_pow_right (by omega) (Nat.sub_le m' 2)))
      · simp
    have hnat_end : (P t).coeff m' ≤ (L + r + Tmax) * 2 ^ m' := by
      have : L * 2 ^ m' + r * 2 ^ m' + Tmax * 2 ^ m' = (L + r + Tmax) * 2 ^ m' := by ring
      omega
    have hq_end : ((P t).coeff m' : ℚ) ≤ ((L + r + Tmax : ℕ) : ℚ) * (2 : ℚ) ^ m' := by
      exact_mod_cast hnat_end
    exact le_trans hq_end herr_hi
  have hM_big : (10 ^ 3 : ℚ) * (L : ℚ) * (K : ℚ) ≤ M_ref := by
    have h2m' : (1 : ℚ) ≤ (2 : ℚ) ^ m' := one_le_pow₀ (by norm_num)
    have h3 : (10 ^ 3 : ℚ) * (L : ℚ) * (K : ℚ) ≤ 3 * (K : ℚ) ^ 4 := by
      have hK_eq : (K : ℚ) = 10 ^ 6 * (L : ℚ) ^ 4 := by dsimp only [K]; push_cast; ring
      have hL_q : (2 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL2
      have hL2q : (4 : ℚ) ≤ (L : ℚ) ^ 2 := by nlinarith only [hL_q]
      have hL3q : (8 : ℚ) ≤ (L : ℚ) ^ 3 := by nlinarith only [hL_q, hL2q]
      have hL4q : (16 : ℚ) ≤ (L : ℚ) ^ 4 := by nlinarith only [hL_q, hL3q]
      have hK1 : (10 ^ 6 : ℚ) ≤ (K : ℚ) := by linarith only [hK_eq, hL4q]
      have hLK : (L : ℚ) ≤ (K : ℚ) := by
        have : (L : ℚ) ≤ (L : ℚ) ^ 4 := by nlinarith only [hL_q, hL2q, hL3q]
        linarith only [hK_eq, this]
      have h1 : (10 ^ 3 : ℚ) * (L : ℚ) * (K : ℚ) ≤ 10 ^ 3 * (K : ℚ) ^ 2 := by nlinarith only [hLK, hK1]
      have h2 : (10 ^ 3 : ℚ) * (K : ℚ) ^ 2 ≤ (K : ℚ) ^ 3 := by nlinarith only [hK1, sq_nonneg (K : ℚ)]
      have h3' : (K : ℚ) ^ 3 ≤ (K : ℚ) ^ 4 := by
        calc (K : ℚ) ^ 3 = (K : ℚ) ^ 2 * (K : ℚ) := by ring
          _ ≤ (K : ℚ) ^ 2 * (K : ℚ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hK1]) (by positivity)
          _ = (K : ℚ) ^ 4 := by ring
      have hK4_nn : (0 : ℚ) ≤ (K : ℚ) ^ 4 := by positivity
      linarith only [h1, h2, h3', hK4_nn]
    calc (10 ^ 3 : ℚ) * (L : ℚ) * (K : ℚ)
        ≤ 3 * (K : ℚ) ^ 4 := h3
      _ ≤ 1 * (31 / 16 : ℚ) ^ ((L - 1) * (5 * K ^ 2)) := by linarith only [hexp_growth]
      _ ≤ (2 : ℚ) ^ m' * (31 / 16 : ℚ) ^ ((L - 1) * (5 * K ^ 2)) :=
          mul_le_mul_of_nonneg_right h2m' (by positivity)
  obtain ⟨t, ht_le, hmodes⟩ := strict_modes_of_chebyshev_mixture hL2 hm'_ge4 hm'_even hTmax_gt rfl
    P T M_ref hM_pos hdeg h0 h1 hdecomp hmass_lo hmass_hi hmean_gap hmean_lo hmean_hi hvar_hi
    herr_hi hend_hi hM_big
  have hp0_pos : 1 ≤ p ⟨0, by omega⟩ := by
    dsimp only [p]; rw [Nat.sub_zero]
    have h1 : 1 ≤ L - 1 := by omega
    have h2 : 1 ≤ K ^ 2 := by nlinarith only [hK_ge]
    nlinarith only [h1, h2]
  exact ⟨BipLIdx L p q d₁ d₂ × Bool, inferInstance, bipLChain L p q d₁ d₂ t,
    bipLChain_connected (by omega) hp0_pos hd1_ge,
    bipLChain_bipartite L p q d₁ d₂ t,
    bipLChain_vwc L p q d₁ d₂ t,
    hmodes⟩

/-- **Theorem 1.3(b) (Arbitrary Strict `L`-Modality for Connected Corona Graphs)**:
    For every `L ≥ 1`, there exists a finite connected corona graph `G` (hence VWC)
    whose independence polynomial has at least `L` strict interior local maxima separated by
    `L - 1` strict interior local minima. -/
theorem strict_L_modality_corona (L : ℕ) (hL : 1 ≤ L) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ IsCoronaGraph G ∧ IsVeryWellCovered G ∧
      HasAtLeastLStrictModes (indepPoly G) L := by
  by_cases hL1 : L = 1
  · subst hL1
    exact ⟨Fin 2 × Bool, inferInstance, coronaGraph (⊤ : SimpleGraph (Fin 2)),
      p4_strict_unimodal.1, p4_strict_unimodal.2.2.1, p4_strict_unimodal.2.2.2.1,
      p4_strict_unimodal.2.2.2.2⟩
  have hL2 : 2 ≤ L := by omega
  let K : ℕ := 10 ^ 6 * L ^ 4
  have hK_ge : 10 ^ 6 ≤ K := by dsimp only [K]; have : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L (by omega); nlinarith
  let p : Fin L → ℕ := fun j => (L - 1 - j.val) * (4 * K ^ 2)
  let q : Fin L → ℕ := fun j => corQ (j.val * (4 * K ^ 2))
  let m : ℕ := ∑ j : Fin L, (10 * p j + q j)
  let d₁ : ℕ := 8 * L * K + 2
  let d₂ : ℕ := if Even m then d₁ else d₁ + 1
  let r : ℕ := d₁ + d₂
  let m' : ℕ := m + r
  let Tmax : ℕ := d₁ * d₂
  have hq_le : ∀ j : Fin L, q j ≤ 20 * j.val * K ^ 2 := fun j => by
    calc q j ≤ 5 * (j.val * (4 * K ^ 2)) := corQ_le_five_mul _
      _ = 20 * j.val * K ^ 2 := by ring
  have hlayer_le : ∀ j : Fin L, 10 * p j + q j ≤ 60 * L * K ^ 2 := fun j => by
    have h1 : p j ≤ L * (4 * K ^ 2) := Nat.mul_le_mul_right _ (by omega)
    have h2 : q j ≤ 20 * L * K ^ 2 :=
      le_trans (hq_le j) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (le_of_lt j.isLt)))
    calc 10 * p j + q j ≤ 10 * (L * (4 * K ^ 2)) + 20 * L * K ^ 2 := by omega
      _ = 60 * L * K ^ 2 := by ring
  have hm_le : m ≤ 60 * L ^ 2 * K ^ 2 := by
    calc m ≤ ∑ _j : Fin L, 60 * L * K ^ 2 := Finset.sum_le_sum fun j _ => hlayer_le j
      _ = L * (60 * L * K ^ 2) := by simp
      _ = 60 * L ^ 2 * K ^ 2 := by ring
  have hm_ge : 40 * (L - 1) * K ^ 2 ≤ m := by
    have h0 : 10 * p ⟨0, by omega⟩ + q ⟨0, by omega⟩ ≤ m :=
      Finset.single_le_sum (f := fun j : Fin L => 10 * p j + q j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin L))
    dsimp only [p] at h0
    have : 10 * ((L - 1 - 0) * (4 * K ^ 2)) = 40 * (L - 1) * K ^ 2 := by rw [Nat.sub_zero]; ring
    omega
  have hr_le : r ≤ 16 * L * K + 5 := by
    have h28 : 8 * L * K + 8 * L * K = 16 * L * K := by ring
    dsimp only [r, d₂, d₁]; split_ifs <;> omega
  have hm'_ge4 : 4 ≤ m' := by dsimp only [m', r, d₁, d₂]; split_ifs <;> omega
  have hm'_even : Even (m' - 2) := by
    dsimp only [m', r, d₂]
    by_cases hm : Even m
    · rw [if_pos hm]; obtain ⟨k, hk⟩ := hm; refine ⟨k + d₁ - 1, ?_⟩; dsimp only [d₁] at *; omega
    · rw [if_neg hm]
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hm
      refine ⟨k + d₁, ?_⟩; dsimp only [d₁] at *; omega
  have hLK_le : 16 * L * K + 5 ≤ 2 * L ^ 2 * K ^ 2 := by
    have hLK_ge : 10 ≤ L * K := by nlinarith only [hL2, hK_ge]
    have hsq : 16 * (L * K) + 5 ≤ 2 * (L * K) * (L * K) := by nlinarith only [hLK_ge]
    have hrew : 2 * (L * K) * (L * K) = 2 * L ^ 2 * K ^ 2 := by ring
    have hrew1 : 16 * (L * K) = 16 * L * K := by ring
    omega
  have hm'_le : m' ≤ 62 * L ^ 2 * K ^ 2 := by
    have hrew : 60 * L ^ 2 * K ^ 2 + 2 * L ^ 2 * K ^ 2 = 62 * L ^ 2 * K ^ 2 := by ring
    dsimp only [m']; omega
  have hTmax_gt : m' < Tmax := by
    have hd2_ge : d₁ ≤ d₂ := by dsimp only [d₂]; split_ifs <;> omega
    have hsq : d₁ * d₁ ≤ Tmax := Nat.mul_le_mul_left d₁ hd2_ge
    have h1 : 64 * L ^ 2 * K ^ 2 + 32 * L * K + 4 = d₁ * d₁ := by dsimp only [d₁]; ring
    have h62 : 62 * L ^ 2 * K ^ 2 ≤ 64 * L ^ 2 * K ^ 2 := by
      have : 62 * (L ^ 2 * K ^ 2) ≤ 64 * (L ^ 2 * K ^ 2) := Nat.mul_le_mul_right _ (by omega)
      have r1 : 62 * (L ^ 2 * K ^ 2) = 62 * L ^ 2 * K ^ 2 := by ring
      have r2 : 64 * (L ^ 2 * K ^ 2) = 64 * L ^ 2 * K ^ 2 := by ring
      omega
    omega
  let P : ℕ → Polynomial ℕ := fun t => indepPoly (coronaLJoin L p q d₁ d₂ t)
  let T : Fin L → Polynomial ℕ := fun j =>
    (1 + Polynomial.X) ^ (m' - (10 * p j + q j)) * (coronaK10Poly ^ p j * (1 + 2 * Polynomial.X) ^ q j)
  let M_ref : ℚ := (2 : ℚ) ^ m' * (6 : ℚ) ^ ((L - 1) * (4 * K ^ 2))
  have hM_pos : 0 < M_ref := by positivity
  have hdeg : ∀ t ≤ Tmax, (P t).natDegree = m' := fun t _ => by
    rw [natDegree_indepPoly, coronaLJoin_indepNum]
  have h0 : ∀ t ≤ Tmax, (P t).coeff 0 = 1 := fun t _ => coeff_indepPoly_zero _
  have h1 : (P 0).coeff 1 = 2 * m' := by
    rw [coeff_indepPoly_one, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum,
      Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hsum_eq : ∑ j : Fin L, Fintype.card ((Fin (p j) × Fin 10) ⊕ Fin (q j)) = m := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    rw [hsum_eq]; dsimp only [m', r]; ring
  have hd1_ge : 1 ≤ d₁ := by dsimp only [d₁]; omega
  have hd2_ge1 : 1 ≤ d₂ := by dsimp only [d₂, d₁]; split_ifs <;> omega
  have hdecomp : ∀ t ≤ Tmax,
      P t + Polynomial.C (L - 1) * (1 + Polynomial.X) ^ m' =
        (∑ j : Fin L, T j) +
        Polynomial.C r * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1) +
        Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2) :=
    fun t ht => indepPoly_coronaLJoin (by omega) hd1_ge hd2_ge1 ht
  have h1s := stats_one_add_X
  have h2s := stats_one_add_two_X
  have h10s := stats_coronaK10Poly
  have hm1 : 0 < polyMass (1 + Polynomial.X) := by linarith [h1s.1]
  have hm2 : 0 < polyMass (1 + 2 * Polynomial.X) := by linarith [h2s.1]
  have hm10 : 0 < polyMass coronaK10Poly := by linarith [h10s.1]
  have hlayer_le_m' : ∀ j : Fin L, 10 * p j + q j ≤ m' := fun j => by
    have : 10 * p j + q j ≤ m :=
      Finset.single_le_sum (f := fun j : Fin L => 10 * p j + q j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hmass_T : ∀ j : Fin L,
      polyMass (T j) = (2 : ℚ) ^ m' * (6 : ℚ) ^ p j * (3 / 2 : ℚ) ^ q j := by
    intro j
    dsimp only [T]
    rw [polyMass_mul, polyMass_mul, polyMass_pow, polyMass_pow, polyMass_pow, h1s.1, h10s.1, h2s.1]
    have hsplit : (2 : ℚ) ^ m' = (2 : ℚ) ^ (m' - (10 * p j + q j)) * (2 : ℚ) ^ (10 * p j) * (2 : ℚ) ^ q j := by
      rw [← pow_add, ← pow_add]; congr 1; have := hlayer_le_m' j; omega
    have h10 : ((2 : ℚ) ^ 10) ^ p j = (2 : ℚ) ^ (10 * p j) := by rw [← pow_mul]
    rw [hsplit, mul_pow, h10, div_pow]
    field_simp
  have hmass_lo : ∀ j : Fin L, (2 / 3 : ℚ) * M_ref ≤ polyMass (T j) := by
    intro j
    rw [hmass_T j]
    have hgt := corQ_gt (j.val * (4 * K ^ 2))
    rw [pow_succ (3 / 2 : ℚ)] at hgt
    have hpq : p j + j.val * (4 * K ^ 2) = (L - 1) * (4 * K ^ 2) := by
      dsimp only [p]; rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h1 : (2 / 3 : ℚ) * (6 : ℚ) ^ (j.val * (4 * K ^ 2)) ≤ (3 / 2 : ℚ) ^ q j := by
      dsimp only [q]; linarith only [hgt]
    calc (2 / 3 : ℚ) * M_ref
        = (2 : ℚ) ^ m' * (6 : ℚ) ^ p j * ((2 / 3 : ℚ) * (6 : ℚ) ^ (j.val * (4 * K ^ 2))) := by
          dsimp only [M_ref]; rw [← hpq, pow_add]; ring
      _ ≤ (2 : ℚ) ^ m' * (6 : ℚ) ^ p j * (3 / 2 : ℚ) ^ q j :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hmass_hi : ∀ j : Fin L, polyMass (T j) ≤ M_ref := by
    intro j
    rw [hmass_T j]
    have hle := corQ_le (j.val * (4 * K ^ 2))
    have hpq : p j + j.val * (4 * K ^ 2) = (L - 1) * (4 * K ^ 2) := by
      dsimp only [p]; rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    calc (2 : ℚ) ^ m' * (6 : ℚ) ^ p j * (3 / 2 : ℚ) ^ q j
        ≤ (2 : ℚ) ^ m' * (6 : ℚ) ^ p j * (6 : ℚ) ^ (j.val * (4 * K ^ 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = M_ref := by dsimp only [M_ref]; rw [← hpq, pow_add]; ring
  have hmean_T : ∀ j : Fin L,
      polyMean (T j) = (m' : ℚ) / 2 + (5 / 12 : ℚ) * (p j : ℚ) + (1 / 6 : ℚ) * (q j : ℚ) := by
    intro j
    dsimp only [T]
    have hpa : 0 < polyMass ((1 + Polynomial.X) ^ (m' - (10 * p j + q j))) := by
      rw [polyMass_pow]; exact pow_pos hm1 _
    have hpb : 0 < polyMass (coronaK10Poly ^ p j) := by rw [polyMass_pow]; exact pow_pos hm10 _
    have hpc : 0 < polyMass ((1 + 2 * Polynomial.X) ^ q j) := by rw [polyMass_pow]; exact pow_pos hm2 _
    rw [polyMean_mul hpa (by rw [polyMass_mul]; exact mul_pos hpb hpc),
      polyMean_mul hpb hpc, polyMean_pow hm1, polyMean_pow hm10, polyMean_pow hm2,
      h1s.2.1, h10s.2.1, h2s.2.1]
    have hsub_q : ((m' - (10 * p j + q j) : ℕ) : ℚ) = (m' : ℚ) - 10 * (p j : ℚ) - (q j : ℚ) := by
      have := hlayer_le_m' j
      rw [Nat.cast_sub this]; push_cast; ring
    rw [hsub_q]; ring
  have hmean_gap : ∀ j : Fin (L - 1),
      ((K : ℚ) ^ 2) ≤ polyMean (T ⟨j.val + 1, by omega⟩) - polyMean (T ⟨j.val, by omega⟩) := by
    intro j
    rw [hmean_T, hmean_T]
    have hp_diff : p ⟨j.val, by omega⟩ = p ⟨j.val + 1, by omega⟩ + 4 * K ^ 2 := by
      dsimp only [p]
      have : L - 1 - j.val = (L - 1 - (j.val + 1)) + 1 := by omega
      rw [this, Nat.add_mul, one_mul]
    have hq_diff : q ⟨j.val, by omega⟩ + 16 * K ^ 2 ≤ q ⟨j.val + 1, by omega⟩ := by
      dsimp only [q]
      have : (j.val + 1) * (4 * K ^ 2) = j.val * (4 * K ^ 2) + 4 * K ^ 2 := by ring
      rw [this]
      have hst := corQ_step_ge (j.val * (4 * K ^ 2)) (4 * K ^ 2) (by nlinarith only [hK_ge])
      have h44 : 4 * (4 * K ^ 2) = 16 * K ^ 2 := by ring
      omega
    have hp_q : (p ⟨j.val, by omega⟩ : ℚ) = (p ⟨j.val + 1, by omega⟩ : ℚ) + 4 * (K : ℚ) ^ 2 := by
      exact_mod_cast hp_diff
    have hq_q : (q ⟨j.val, by omega⟩ : ℚ) + 16 * (K : ℚ) ^ 2 ≤ (q ⟨j.val + 1, by omega⟩ : ℚ) := by
      exact_mod_cast hq_diff
    linarith only [hp_q, hq_q, sq_nonneg (K : ℚ)]
  have hmean_lo : 4 * (K : ℚ) ^ 2 ≤ polyMean (T ⟨0, by omega⟩) := by
    rw [hmean_T]
    have hm'_q : (40 : ℚ) * (K : ℚ) ^ 2 ≤ (m' : ℚ) := by
      have : 40 * K ^ 2 ≤ m' := by
        have : 1 ≤ L - 1 := by omega
        calc 40 * K ^ 2 ≤ 40 * (L - 1) * K ^ 2 := by nlinarith only [this]
          _ ≤ m := hm_ge
          _ ≤ m' := Nat.le_add_right m r
      exact_mod_cast this
    linarith only [hm'_q, Nat.cast_nonneg (α := ℚ) (p ⟨0, by omega⟩), Nat.cast_nonneg (α := ℚ) (q ⟨0, by omega⟩)]
  have hmean_hi : polyMean (T ⟨L - 1, by omega⟩) + 4 * (K : ℚ) ^ 2 ≤ (m' : ℚ) := by
    rw [hmean_T]
    have hp_last : p ⟨L - 1, by omega⟩ = 0 := by dsimp only [p]; simp
    have hq_last_le : q ⟨L - 1, by omega⟩ ≤ m - 40 * (L - 1) * K ^ 2 := by
      have h0 : 10 * p ⟨0, by omega⟩ + q ⟨L - 1, by omega⟩ ≤ m := by
        have hpair : ({⟨0, by omega⟩, ⟨L - 1, by omega⟩} : Finset (Fin L)) ⊆ Finset.univ := Finset.subset_univ _
        have hne : (⟨0, by omega⟩ : Fin L) ≠ ⟨L - 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin L => 10 * p j + q j) hpair (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hne] at hs
        dsimp only [m]; omega
      have hp0 : 10 * p ⟨0, by omega⟩ = 40 * (L - 1) * K ^ 2 := by dsimp only [p]; rw [Nat.sub_zero]; ring
      omega
    have hq_q : (q ⟨L - 1, by omega⟩ : ℚ) + 40 * (K : ℚ) ^ 2 ≤ (m' : ℚ) := by
      have h1 : q ⟨L - 1, by omega⟩ + 40 * K ^ 2 ≤ m' := by
        have : 1 ≤ L - 1 := by omega
        have : 40 * K ^ 2 ≤ 40 * (L - 1) * K ^ 2 := by nlinarith only [this]
        omega
      exact_mod_cast h1
    rw [hp_last, Nat.cast_zero]
    linarith only [hq_q, sq_nonneg (K : ℚ)]
  have hvar_hi : ∀ j : Fin L, polyVar (T j) ≤ 128 * (L : ℚ) ^ 2 * (K : ℚ) ^ 2 := by
    intro j
    dsimp only [T]
    have hpa : 0 < polyMass ((1 + Polynomial.X) ^ (m' - (10 * p j + q j))) := by
      rw [polyMass_pow]; exact pow_pos hm1 _
    have hpb : 0 < polyMass (coronaK10Poly ^ p j) := by rw [polyMass_pow]; exact pow_pos hm10 _
    have hpc : 0 < polyMass ((1 + 2 * Polynomial.X) ^ q j) := by rw [polyMass_pow]; exact pow_pos hm2 _
    rw [polyVar_mul hpa (by rw [polyMass_mul]; exact mul_pos hpb hpc),
      polyVar_mul hpb hpc, polyVar_pow hm1, polyVar_pow hm10, polyVar_pow hm2]
    have h1 := h1s.2.2; have h2 := h2s.2.2; have h10 := h10s.2.2
    have htight : ((m' - (10 * p j + q j) : ℕ) : ℚ) + 10 * (p j : ℚ) + (q j : ℚ) = (m' : ℚ) := by
      have hnat : (m' - (10 * p j + q j)) + 10 * p j + q j = m' := by
        have := hlayer_le_m' j; omega
      exact_mod_cast hnat
    have hcomb : ((m' - (10 * p j + q j) : ℕ) : ℚ) * polyVar (1 + Polynomial.X) +
        (p j : ℚ) * polyVar coronaK10Poly + (q j : ℚ) * polyVar (1 + 2 * Polynomial.X) ≤ (m' : ℚ) := by
      nlinarith only [h1, h2, h10, htight, Nat.cast_nonneg (α := ℚ) (m' - (10 * p j + q j)),
        Nat.cast_nonneg (α := ℚ) (p j), Nat.cast_nonneg (α := ℚ) (q j)]
    have hm'_q : (m' : ℚ) ≤ 62 * (L : ℚ) ^ 2 * (K : ℚ) ^ 2 := by exact_mod_cast hm'_le
    have hLK2_nn : (0 : ℚ) ≤ (L : ℚ) ^ 2 * (K : ℚ) ^ 2 := by positivity
    linarith only [hcomb, hm'_q, hLK2_nn]
  -- Exponential growth bound `6^((L-1)*4*K^2) ≥ 4 * K^4` (using `6 ≥ (3/2)^4`, so `6^(4 K^2) ≥ (3/2)^(16 K^2)`)
  have hexp_growth : 4 * (K : ℚ) ^ 4 ≤ (6 : ℚ) ^ ((L - 1) * (4 * K ^ 2)) := by
    have h1 : 4 * K ^ 2 ≤ (L - 1) * (4 * K ^ 2) := by
      have hL1' : 1 ≤ L - 1 := by omega
      nlinarith only [hL1']
    have h4 : (3 / 2 : ℚ) ^ (16 * K ^ 2) ≤ (6 : ℚ) ^ (4 * K ^ 2) := by
      have hbase : (3 / 2 : ℚ) ^ 4 ≤ 6 := by norm_num
      have : 16 * K ^ 2 = 4 * (4 * K ^ 2) := by ring
      rw [this, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hbase _
    have h5 : (6 : ℚ) ^ (4 * K ^ 2) ≤ (6 : ℚ) ^ ((L - 1) * (4 * K ^ 2)) :=
      pow_le_pow_right₀ (by norm_num) h1
    have h6 := three_halves_pow_ge_sq_div_eight (n := 16 * K ^ 2) (by nlinarith only [hK_ge])
    have hK4_nn : (0 : ℚ) ≤ (K : ℚ) ^ 4 := by positivity
    have h7 : 4 * (K : ℚ) ^ 4 ≤ ((16 * K ^ 2 : ℕ) : ℚ) ^ 2 / 8 := by
      have hrew : ((16 * K ^ 2 : ℕ) : ℚ) ^ 2 / 8 = 32 * (K : ℚ) ^ 4 := by push_cast; ring
      rw [hrew]; linarith only [hK4_nn]
    linarith only [h4, h5, h6, h7]
  have herr_hi : ((L + r + Tmax : ℕ) : ℚ) * (2 : ℚ) ^ m' ≤
      (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref := by
    have hsum_le : L + r + Tmax ≤ 70 * L ^ 2 * K ^ 2 := by
      have hd2_le : d₂ ≤ d₁ + 1 := by dsimp only [d₂]; split_ifs <;> omega
      have hT_le : Tmax ≤ d₁ * (d₁ + 1) := Nat.mul_le_mul_left d₁ hd2_le
      have h1 : d₁ * (d₁ + 1) = 64 * L ^ 2 * K ^ 2 + 40 * L * K + 6 := by dsimp only [d₁]; ring
      have hLK_ge : 20 ≤ L * K := by nlinarith only [hL2, hK_ge]
      have hLK2 : 57 * L * K + 11 ≤ 6 * L ^ 2 * K ^ 2 := by
        have hsq : 57 * (L * K) + 11 ≤ 6 * (L * K) * (L * K) := by nlinarith only [hLK_ge]
        have hrew : 6 * (L * K) * (L * K) = 6 * L ^ 2 * K ^ 2 := by ring
        have hrew1 : 57 * (L * K) = 57 * L * K := by ring
        omega
      have hL_le_LK : L ≤ L * K := Nat.le_mul_of_pos_right L (by omega)
      have hrew70 : 64 * L ^ 2 * K ^ 2 + 6 * L ^ 2 * K ^ 2 = 70 * L ^ 2 * K ^ 2 := by ring
      have hrew57 : L * K + 16 * L * K + 40 * L * K = 57 * L * K := by ring
      omega
    have hsum_q : ((L + r + Tmax : ℕ) : ℚ) ≤ 70 * (L : ℚ) ^ 2 * (K : ℚ) ^ 2 := by exact_mod_cast hsum_le
    have hLK2_nn : (0 : ℚ) ≤ (L : ℚ) ^ 2 * (K : ℚ) ^ 2 := by positivity
    calc ((L + r + Tmax : ℕ) : ℚ) * (2 : ℚ) ^ m'
        ≤ (70 * (L : ℚ) ^ 2 * (K : ℚ) ^ 2) * (2 : ℚ) ^ m' :=
          mul_le_mul_of_nonneg_right hsum_q (by positivity)
      _ ≤ (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * ((2 : ℚ) ^ m' * (4 * (K : ℚ) ^ 4)) := by
          have hrew : (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * ((2 : ℚ) ^ m' * (4 * (K : ℚ) ^ 4)) =
              (80 * (L : ℚ) ^ 2 * (K : ℚ) ^ 2) * (2 : ℚ) ^ m' := by field_simp; ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (by linarith only [hLK2_nn]) (by positivity)
      _ ≤ (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref := by
          dsimp only [M_ref]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_growth (by positivity)) (by positivity)
  have hend_hi : ∀ t ≤ Tmax, ((P t).coeff m' : ℚ) ≤ (20 * (L : ℚ) ^ 2 / (K : ℚ) ^ 2) * M_ref := by
    intro t ht
    have hcoeff := congrArg (fun p : Polynomial ℕ => p.coeff m') (hdecomp t ht)
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff] at hcoeff
    have hmul_top : ∀ (A B : Polynomial ℕ) (dA dB : ℕ), A.natDegree ≤ dA → B.natDegree ≤ dB →
        (A * B).coeff (dA + dB) = A.coeff dA * B.coeff dB := by
      intro A B dA dB hA hB
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (dA, dB)]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases h1 : dA < x.1
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA h1)]
        · have h2 : dB < x.2 := by
            by_contra hle; exact hne (Prod.ext (by omega) (by omega))
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB h2)]
      · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
    have hpow_top : ∀ (A : Polynomial ℕ) (d n : ℕ), A.natDegree ≤ d →
        (A ^ n).coeff (n * d) = (A.coeff d) ^ n := by
      intro A d n hA
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, show (k + 1) * d = k * d + d by ring,
          hmul_top _ _ (k * d) d (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k hA)) hA, ih]
    have hdeg1 : (1 + Polynomial.X : Polynomial ℕ).natDegree ≤ 1 := by
      rw [add_comm]; exact le_of_eq (Polynomial.natDegree_X_add_C 1)
    have hdeg11 : (1 + Polynomial.C 11 * Polynomial.X : Polynomial ℕ).natDegree ≤ 1 :=
      le_of_eq natDegree_one_add_eleven_X
    have hdeg10 : coronaK10Poly.natDegree ≤ 10 := by
      dsimp only [coronaK10Poly]
      exact le_trans Polynomial.natDegree_mul_le (add_le_add
        (le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left 9 hdeg1)) hdeg11)
    have hdeg2 : (1 + 2 * Polynomial.X : Polynomial ℕ).natDegree ≤ 1 :=
      le_of_eq natDegree_one_add_two_X
    have hTu_lead : ∀ u : Fin L, (T u).coeff m' = 11 ^ p u * 2 ^ q u := by
      intro u
      have hm'_split : m' = (m' - (10 * p u + q u)) * 1 + (p u * 10 + q u * 1) := by
        have := hlayer_le_m' u; omega
      rw [show (T u).coeff m' = (T u).coeff ((m' - (10 * p u + q u)) * 1 + (p u * 10 + q u * 1)) by rw [← hm'_split]]
      dsimp only [T]
      rw [hmul_top _ _ ((m' - (10 * p u + q u)) * 1) (p u * 10 + q u * 1)
          (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ hdeg1))
          (le_trans Polynomial.natDegree_mul_le (add_le_add
            (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ hdeg10))
            (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ hdeg2)))),
        hmul_top _ _ (p u * 10) (q u * 1)
          (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ hdeg10))
          (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ hdeg2)),
        hpow_top (1 + Polynomial.X) 1 _ hdeg1,
        hpow_top coronaK10Poly 10 _ hdeg10,
        hpow_top (1 + 2 * Polynomial.X) 1 _ hdeg2]
      have c1 : (1 + Polynomial.X : Polynomial ℕ).coeff 1 = 1 := by rw [coeff_one_add_X]; rfl
      have c10 : coronaK10Poly.coeff 10 = 11 := by
        dsimp only [coronaK10Poly]
        rw [show (10 : ℕ) = 9 * 1 + 1 by rfl,
          hmul_top _ _ (9 * 1) 1 (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 9 hdeg1)) hdeg11,
          hpow_top (1 + Polynomial.X) 1 9 hdeg1, c1, one_pow, one_mul, coeff_one_add_eleven_X]
        rfl
      have c2 : (1 + 2 * Polynomial.X : Polynomial ℕ).coeff 1 = 2 := by rw [coeff_one_add_two_X]; rfl
      rw [c1, c10, c2, one_pow, one_mul]
    have hTu_bound : ∀ u : Fin L, (T u).coeff m' ≤ 2 ^ m' := fun u => by
      rw [hTu_lead u]
      have h11 : 11 ^ p u ≤ 2 ^ (4 * p u) := by
        rw [pow_mul 2 4 (p u)]; exact Nat.pow_le_pow_left (by omega) _
      calc 11 ^ p u * 2 ^ q u
          ≤ 2 ^ (4 * p u) * 2 ^ q u := Nat.mul_le_mul_right _ h11
        _ = 2 ^ (4 * p u + q u) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ m' := Nat.pow_le_pow_right (by omega) (by have := hlayer_le_m' u; omega)
    have hsum_lead : ∑ u : Fin L, (T u).coeff m' ≤ L * 2 ^ m' := by
      calc ∑ u : Fin L, (T u).coeff m'
          ≤ ∑ _u : Fin L, 2 ^ m' := Finset.sum_le_sum fun u _ => hTu_bound u
        _ = L * 2 ^ m' := by simp
    have hferr1 : (Polynomial.C r * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1)).coeff m' ≤ r * 2 ^ m' := by
      rw [show Polynomial.C r * Polynomial.X * (1 + Polynomial.X) ^ (m' - 1) =
          Polynomial.C r * (Polynomial.X ^ 1 * (1 + Polynomial.X) ^ (m' - 1)) by ring,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact Nat.mul_le_mul_left r (le_trans (coeff_one_add_X_pow_le _ _)
          (Nat.pow_le_pow_right (by omega) (Nat.sub_le m' 1)))
      · simp
    have hferr2 : (Polynomial.C t * Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m' - 2)).coeff m' ≤ Tmax * 2 ^ m' := by
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact Nat.mul_le_mul ht (le_trans (coeff_one_add_X_pow_le _ _)
          (Nat.pow_le_pow_right (by omega) (Nat.sub_le m' 2)))
      · simp
    have hnat_end : (P t).coeff m' ≤ (L + r + Tmax) * 2 ^ m' := by
      have : L * 2 ^ m' + r * 2 ^ m' + Tmax * 2 ^ m' = (L + r + Tmax) * 2 ^ m' := by ring
      omega
    have hq_end : ((P t).coeff m' : ℚ) ≤ ((L + r + Tmax : ℕ) : ℚ) * (2 : ℚ) ^ m' := by
      exact_mod_cast hnat_end
    exact le_trans hq_end herr_hi
  have hM_big : (10 ^ 3 : ℚ) * (L : ℚ) * (K : ℚ) ≤ M_ref := by
    have h2m' : (1 : ℚ) ≤ (2 : ℚ) ^ m' := one_le_pow₀ (by norm_num)
    have h3 : (10 ^ 3 : ℚ) * (L : ℚ) * (K : ℚ) ≤ 4 * (K : ℚ) ^ 4 := by
      have hK_eq : (K : ℚ) = 10 ^ 6 * (L : ℚ) ^ 4 := by dsimp only [K]; push_cast; ring
      have hL_q : (2 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL2
      have hL2q : (4 : ℚ) ≤ (L : ℚ) ^ 2 := by nlinarith only [hL_q]
      have hL3q : (8 : ℚ) ≤ (L : ℚ) ^ 3 := by nlinarith only [hL_q, hL2q]
      have hL4q : (16 : ℚ) ≤ (L : ℚ) ^ 4 := by nlinarith only [hL_q, hL3q]
      have hK1 : (10 ^ 6 : ℚ) ≤ (K : ℚ) := by linarith only [hK_eq, hL4q]
      have hLK : (L : ℚ) ≤ (K : ℚ) := by
        have : (L : ℚ) ≤ (L : ℚ) ^ 4 := by nlinarith only [hL_q, hL2q, hL3q]
        linarith only [hK_eq, this]
      have h1 : (10 ^ 3 : ℚ) * (L : ℚ) * (K : ℚ) ≤ 10 ^ 3 * (K : ℚ) ^ 2 := by nlinarith only [hLK, hK1]
      have h2 : (10 ^ 3 : ℚ) * (K : ℚ) ^ 2 ≤ (K : ℚ) ^ 3 := by nlinarith only [hK1, sq_nonneg (K : ℚ)]
      have h3' : (K : ℚ) ^ 3 ≤ (K : ℚ) ^ 4 := by
        calc (K : ℚ) ^ 3 = (K : ℚ) ^ 2 * (K : ℚ) := by ring
          _ ≤ (K : ℚ) ^ 2 * (K : ℚ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hK1]) (by positivity)
          _ = (K : ℚ) ^ 4 := by ring
      have hK4_nn : (0 : ℚ) ≤ (K : ℚ) ^ 4 := by positivity
      linarith only [h1, h2, h3', hK4_nn]
    calc (10 ^ 3 : ℚ) * (L : ℚ) * (K : ℚ)
        ≤ 4 * (K : ℚ) ^ 4 := h3
      _ ≤ 1 * (6 : ℚ) ^ ((L - 1) * (4 * K ^ 2)) := by linarith only [hexp_growth]
      _ ≤ (2 : ℚ) ^ m' * (6 : ℚ) ^ ((L - 1) * (4 * K ^ 2)) :=
          mul_le_mul_of_nonneg_right h2m' (by positivity)
  obtain ⟨t, ht_le, hmodes⟩ := strict_modes_of_chebyshev_mixture hL2 hm'_ge4 hm'_even hTmax_gt rfl
    P T M_ref hM_pos hdeg h0 h1 hdecomp hmass_lo hmass_hi hmean_gap hmean_lo hmean_hi hvar_hi
    herr_hi hend_hi hM_big
  have hp0_pos : 1 ≤ p ⟨0, by omega⟩ := by
    dsimp only [p]; rw [Nat.sub_zero]
    have h1 : 1 ≤ L - 1 := by omega
    have h2 : 1 ≤ K ^ 2 := by nlinarith only [hK_ge]
    nlinarith only [h1, h2]
  exact ⟨CorLIdx L p q d₁ d₂ × Bool, inferInstance, coronaLJoin L p q d₁ d₂ t,
    coronaLJoin_connected (by omega) hp0_pos hd1_ge,
    coronaLJoin_isCoronaGraph L p q d₁ d₂ t,
    coronaLJoin_vwc L p q d₁ d₂ t,
    hmodes⟩

end Conjectures.VWC
