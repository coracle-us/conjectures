# Lean 4 + Mathlib Formalizations (`formal/`)

Complete, zero-`sorry`, zero-`native_decide`, adversarially audited Lean 4.33.1 + Mathlib formalizations for **all six papers** in [`coracle-us/conjectures`](https://github.com/coracle-us/conjectures).

## Quick Verification

Requires `elan` (`leanprover/lean4:v4.33.1`, pinned in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json)).

```bash
cd formal
lake exe cache get                     # fetch prebuilt Mathlib v4.33.1 oleans
lake build Conjectures                 # build all 6 papers (86 files, 105,667 LOC)
lake env lean audit_all_axioms.lean    # verify #print axioms on all 146 headline theorems
```

Every one of the **146 headline theorems** in [`audit_all_axioms.lean`](audit_all_axioms.lean) depends **strictly on the three standard Lean 4 / Mathlib axioms** `[propext, Classical.choice, Quot.sound]` (with `GyiresConjecture20.Order4.rootCertTree_ok` depending solely on `[propext]`), with **zero escape tokens** (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `partial`, `Lean.trustCompiler`, `Lean.ofReduceBool`) across all 105,667 lines of code. All finite computational certificates are checked inside Lean 4's pure C++ kernel (`decide` / `decide +kernel`).

---

## Formalized Papers & Entrypoints

| # | Paper / Track | Entrypoint | Modules | LOC | Primary Mathlib Definitions | Headline Theorems Audited |
|---:|:---|:---|---:|---:|:---|---:|
| **1** | **Chollet's Permanent Conjecture Through Order $n = 10$** | [`Conjectures/CholletOrder10/Main.lean`](Conjectures/CholletOrder10/Main.lean) | 12 | 22,335 | `Matrix.PosSemidef`, `Matrix.permanent`, Hadamard `⊙`, `ComplexOrder` | 6 |
| **2** | **Lieb's General Subgroup Permanental Dominance Conjecture (Order 5)** | [`Conjectures/LiebOrder5/Main.lean`](Conjectures/LiebOrder5/Main.lean) | 8 | 13,670 | `Matrix.PosSemidef`, `Matrix.permanent`, `Subgroup (Equiv.Perm (Fin 5))`, `Representation ℂ H V`, `Representation.IsIrreducible`, `Representation.character` | 10 |
| **3** | **Order-Complex $h$-Polynomials of Geometric Lattices** | [`Conjectures/GeometricLatticeHPoly/Main.lean`](Conjectures/GeometricLatticeHPoly/Main.lean) | 7 | 12,016 | `Matroid`, `Matroid.IsFlat`, `Matroid.eRank`, `GaloisField`, `Polynomial ℕ` | 13 |
| **4** | **Levit–Mandrescu VWC Independence Polynomials** | [`Conjectures/VWC/Main.lean`](Conjectures/VWC/Main.lean) | 6 | 8,541 | `SimpleGraph`, `SimpleGraph.IsIndepSet`, `SimpleGraph.indepNum`, `SimpleGraph.Connected`, `SimpleGraph.IsBipartite`, `Polynomial ℕ` | 17 |
| **5** | **Lieb's General Subgroup Permanental Dominance Conjecture (Order 6)** | [`Conjectures/LiebOrder6/Main.lean`](Conjectures/LiebOrder6/Main.lean) | 36 | 35,344 | `Matrix.PosSemidef`, `Matrix.permanent`, `Subgroup (Equiv.Perm (Fin 6))`, `Representation ℂ H V`, `Representation.IsIrreducible`, `Representation.character` | 55 |
| **6** | **Gyires's Permanent Ratio Conjecture (Minc Conjecture 20: Order 4 & All-$n$)** | [`Conjectures/GyiresConjecture20/Main.lean`](Conjectures/GyiresConjecture20/Main.lean) | 16 | 13,761 | `Matrix.permanent`, `Matrix.PosSemidef`, `Real.exp`, `MeasureTheory.integral`, `Finset`, `Equiv.Perm` | 45 |
| | **Unified Root** | [`Conjectures.lean`](Conjectures.lean) | **85 (+1)** | **105,667** | All six papers imported & compiled together | **146 / 146** |

---

## Track Details & Honest Scope Notes

### 1. Chollet's Permanent Conjecture Through Order 10 (`Conjectures/CholletOrder10/`)
- **Headline theorems:** `CholletOrder10.chollet_through_10` (real symmetric PSD, $1 \le n \le 10$), `CholletOrder10.chollet_through_10_complex` (complex Hermitian PSD, $1 \le n \le 10$), `CholletOrder10.chollet_self_conj_{7,8,9,10}`.
- **What is formalized:** All **480 / 480** exact real-interval Bernstein positivity certificates (`CertsN7`–`CertsN10P3`, covering $[0, 1]$ with zero gaps), the $n = 10$ small-entry $3 \times 3$ triangle-packing Lieb + Okumura cubic SOS bound (`SmallEntry10`, `SmallEntryProof`), and the complete analytic double-border & Hermitian-to-real reduction (`AnalyticBase`, `DoubleBorder`) directly to Mathlib `Matrix.PosSemidef`, `Matrix.permanent`, and Hadamard product `⊙`.
- **Companion standalone artifact:** [`../results/chollet-permanent-through-10/CholletCertificates.lean`](../results/chollet-permanent-through-10/CholletCertificates.lean) remains available as a lightweight zero-Mathlib Lean 4.27.0 certificate check.

### 2. Lieb's Permanental Dominance Conjecture in Order 5 (`Conjectures/LiebOrder5/`)
- **Headline theorems:** `LiebOrder5.lieb_order5_all_subgroups`, `order5_all_subgroups`, `order5_{S5,A5,F20,D5}_dominance`, `order4_all_subgroups`, `order4_A4_dominance`, `a4_omega_dominance`, `a4_omega_bar_dominance`.
- **What is formalized:** Unconditional quantification over every `H : Subgroup (Equiv.Perm (Fin 5))` (all 156 subgroups across 19 conjugacy classes), every finite-dimensional irreducible complex `ρ : Representation ℂ H V` (`Representation.IsIrreducible`), and every $5 \times 5$ complex Hermitian PSD `A : Matrix (Fin 5) (Fin 5) ℂ`. Proves both `(d_chi_H H ρ.character A).im = 0` and `(d_chi_H H ρ.character A).re ≤ A.permanent.re`. Includes complete universal character completeness (`irrep_character_mem_of_orthonormal_reps`), all 8 order-4 and 11 order-5 pure-kernel Walled-Brauer SOS certificates over $\mathbb{Z}, \mathbb{Z}[i], \mathbb{Z}[\sqrt{5}], \mathbb{Z}[\zeta_5]$ (`CertsS4`, `CertsS5`), and a 100% self-contained, zero-external-axiom formalization of Zeng's order-4 $A_4(\omega, \bar\omega)$ theorem (`A4Order4.lean`, 2,680 LOC).

### 3. Geometric-Lattice Order-Complex $h$-Polynomials (`Conjectures/GeometricLatticeHPoly/`)
- **Headline theorems:**
  - **Theorem A:** `disproof_geometricLattice_hPoly_unimodal` (explicit finite simple rank-10 Mathlib `Matroid` $\mathcal{A}_{10,27}$), `theorem_A_rank10_exact_window` (global rank-10 classification for **every** prime power $q = p^e$: unimodal iff $q \notin \{27, 29, \dots, 73\}$, strict valley inside, strict monotonicity for all $q \ge 75$), `theorem_A_all_rank_ge_11_matroid`, `disproof_geometricLattice_hPoly_unimodal_every_rank_ge_10` (existence of a finite simple rank-$r$ non-unimodal Mathlib `Matroid` for **every** $r \ge 10$), and `theorem_A_projective_G`.
  - **Theorem B:** `theorem_B_low_rank_unimodality` (`properChainPoly M` unimodal for $1 \le r \le 6$, `fullChainPoly M` unimodal for $1 \le r \le 8$, for every finite Mathlib `Matroid`).
  - **Theorem C:** `theorem_C_basterfield_kelly_greene` ($W_1(M) \le W_{r-1}(M)$), `theorem_C_rank4_const_line_size`, `theorem_C_rank4_melchior`.
  - **Theorem D:** `theorem_D_whittle_qlift` ($Z_{L_q(M)}(m) = \sum_{j=0}^m S_M(m, j; q)$) and `theorem_D_whittle_directSum` (direct-sum multiplicativity), plus concrete matroid cross-checks `concrete_A4_2_hPoly` and `concrete_G4_2_hPoly`.
- **Honest scope notes:** Theorem A for $\mathcal{A}_{r,q}$ (including the universal $\forall r \ge 10$ matroid disproof), Theorem B, Theorem C (unconditional Basterfield–Kelly/Greene and constant-line-size rank-4), and Theorem D are proved 100% end-to-end on genuine Mathlib `Matroid`s via Crapo hyperplane absorption (`Absorption.lean`) and `GaloisField` linearized polynomials (`MatroidExistence.lean`). `theorem_A_projective_G` / `concrete_G4_2_hPoly` certify the closed-form evaluator `evalG_h` for $\mathcal{G}_{r,q}$, and `theorem_C_rank4_melchior` takes the explicit Melchior inequality hypothesis on rank-3 flats (oriented matroids are not yet in Mathlib).

### 4. Levit–Mandrescu VWC Independence Polynomials (`Conjectures/VWC/`)
- **Headline theorems:** `disproof_log_concavity_bip_694`, `disproof_unimodality_bip_704`, `disproof_corona_lc_1721`, `disproof_corona_uni_1973`, `baker_corona_uni_2037`, `trimodal_bip_7602`, `favaron_iff_isVeryWellCovered` (full `↔`), `universal_vwc_theorem` (full `↔`), `indepPoly_acyclic_vwc_eq_corona`, `indepPoly_ferrers_corona`, `indepPoly_ferrers_vwc`, `exists_tie_free_ferrers_t`, `strict_L_modality_bipartite` (unconditional $\forall L \ge 1$), `strict_L_modality_corona` (unconditional $\forall L \ge 1$), and existential summary theorems `exists_bipartite_vwc_not_logConcave`, `exists_bipartite_vwc_not_unimodal`, `exists_corona_not_unimodal`.
- **Honest scope notes:** Every theorem above is proved directly on Mathlib `SimpleGraph` and `Polynomial ℕ`. The exhaustive finite check that all connected VWC graphs with $\alpha \le 7$ ($|V| \le 14$) are strictly log-concave remains verified by exact C++20 `__int128` in [`../results/levit-mandrescu-vwc/exhaust_certify_m2_to_m7.cpp`](../results/levit-mandrescu-vwc/exhaust_certify_m2_to_m7.cpp). The lightweight zero-Mathlib Lean 4.27.0 companion [`../results/levit-mandrescu-vwc/VWCDisproof.lean`](../results/levit-mandrescu-vwc/VWCDisproof.lean) is also retained.

### 5. Lieb's Permanental Dominance Conjecture in Order 6 (`Conjectures/LiebOrder6/`)
- **Headline theorems (55 audited):** `LiebOrder6.lieb_order6_all_subgroups`, `order6_all_subgroups`, `order6_intransitive_dominance`, `transitive_subgroup_S6_classify`, `transitive_subgroup_S6_classify_canon`, `char_complete_C41..C56`, `core1_dominance`, `core2_dominance`, `core3_dominance`, `core4_dominance`, and all 28 master certificate theorems (`cert_S6_det_nonneg` .. `cert_D6_mm_nonneg`).
- **What is formalized:** Unconditional quantification over **every** `H : Subgroup (Equiv.Perm (Fin 6))` (all 1,455 subgroups across 56 conjugacy classes), **every** finite-dimensional irreducible complex `ρ : Representation ℂ H V`, and **every** $6 \times 6$ complex Hermitian PSD `A : Matrix (Fin 6) (Fin 6) ℂ`. Includes all 40 intransitive classes (`Intransitive.lean`, including all 11 subdirect-product classes), complete 16-class transitive classification (`TransitiveClassify.lean`), complete character tables (`CharTableEngine/Small/Big.lean`), all 23 degree-6 WB-SOS masters deduplicated into 333 unique terms across 18 LPT-balanced shards (`CertsS6_01..18.lean`, `FastWBSOS.lean`, `FastWBSOSGen.lean`, `OrbitsS6.lean`, pure kernel `decide +kernel`), all 5 elementary analytic masters (`CertsS6E.lean`), CORE #1 (`Core1.lean`), independent 51-term sparse WB-Schur certificate for CORE #2 (`Core2.lean`), and 23-block exact integer Gershgorin WB-Schur certificates for CORES #3–#4 (`Cores34.lean`, `SchurEngine.lean`).
- **Honest scope & prior-priority notes:** Full prior priority for **CORE #2 (`#51 ch0`: $C_2 \wr S_3$ trivial = Marcus's block-permanent conjecture at $m=3, k=2$)** and `#53 ch0` ($m=2, k=3$) belongs to **Daniel Tubbenhauer** (`arXiv:2611.22058`, Nov 2026); `Core2.lean` provides an independent zero-external-axiom proof so `lieb_order6_all_subgroups` depends strictly on standard Lean axioms. Orders $n \ge 7$ remain open for general subgroups.

### 6. Gyires's Permanent Ratio Conjecture / Minc Conjecture 20 (`Conjectures/GyiresConjecture20/`)
- **Headline theorems (45 audited):**
  - **Complete Order $n = 4$ (`Order4Analytic`, `Order4Outer`, `Order4Tree1..4`, `Order4TreeTop`, `Order4Complete`):** `gyires_single_term_order4` ($\forall A \in \Omega_4,\; 3\operatorname{per}(AA^T) \le 32\operatorname{per}(A)^2$ with equality $\iff A = J_4$), `gyires_conjecture20_order4` (equality $\iff A = J_4$), `Order4.order4_ball_strict` ($0 < \|A - J_4\|_F^2 \le 1/4$), `Order4.checkTree_sound`, and `Order4.rootCertTree_ok` (4,726 Q20 leaves across 27 shards verified in pure kernel `decide`, `[propext]` only).
  - **All-$n$ Structural & Exact Families (`Structural`, `Order3`, `UniformId`, `GaussianMother`):** Cauchy–Binet & Bargmann–Fock identities, submultiplicativity equivalence, $\mathcal{G}_n \implies$ Gyires Conj. 20 & Van der Waerden depth barrier, strict block-direct-sum closure, all-$n$ permutation-equivalent PSD (`gyiresSingleTerm_of_perm_equiv_posSemidef_of_vdw`), complete zero-computer $n = 3$ (`vanDerWaerden_order3`, `permanent_contraction_order3`, `gyires_single_term_order3`, `gyires_conjecture20_order3`), Robin Hood majorization & all-$n$ uniform-plus-identity matrices (`robinHood_bargmann_fock`, `uniform_add_id_gyiresSingleTerm`, `uniform_add_id_gyiresConj20`), and 1D truncated-Gaussian mother inequality (`invMills_second_deriv_pos`, `truncated_gaussian_mother`).
  - **All-$n$ Quantitative $J_n$-Neighborhoods (`SubmatrixPerm`, `AllNNeighborhood`):** `tail_bound_frob`, `tail_bound_frob_ge5`, `tail_bound_schatten1`, `gyires_neighborhood_frob` ($\|A - J_n\|_F \le \frac{1}{10}n^{-5/12}$), `gyires_neighborhood_frob_conj20`, `gyires_neighborhood_schatten1`, and `gyires_neighborhood_lowRank` ($\operatorname{rank}(A) \le r+1$, $\|A - J_n\|_F \le \frac{1}{50}r^{-5/6}$).
- **Honest scope note:** Unrestricted all-$n$ Gyires Conjecture 20 on the interior of $\Omega_n$ away from $J_n$ remains open for general $n \ge 5$. `gyiresSingleTerm_of_perm_equiv_posSemidef_of_vdw` takes Van der Waerden's theorem as an explicit hypothesis for general $n$ (and is instantiated unconditionally at $n = 3$ in `gyiresSingleTerm_of_perm_equiv_posSemidef_order3`).
