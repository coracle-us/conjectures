# Play B Shortlist: 2026 "Refuted Key Results" & Counterexample Fidelity Audit

- **Total `formal-papers-2026` papers:** `4913`
- **With `## Formalization Notes`:** `3996` (81.3%)
- **Mentioning `counterexample`:** `2587` (52.7%)
- **Mentioning `erratum`:** `41` (0.8%)
- **Explicit `Refuted Key Results` section:** `109` (2.2%)

## Subject Breakdown (Top 18 by Volume)

| Subject | Total | Notes | Counterexample | `erratum` | `Refuted Key Results` |
|:---|---:|---:|---:|---:|---:|
| `unknown` | 929 | 791 | 519 | 22 | 37 |
| `math.CO` | 731 | 552 | 324 | 0 | 5 |
| `math.OC` | 649 | 550 | 410 | 1 | 9 |
| `cs.LG` | 403 | 339 | 223 | 3 | 8 |
| `cs.IT` | 362 | 287 | 179 | 4 | 11 |
| `math.IT` | 362 | 287 | 179 | 4 | 11 |
| `math.NA` | 334 | 285 | 204 | 3 | 2 |
| `cs.NA` | 323 | 275 | 194 | 3 | 2 |
| `math.NT` | 292 | 228 | 120 | 0 | 1 |
| `math.PR` | 268 | 215 | 125 | 2 | 2 |
| `math-ph` | 266 | 224 | 164 | 9 | 7 |
| `math.MP` | 266 | 224 | 164 | 9 | 7 |
| `math.DS` | 228 | 202 | 147 | 1 | 2 |
| `math.ST` | 181 | 156 | 108 | 0 | 5 |
| `quant-ph` | 178 | 144 | 87 | 1 | 5 |
| `stat.TH` | 177 | 152 | 104 | 0 | 4 |
| `math.FA` | 160 | 125 | 85 | 0 | 4 |
| `stat.ML` | 154 | 134 | 91 | 3 | 3 |

## Top 30 Stronghold Audit Candidates (`math.CO`, `math.RA`, `math.NT`, `math.GR`, `cs.DM`, `cs.CC`, `math.OC`, `math.AC`, `math.LO`)

Ranked by explicit `Refuted Key Results` section, `erratum` / Lean counterexample density, zero extra axioms, and non-triviality.

### 1. `arXiv:2607.25223` — Event-Triggered Discrete-Time Multivariable Extremum Seeking Systems (score `95`)
- **Subjects:** `math.OC` · **License:** `Apache-2.0` · **Path:** [`arxiv/2607.25223/README.md`](repos/formal-papers-2026/arxiv/2607.25223/README.md)
- **Signals:** `Refuted Key Results` · `counterexample×4` · `0-extra-axioms`
- **Note headings:** (1) Assumption 1 Non-Resonance Index Quantifiers (`assumption_w`, Eq. (7) `eq:omega_iNotIn`) | (2) Sign in the Perturbation Vector $\delta_i[k]$ (Eq. (14) `eq:Delta_i_20250222_1`) | (3) Difference Equations and Frozen Field (Eqs. (24), (30), (38): `eq:hatG_20260313_4`, `eq:hatG_20260318_1`, `eq:f1_20260321_1`) | (4) Discrete-Time Lyapunov Equations (Assumption 2 `assumption_lyapunovEq`, Eqs. (48)–(49) `eq:LyapEq_1`–`eq:LyapEq_2`, Eq. (57) `eq:lyapfunc_1`) | (5) Non-Periodic $O(\varepsilon)$ Averaging Claims in Appendix A (Theorem 2 `corpuschristi2`, Theorem 3 `corpuschristi3`)
- **Counterexample decls:** `GradientSystem.lean`, `GradientSystem.lean`, `Errata.lean`, `Errata.lean`

### 2. `arXiv:2609.14537` — Controlling quantum state transfer in rooted products (score `89`)
- **Subjects:** `quant-ph`, `math.CO` · **License:** `Apache-2.0` · **Path:** [`arxiv/2609.14537/README.md`](repos/formal-papers-2026/arxiv/2609.14537/README.md)
- **Signals:** `Refuted Key Results` · `counterexample×10` · `0-extra-axioms`
- **Note headings:** (1) Refuted Key Results (Section 5) | (2) Repairable Discrepancies (Counterexample + Sharp Repair Proved)
- **Counterexample decls:** `Papers.arxiv_2609_14537.counterexample_lemma2_zero_eigenvalue`, `Papers.arxiv_2609_14537.counterexample_lemma3_noncontrollable`, `Papers.arxiv_2609_14537.refutation_lemma_controllable_condition`

### 3. `arXiv:2604.01507` — The Quantum Walk Characteristic Polynomial Distinguishes All Strongly Regular Graphs of Prime Orde (score `80`)
- **Subjects:** `quant-ph`, `math.CO` · **License:** `Apache-2.0` · **Path:** [`arxiv/2604.01507/README.md`](repos/formal-papers-2026/arxiv/2604.01507/README.md)
- **Signals:** `Refuted Key Results` · `counterexample×13` · `0-extra-axioms`
- **Note headings:** (1) Refuted Key Result: Theorem 1.1 (`qwalkRoldan.tex:128–134`) and Section 2.1 Circulant Claim (`qwalkRoldan.tex:172–175`) | (2) Proposition 4.1 (`qwalkRoldan.tex:291–321`) | (3) Invariant Subspace in the Proof of Lemma 4.4 (`qwalkRoldan.tex:385–405`) | (4) Section 5 Proof Steps 1–3 and Remark 5.1 (`qwalkRoldan.tex:480–513`) | (5) Table 1 Column Header Swap (`qwalkRoldan.tex:532–558`)

### 4. `arXiv:2601.12383` — An efficient penalty decomposition algorithm for minimization over sparse symmetric sets (score `80`)
- **Subjects:** `math.OC` · **License:** `Apache-2.0` · **Path:** [`arxiv/2601.12383/README.md`](repos/formal-papers-2026/arxiv/2601.12383/README.md)
- **Signals:** `Refuted Key Results` · `counterexample×6` · `0-extra-axioms`
- **Note headings:** (1) Normal cones of the cardinality set (`PDQN.tex:626-640`, `arXiv:2601.12383`) | (2) Local minimizers need not be `CC-AM` stationary (`thm:locmin-CCAM`, `PDQN.tex:775-784`, `arXiv:2601.12383`) | (3) Inner support-selection freeze and `thm:BCD_convergence`(ii) (`PDQN.tex:960-963, 990-991, 1676-1688`, `arXiv:2601.12383`) | (4) Unbounded-domain statements (`C = ℝ^n`) (`PDQN.tex:1158-1170, 1282-1299, 1413-1422, 1544-1562, 1652-1658, 1748-1769`, `arXiv:2601.12383`) | (5) Pre-entrance failure of Proposition `prop:uniform-penalty-bound` (`PDQN.tex:1473-1487`, `arXiv:2601.12383`)

### 5. `arXiv:2606.16647` — Generalized Bell polynomial operators arising from generalized normal ordering (score `73`)
- **Subjects:** `math.NT` · **License:** `Apache-2.0` · **Path:** [`arxiv/2606.16647/README.md`](repos/formal-papers-2026/arxiv/2606.16647/README.md)
- **Signals:** `Refuted Key Results` · `counterexample×3` · `0-extra-axioms`
- **Note headings:** (1) Theorem 3.1, Eq. (37), and Eq. (36) | (2) Theorem 3.3 and Eq. (41) | (3) Theorem 3.4, Eq. (43), and Eq. (44) Nonlinear RHS | (4) Theorem 3.5 and Eq. (46)

### 6. `arXiv:2603.00210` — Universal NP-Hardness of Clustering under General Utilities (score `70`)
- **Subjects:** `cs.CC`, `cs.AI` · **License:** `Apache-2.0` · **Path:** [`arxiv/2603.00210/README.md`](repos/formal-papers-2026/arxiv/2603.00210/README.md)
- **Signals:** `Refuted Key Results` · `counterexample×7` · `0-extra-axioms`

### 7. `arXiv:2605.19702` — A Hierarchy of Tinhofer Graphs: Separations and Membership Testing (score `70`)
- **Subjects:** `cs.CC` · **License:** `Apache-2.0` · **Path:** [`arxiv/2605.19702/README.md`](repos/formal-papers-2026/arxiv/2605.19702/README.md)
- **Signals:** `Refuted Key Results` · `counterexample×4` · `0-extra-axioms`

### 8. `arXiv:2604.25467` — Subspace Optimization for Efficient Federated Learning under Heterogeneous Data (score `69`)
- **Subjects:** `cs.LG`, `math.OC` · **License:** `Apache-2.0` · **Path:** [`arxiv/2604.25467/README.md`](repos/formal-papers-2026/arxiv/2604.25467/README.md)
- **Signals:** `Refuted Key Results` · `counterexample×3` · `0-extra-axioms`
- **Note headings:** (1) Theorem 1 (`thm:convergence`, `theory.tex:1020`, `arXiv:2604.25467v1`) and Corollary 1 (`eq:corollary_harmonic_refined_main_bound`, `theory.tex:1306`, `arXiv:2604.25467v1`) | (2) Mixed-Term Orthogonality Step in Lemma 3 (`theory.tex:529-542`, `arXiv:2604.25467v1`)

### 9. `arXiv:2605.13434` — Rescaled Asynchronous SGD: Optimal Distributed Optimization under Data and System Heterogeneity (score `67`)
- **Subjects:** `cs.LG`, `cs.DC`, `math.OC`, `stat.ML` · **License:** `Apache-2.0` · **Path:** [`arxiv/2605.13434/README.md`](repos/formal-papers-2026/arxiv/2605.13434/README.md)
- **Signals:** `Refuted Key Results` · `counterexample×3` · `0-extra-axioms`
- **Note headings:** (1) Appendix D.2 (Eq. (21), `arxiv_asgd.tex:1643-1654`): Non-Constant Steady-State Delays and Exact $\Gamma_i$ Formula

### 10. `arXiv:2601.18450` — On the existence of heavy columns in binary matrices with distinct rows (score `65`)
- **Subjects:** `cs.DM` · **License:** `Apache-2.0` · **Path:** [`arxiv/2601.18450/README.md`](repos/formal-papers-2026/arxiv/2601.18450/README.md)
- **Signals:** `Refuted Key Results` · `counterexample×3` · `0-extra-axioms`

### 11. `arXiv:2602.18305` — On A. V. Anisimov's problem for finding a polynomial algorithm checking inclusion of context-free languages in group languages (score `65`)
- **Subjects:** `cs.FL`, `math.CO` · **License:** `Apache-2.0` · **Path:** [`arxiv/2602.18305/README.md`](repos/formal-papers-2026/arxiv/2602.18305/README.md)
- **Signals:** `Refuted Key Results` · `counterexample×3` · `0-extra-axioms`

### 12. `arXiv:2609.06897` — Gramian-Informed Framework for Edge Flow Network Analysis Against Nodal Attacks (score `64`)
- **Subjects:** `math.OC` · **License:** `Apache-2.0` · **Path:** [`arxiv/2609.06897/README.md`](repos/formal-papers-2026/arxiv/2609.06897/README.md)
- **Signals:** `counterexample×4` · `0-extra-axioms`
- **Note headings:** (1) Discrete-time impulse-train Gramian matrix $\mathcal{Q}^k$ | (2) Outer-sum grouping in continuous-time directed line impulse-train formula
- **Counterexample decls:** `Papers.arxiv_2609_06897.thm_step_discrete_paper_formula_counterexample`, `Papers.arxiv_2609_06897.thm_line_impulse_train_continuous_paper_formula_counterexample`

### 13. `arXiv:2609.26337` — An Infinitary and a Cyclic Sequent Calculus for Non-Monotone Inductive Definitions (score `61`)
- **Subjects:** `cs.LO`, `math.LO` · **License:** `Apache-2.0` · **Path:** [`arxiv/2609.26337/README.md`](repos/formal-papers-2026/arxiv/2609.26337/README.md)
- **Signals:** `erratum×3` · `counterexample×7` · `0-extra-axioms`
- **Note headings:** (1) Unindexed Set-Sequent Derivations (`infinite-proofs.tex`, `app-generic-calculuc.tex`) | (2) Literal Rule-Head Schedule in Completeness Search Trees (`app-completeness.tex`) | (3) Omitted $\mathrm{IH}_Q$-Freshness Guard in `(ind)` (`app-relation.tex`)

### 14. `arXiv:2603.17601` — An optimal control approach to nonlinear wave speed selection in reaction-diffusion equations (score `60`)
- **Subjects:** `math.AP`, `math.OC`, `q-bio.TO` · **License:** `Apache-2.0` · **Path:** [`arxiv/2603.17601/README.md`](repos/formal-papers-2026/arxiv/2603.17601/README.md)
- **Signals:** `counterexample×12` · `0-extra-axioms`
- **Note headings:** (1) Section 2: Omitted Square on $D(\boldsymbol{u})$ in the Intermediate $\partial \mathcal{H}/\partial v$ Display | (2) Section 3: Back-Edge Integration Anchor $\bar{u} = 1$ in $\hat{\varphi}$ | (3) Subsection 3.2: First Argument of the Second Beta Term in $F(\beta)$ | (4) Subsection 3.2: Factor of $2$ in the $m = 2$ Porous–Fisher Wave-Speed Bound | (5) Subsection 3.2: Effective Exponent $m = p + q - 1$ for $D(u) = u^p$, $f(u) = u^q(1 - u)$

### 15. `arXiv:2602.02087` — Efficient Swap Regret Minimization in Combinatorial Bandits (score `60`)
- **Subjects:** `cs.LG`, `math.OC`, `stat.ML` · **License:** `Apache-2.0` · **Path:** [`arxiv/2602.02087/README.md`](repos/formal-papers-2026/arxiv/2602.02087/README.md)
- **Signals:** `counterexample×10` · `0-extra-axioms`
- **Note headings:** (1) Unrestricted $1 / (4 d^3)$ Minimum-Eigenvalue Bound for Barycentric Spanners | (2) Unprojected Initialization $q_1 = [1/d, \dots, 1/d] \notin \mathcal{P}$ in Algorithm 2 | (3) Mixing Penalty Power in Proposition 3.11 | (4) Intermediate Quadratic-Form Step in the Variance Analyses | (5) Action-Set Cardinality Edge Case ($m = 1$) in `Lazy-ComBand` and `Swap-ComBand`

### 16. `arXiv:2606.08009` — On the Regularity of Dominant and Almost Complete Intersection Monomial Ideals (score `60`)
- **Subjects:** `math.AC` · **License:** `Apache-2.0` · **Path:** [`arxiv/2606.08009/README.md`](repos/formal-papers-2026/arxiv/2606.08009/README.md)
- **Signals:** `counterexample×5` · `0-extra-axioms`
- **Note headings:** (1) Eq. (1.4) — Summation Upper Limit (`Manuscript.tex`, line 145) | (2) Theorem 1.6, Eq. (1.7) — Missing Disjointness for $j > h$ (`Manuscript.tex`, lines 180–183) | (3) Lemma 1.12 — Minimal-Generator Hypothesis Omitted in Statement (`Manuscript.tex`, lines 277–279) | (4) Theorem 1.15 & Proposition 1.18 — Missing Squarefreeness on $u_{q+1}$ (`Manuscript.tex`, lines 306–334, 366–376) | (5) Example 1.16 — Degree and LCM-Divisibility Arithmetic (`Manuscript.tex`, line 342)

### 17. `arXiv:2602.21429` — Provably Safe Generative Sampling with Constricting Barrier Functions (score `60`)
- **Subjects:** `cs.LG`, `cs.AI`, `cs.SY`, `eess.SY`, `math.OC` · **License:** `Apache-2.0` · **Path:** [`arxiv/2602.21429/README.md`](repos/formal-papers-2026/arxiv/2602.21429/README.md)
- **Signals:** `Refuted Key Results` · `counterexample×2` · `0-extra-axioms`

### 18. `arXiv:2610.00738` — Q-MINO: A Minimal-Norm Method for Quantization-Aware Training (score `60`)
- **Subjects:** `math.OC` · **License:** `Apache-2.0` · **Path:** [`arxiv/2610.00738/README.md`](repos/formal-papers-2026/arxiv/2610.00738/README.md)
- **Signals:** `Refuted Key Results` · `0-extra-axioms`
- **Note headings:** (1) Surrogate Gradient Assumption Ambiguity (§3.1 vs. Appendix A) | (2) Lemma 2 (Subgradient Tracking & Quantized Drift Bound) — Refuted | (3) Lemma 3 Proof Formula Typography (`ARXIVqmino.tex:413`) | (4) Lemma 4 (Sufficient Decrease / Descent Lemma) — Refuted | (5) Theorem 5 (Asymptotic Convergence and Neighborhood Attainment under KL Property) — Part 2 Refuted

### 19. `arXiv:2606.19707` — Axiomatic Justification in Constructive Morse Set Theory (score `56`)
- **Subjects:** `math.LO` · **License:** `Apache-2.0` · **Path:** [`arxiv/2606.19707/README.md`](repos/formal-papers-2026/arxiv/2606.19707/README.md)
- **Signals:** `counterexample×7` · `0-extra-axioms`
- **Note headings:** (1) Item `4.4.33` — Second vs. Third Coordinate in Constant Existential Elimination | (2) Item `4.4.35` — Missing Inner Application and Extra Coordinate Projection in Existential Monotonicity | (3) Item `4.4.40` — Third vs. First Coordinate in Explicit Choice from Justification Sets

### 20. `arXiv:2604.15416` — StoSignSGD: Unbiased Structural Stochasticity Fixes SignSGD for Training Large Language Models (score `56`)
- **Subjects:** `cs.LG`, `cs.AI`, `math.OC` · **License:** `Apache-2.0` · **Path:** [`arxiv/2604.15416/README.md`](repos/formal-papers-2026/arxiv/2604.15416/README.md)
- **Signals:** `counterexample×4` · `0-extra-axioms`
- **Note headings:** (1) Domain Inclusion Direction and Expectation in `thm:oco-lower-bound` (`arxiv.tex:1366-1371`) | (2) Complexity Constant `39326` and Ceiling Conditions in `thm:nonconvex-bound` (`arxiv.tex:216-226, 1441-1447`) | (3) Inner Block Size `81/4` vs. `441/4` and Unconditioned `1323` Bound in `thm:nonconvex-bound-unif` (`arxiv.tex:1507-1517, 1587-1589`)

### 21. `arXiv:2608.10246` — Towards Co-Designed Event-Triggered Extremum Seeking (score `56`)
- **Subjects:** `math.OC`, `cs.SY`, `eess.SY` · **License:** `Apache-2.0` · **Path:** [`arxiv/2608.10246/README.md`](repos/formal-papers-2026/arxiv/2608.10246/README.md)
- **Signals:** `Refuted Key Results` · `0-extra-axioms`
- **Note headings:** (1) Theorem 1 (`L_CSS2026.tex:522–604`): Irreparable Refutation of Actual Closed-Loop Trajectory Existence and `O(1/ω)` Gradient Averaging Proximity | (2) Proposition 1 (`Eq. (56)`, `L_CSS2026.tex:606–696`): Irreparable Refutation of Positive Actual Minimum Inter-Event Time and `|φ(t) - φ_av(t)| ≤ O(1/ω)` | (3) Minor Notation and Index Notes in Section II (`L_CSS2026.tex`)

### 22. `arXiv:2604.06525` — Stochastic Auto-conditioned Fast Gradient Methods with Optimal Rates (score `55`)
- **Subjects:** `math.OC`, `cs.LG` · **License:** `Apache-2.0` · **Path:** [`arxiv/2604.06525/README.md`](repos/formal-papers-2026/arxiv/2604.06525/README.md)
- **Signals:** `counterexample×9` · `0-extra-axioms`
- **Note headings:** (1) One-step descent equality on `{ΔG = 0}` (Lemma 2, `main.tex` L912–924) | (2) Omitted factor `1/2` in the one-step recursion (Lemma 4, `main.tex` L1082–1101) | (3) Anytime stepsize lower bound and downstream rate factor (Lemma 6, `main.tex` L1353–1361; Theorems 3.2, 3.3, and 3.4) | (4) Linear vs. squared `v_i` normalization in `a_k` and `v_k^{max}` (Lemma 7 and Corollary 1, `main.tex` L630, L847, L1383, L1426, L1806, L2003) | (5) Relaxed `η_{k-1}^2` weighting in the gradient-noise sum lemmas (Lemmas 8, 10, and 11, `main.tex` L1437, L1697, L1875)
- **Counterexample decls:** `Papers.arxiv_2604_06525.counterexample_descent_one_step_equality`, `Papers.arxiv_2604_06525.counterexample_prop_main_recursion`, `Papers.arxiv_2604_06525.counterexample_stepsizeAnytime_lowerbound`, `Papers.arxiv_2604_06525.counterexample_squared_v_normalization`, `Papers.arxiv_2604_06525.counterexample_noise_sum_relaxed`

### 23. `arXiv:2601.00529` — The Mattila-Sjölin problem for the k-distance over a finite field (score `55`)
- **Subjects:** `math.CO`, `math.NT` · **License:** `Apache-2.0` · **Path:** [`arxiv/2601.00529/README.md`](repos/formal-papers-2026/arxiv/2601.00529/README.md)
- **Signals:** `counterexample×7` · `0-extra-axioms`
- **Note headings:** (1) Typographical Slip in Quadratic Character Definition (Section 2.1) | (2) Standard vs. General Gauss Sum in Lemma  and Proposition  | (3) Missing $t \neq 0$ Hypothesis in Proposition  | (4) Missing $t \neq 0$ Hypothesis in Lemma (i) | (5) Unscaled Negative Term in Lemma (ii)
- **Counterexample decls:** `lem3_1_false_arbitrary_char_vs_stdChar`, `prop_FSF_false_at_zero`, `lemma_main_part_i_false_at_zero`, `lemma_main_part_ii_false_small_q`

### 24. `arXiv:2603.19669` — Structural and Spectral Properties of Prime Order Element Graph of Finite Abelian Groups (score `55`)
- **Subjects:** `math.CO`, `math.GR`, `math.SP` · **License:** `Apache-2.0` · **Path:** [`arxiv/2603.19669/README.md`](repos/formal-papers-2026/arxiv/2603.19669/README.md)
- **Signals:** `counterexample×7` · `0-extra-axioms`
- **Note headings:** (1) Non-coprime element-order product lemma (`\label{lcm_lemma}`, `POE_GROUP_WISE.tex:114-116`, `arXiv:2603.19669v1`) | (2) Exponents in order-`2^t` element count (`\label{First 2-group}`, `POE_GROUP_WISE.tex:1174-1176`, `arXiv:2603.19669v1`) | (3) Exponents in order-`2^t` component count (`\label{Forth 2-group}` and Section 6 Theorem item 3, `POE_GROUP_WISE.tex:1214-1228`, `arXiv:2603.19669v1`) | (4) Section 7 `k = 2` and general-`k` structure theorems (`POE_GROUP_WISE.tex:1582-1592, 1697-1704`, `arXiv:2603.19669v1`) | (5) Missing `- 1` in Section 8 general-`k` component count (`POE_GROUP_WISE.tex:101, 2222-2224`, `arXiv:2603.19669v1`)
- **Counterexample decls:** `Papers.arxiv_2603_19669.erratum_lcm_lemma_counterexample`, `Papers.arxiv_2603_19669.erratum_first_two_group_counterexample`, `Papers.arxiv_2603_19669.erratum_fourth_two_group_counterexample`, `Papers.arxiv_2603_19669.erratum_mixed_even_general_degree_counterexample`, `Papers.arxiv_2603_19669.erratum_odd_composite_general_count_counterexample`

### 25. `arXiv:2605.00518` — Quantum fractional revival on zero-divisor graphs over $\\mathbb{Z}_n$ (score `55`)
- **Subjects:** `math.CO` · **License:** `Apache-2.0` · **Path:** [`arxiv/2605.00518/README.md`](repos/formal-papers-2026/arxiv/2605.00518/README.md)
- **Signals:** `counterexample×7` · `0-extra-axioms`
- **Note headings:** (1) Parity requirement on $b_j$ in Case 2 of Theorem 5.8 (`proper-fr-symmetry`) | (2) Missing imaginary factor $i$ in $\beta$ in Corollary 5.9 (`proper-fr-time`) and Example 5.16 (`p-cubed`) | (3) Existential vs. universal integrality on $\Phi_{u,v}^+$ in Corollary 5.12 | (4) Standing odd-prime condition $q \neq 2$ in Theorem 5.18 (`fr-bipartite`) | (5) Projection matrix typo $S\hat{S}^T$ vs. $\hat{S}\hat{S}^T$ in Lemma 2.1(d) (`equitable_char`)
- **Counterexample decls:** `exists_properFractionalRevival_odd_b_counterexample`, `not_exists_real_cos_sin_without_I_of_properFractionalRevival`, `exists_fr_int_in_support_not_periodic_counterexample`, `isPeriodicGraph_zeroDivisorGraph_of_isBipartite_iff`, `exists_partitionChar_mul_norm_transpose_counterexample`

### 26. `arXiv:2603.27579` — A Robust Low-Rank Prior Model for Structured Cartoon-Texture Image Decomposition with Heavy-Tailed Noise (score `55`)
- **Subjects:** `cs.CV`, `math.OC` · **License:** `Apache-2.0` · **Path:** [`arxiv/2603.27579/README.md`](repos/formal-papers-2026/arxiv/2603.27579/README.md)
- **Signals:** `counterexample×6` · `0-extra-axioms`
- **Note headings:** (1) Strict inequality and domain restriction in Eq. (5) (lines 175–177) | (2) Printed second block of Eq. (16) in Algorithm 1 (line 329) | (3) Coordinatewise shrinkage/clipping vs. isotropic TV in Eq. (19) (lines 374–376) and Eq. (27) (lines 531–532) | (4) Threshold and quadratic-branch typo in the Huber proximal display after Eq. (20) (lines 386–389) | (5) Missing initial extrapolation condition $\bar{\bm{x}}^0 = \bm{x}^0$ in Algorithm 2 and Theorem 2 (lines 565, 578–587)
- **Counterexample decls:** `openBall_prox_not_attained_witness`, `printed_prel_neq_ppsml_witness`, `printed_yUpdate_not_isotropic_minimizer_witness`, `printed_proxHuber_not_minimizer_witness`, `pdhg_bar_x0_ne_x0_counterexample`

### 27. `arXiv:2603.29128` — Adaptive Delayed-Update Cyclic Algorithm for Variational Inequalities (score `55`)
- **Subjects:** `math.OC`, `cs.LG` · **License:** `Apache-2.0` · **Path:** [`arxiv/2603.29128/README.md`](repos/formal-papers-2026/arxiv/2603.29128/README.md)
- **Signals:** `counterexample×6` · `0-extra-axioms`
- **Note headings:** (1) Initial boundary constants in Theorem 4.4 (`main.tex:1084-1091, 1098, 1117, 1122`) | (2) Shifted GMVI iterate non-invariance under restricted strong monotonicity (`main.tex:1140-1145`) | (3) Repeat-loop count in Algorithm 5.1 and Lemma 5.1 (`main.tex:1176, 1206-1211, 1240`) | (4) Clerical proof typo in Claim 5.2 (`main.tex:1264, 1267`) | (5) Initial $k = 2$ excursion anchor in Theorem 5.3 (`main.tex:1282-1283, 1331, 1344-1347`)
- **Counterexample decls:** `Papers.arxiv_2603_29128.counterexample_theorem_bound_gap`, `Papers.arxiv_2603_29128.counterexample_shifted_gmvi_iterate_invariance`, `Papers.arxiv_2603_29128.counterexample_lemma_robust_init_repeat_count`, `Papers.arxiv_2603_29128.counterexample_global_convergence_initial_excursion`

### 28. `arXiv:2606.26582` — Time Structure in Infinite Extensive Games (score `55`)
- **Subjects:** `math.CO` · **License:** `Apache-2.0` · **Path:** [`arxiv/2606.26582/README.md`](repos/formal-papers-2026/arxiv/2606.26582/README.md)
- **Signals:** `counterexample×6` · `0-extra-axioms`
- **Note headings:** (1) Section 3 (`\label{sec:quotient}`, Proposition "Well-definedness", `newtreeinfinite.tex:151-164`): Antisymmetry on `SymQuot` | (2) Section 4 (`\label{sec:finite}`, Theorem "Finite corrected characterization", `newtreeinfinite.tex:173-201`) and Appendix (Theorem "Finite uniqueness", `newtreeinfinite.tex:744-751`): Strong vs. Weak Time Structures and Lifting Uniqueness | (3) Section 5.1 (Lemma "Maximal chains on the quotient", `newtreeinfinite.tex:212-224`) and Appendix (Lemmas "Existence of maximal walks" & "Unique transitive reduction", `newtreeinfinite.tex:784-852`): Nonexistence of Maximal Chains, Walks, and Transitive Reductions | (4) Section 6 Corollary ("Equivalence for practical modeling", `newtreeinfinite.tex:341-356`): Necessity of Interval-Finiteness | (5) Section 7 Example 3 ("Interior local minimum between two peaks", `newtreeinfinite.tex:488-514`): Piecewise Formula Mismatch and Degree of Interior Dip
- **Counterexample decls:** `Papers.arxiv_2606_26582.erratum1_sec3_cycleDigraph_three_not_antisymm`, `Papers.arxiv_2606_26582.erratum2a_sec4_strongTime_fails_on_twoCycle`, `Papers.arxiv_2606_26582.erratum3a_sec5_no_maximal_chain_rat`, `Papers.arxiv_2606_26582.HeightTwoDiamond`, `Papers.arxiv_2606_26582.literalTwoPeak_inconsistent`

### 29. `arXiv:2603.11218` — Pre-Lie Structures for Semisimple Lie Algebras (score `55`)
- **Subjects:** `math.RA`, `math-ph`, `math.DG`, `math.MP`, `math.RT` · **License:** `Apache-2.0` · **Path:** [`arxiv/2603.11218/README.md`](repos/formal-papers-2026/arxiv/2603.11218/README.md)
- **Signals:** `counterexample×5` · `0-extra-axioms`
- **Note headings:** (1) Sign in the Akivis–Jacobi Identity (Section 2, Eq. (4), lines 126–129) | (2) Commutative and Anticommutative Algebras (Section 2, Proposition 2.3, lines 199–212) | (3) Omitted Pre-Algebraic Compatibility in Operator Equivalences (Section 2, Proposition 2.4, lines 218–243) | (4) Swapped Structure Constants in Example 3.1 (Section 3, Example 3.1, lines 599–603) | (5) Parameter Specialization in Example 3.3 (Section 3, Example 3.3, lines 650–652)
- **Counterexample decls:** `Papers.arxiv_2603_11218.errata1_eq4_sign_counterexample`, `Papers.arxiv_2603_11218.errata2a_commutative_assoc_algebra`, `Papers.arxiv_2603_11218.errata3_prop24_without_compatibility`, `Papers.arxiv_2603_11218.errata4_ex31_swapped_constants`, `Papers.arxiv_2603_11218.errata5_ex33_not_antiflexible`

### 30. `arXiv:2607.16890` — Decoding Desarguesian spread codes beyond half minimum distance (score `55`)
- **Subjects:** `cs.IT`, `cs.DM`, `math.CO`, `math.IT` · **License:** `Apache-2.0` · **Path:** [`arxiv/2607.16890/README.md`](repos/formal-papers-2026/arxiv/2607.16890/README.md)
- **Signals:** `counterexample×5` · `0-extra-axioms`
- **Note headings:** (1) Boundary condition in Theorem 1 (`ProbabiltyAnalysis.tex`, lines 50–56) | (2) Strict positivity range in Equation (19) (`ProbabiltyAnalysis.tex`, lines 327–335) | (3) Pure-insertion recovery criterion (`Decoding.tex`, line 289) | (4) Combined ER insertion bound in Equation (11) and Table 1 (`Decoding.tex`, lines 388 and 755) | (5) Cardinality and maximizer of $\mathrm{Gr}_{\mathbb{F}_{q^k}}(i, \mathbb{F}_{q^n})$ (`Decoding.tex`, lines 571–574)
- **Counterexample decls:** `exists_counterexample_theorem_one_eta_eq_k`, `evasiveLowerBound_two_eight_four_four_one`, `exists_galoisField_2_4_pure_insertion_core_counterexample`, `er_eq11_counterexample`, `subfieldGrassmannian_max_card_counterexample`
