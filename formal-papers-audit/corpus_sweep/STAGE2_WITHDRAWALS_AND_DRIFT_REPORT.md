# Stage 2 Verified Report: Author Withdrawals & `v_form -> v_live` `.tex` Diffs (`formal-papers-2025` & `formal-papers-2026`)

**Generated At:** `2026-12-09T03:06:08Z`  
**Drifted `/abs/<id>` Audited:** 293 (186 `formal-papers-2026` + 107 `formal-papers-2025`)  
**Confirmed Withdrawn on Public `main` (`has_pdf == False`):** **4**  
**`formal-papers-2026` Refutation `.tex` Diffs:** 100 ({'HIGH_LIKELIHOOD_PATCH': 83, 'MODERATE_REVISION': 13, 'PROSE_OR_MINOR_ONLY': 4})  

---

## 1. Confirmed Author-Withdrawn Papers Still on Live `main` (4)

| Repo | arXiv ID | Refutation? | `ce_hits` | Ver. | `has_pdf` | Latest History / Withdrawal Notice |
|---|---|---:|---:|---|---:|---|
| `formal-papers-2026` | `2602.14772` | `False` | 0 | `v1->v2` | `False` | The research confirmed a foreordained result |
| `formal-papers-2026` | `2606.07153` | `True` | 2 | `v1->v2` | `False` | I need to clarify that a smaller certified upper bound does not necessarily imply a smaller actual reconstruction error. Strengthen the stab |
| `formal-papers-2026` | `2606.23727` | `True` | 2 | `v1->v4` | `False` | sum of squares(sos) results for vqpm will be combined into earlier preprint arXiv:2505.12990 . sos results for qaoa were already stated in p |
| `formal-papers-2025` | `2512.19951` | `False` | 0 | `v1->v3` | `False` | Due to the need for extensive modifications, I have decided to withdraw the current version |

---

## 2. Sole Missing-Version YAML / Missing Banner Anomaly (`2604.18533`)

- **Repo:** `formal-papers-2026`
- **YAML `arxiv_version`:** `(missing)` | **Live arXiv:** `v2` | **`README` banner:** `(missing)` | **`ce_hits`:** `3`

---

## 3. High-Likelihood Patched Refutation Targets in `formal-papers-2026` (83 / 100)

| arXiv ID | Drift | +/- Lines | Math/Thm Changed | Target Hits | Matched Targets | Title |
|---|---|---:|---:|---:|---|---|
| `2605.05944` | `v1->v2` | +1159/-819 | 706 | 28 | `cor:cvx-ns-deter`, `cor:lip-acc-deter`, `cor:smooth-acc-deter`, `def:prox-h` | Universal Adaptive Proximal Gradient Methods via Gradient Mapping |
| `2607.25049` | `v2->v3` | +578/-1249 | 171 | 25 | `cor:epsb_certificate`, `def:ctcforce`, `def:graspparam`, `def:graspqual` | FIRMGrasp: A Friction-Informed Risk Margin for Robust Grasp Synth |
| `2606.11515` | `v1->v2` | +4935/-2736 | 1738 | 18 | `cor:BlockBregmanStep`, `cor:BlockOpt`, `cor:geomsteps`, `cor:optimal_t` | Exponential Adaptive Smoothing and Importance Sampling for Optimi |
| `2601.12383` | `v1->v2` | +5718/-2842 | 1179 | 17 | `cor:BCD_boundedness`, `cor:algo-convergence`, `cor:autbd`, `lem:bounded_below_quadratic` | An efficient penalty decomposition algorithm for minimization ove |
| `2605.21020` | `v1->v2` | +462/-1106 | 232 | 15 | `eq:2ddft`, `eq:2ddft_L`, `eq:76`, `eq:milac_2DDFT` | Microwave Linear Analog Computer (MiLAC)-Aided MIMO Radar Sensing |
| `2603.24317` | `v1->v2` | +893/-764 | 451 | 13 | `3.1`, `def:BNE`, `eq:CCFPA-IID-BNE-beta`, `lem:cdfpa-algo-endpoints` | Efficient Equilibrium Computation in Symmetric First-Price Auctio |
| `2607.09222` | `v1->v2` | +978/-1188 | 574 | 12 | `lem:averaging`, `lem:construction-r-neighborhood-exact-relaxation`, `lem:decomposition_into_paths`, `lem:distribution` | Polyhedral extended formulations that approximate the Gomory clos |
| `2605.13074` | `v1->v2` | +717/-435 | 153 | 12 | `def:superbubble`, `def:superbubble-complex`, `def:superbubble-original`, `def:ultrabubble` | Computing Ultrabubbles in Linear Time by Reduction to Weak Superb |
| `2607.23155` | `v1->v3` | +683/-925 | 331 | 11 | `def:cyclemovements`, `lem:block_last`, `lem:block_notlast`, `lem:fullspinemove` | Eternal Vertex Cover Problem on Halin Graphs |
| `2605.04688` | `v1->v2` | +488/-499 | 270 | 11 | `4.1`, `eq:Jh_impl`, `eq:Map`, `eq:grad_impl` | Hamiltonian Interface Dynamics for Reduced-Order Optimization of  |
| `2606.01128` | `v1->v2` | +474/-459 | 266 | 11 | `eq:sigmal`, `lem:Bound`, `lem:Generic`, `lem:anytime` | Local MixVR: Breaking the Communication-Sample Dependence in Dist |
| `2604.24237` | `v2->v3` | +349/-333 | 154 | 10 | `cor:general-reduction`, `cor:sub-superadditive-hardness`, `cor:subadditive`, `lem:lower-bound` | Computational Complexity of the Interval Ordering Problem |
| `2610.11872` | `v1->v2` | +401/-299 | 101 | 10 | `cor:bound`, `cor:less1`, `eq:CU`, `eq:W` | Explicit upper bounds on the threshold of one-dimensional long-ra |
| `2606.22614` | `v2->v3` | +6049/-1243 | 1215 | 8 | `2.3`, `3.1`, `3.13`, `3.6` | Height functions on the $m \\times n$ Miura-ori flip graph: degre |
| `2609.16976` | `v1->v2` | +955/-1715 | 711 | 8 | `2.1`, `2.4`, `2.5`, `3.1` | Exact finite-sample inference for multi-mixed fractional Brownian |
| `2604.27548` | `v1->v2` | +109/-69 | 10 | 7 | `12`, `lem:KN`, `lem:SREedges`, `lem:SREreversed` | Smallest suffixient set maintenance in near-real-time |
| `2606.31791` | `v1->v2` | +644/-1125 | 109 | 6 | `cor:approx`, `def:adm`, `def:obs`, `lem:gate` | Context-Verified, Error-Budget-Aware Decomposition Selection for  |
| `2606.23573` | `v1->v2` | +567/-459 | 64 | 6 | `def:Types-RowTerms`, `def:alpha-equivalence`, `def:cond-convergence`, `def:cut-metric` | An Infinitary Lambda Calculus with Global Trace Condition (Extend |
| `2608.07352` | `v1->v2` | +27/-45 | 24 | 5 | `cor:sphere-alg`, `lem:dim-reduction`, `lem:random-test`, `lem:tangent-cover` | Learning Nearest-Neighbor Maps from Adaptive Queries |
| `2606.09785` | `v1->v2` | +160/-77 | 22 | 5 | `lem:bipbc_from_cont`, `lem:sssp`, `thm:LBZarankiewicz`, `thm:VCalt` | Biclique decompositions from Welzl orders |
| `2603.27302` | `v1->v2` | +505/-262 | 7 | 5 | `eq:2ndDualityCond`, `eq:dragonF-rec`, `eq:interleave-cat`, `eq:interleave-reverse` | Folding the dragon |
| `2609.06281` | `v2->v3` | +2250/-988 | 797 | 4 | `def:MainOne`, `eq:FiniteDifference`, `eq:TaylorOne`, `lem:Markov` | About the Cramér Large Deviation Property for Bell Polynomials |
| `2603.05897` | `v1->v2` | +698/-705 | 767 | 4 | `10`, `12`, `13`, `32` | A Minimax Theory of Nonparametric Regression Under Covariate Shif |
| `2604.08759` | `v1->v2` | +437/-372 | 188 | 4 | `eq:feasible_sol_dual`, `prop:R_larger_than_U`, `sec:proof_R_larger_than_U`, `sec:proof_pm3_prop` | Optimal Multi-bit Generative Watermarking Schemes Under Worst-Cas |
| `2606.27191` | `v1->v2` | +106/-78 | 122 | 4 | `1.1`, `1.2`, `2.1`, `2.2` | On the parabolic Hausdorff dimension of orthogonal projections |
| `2604.00900` | `v1->v2` | +125/-139 | 28 | 4 | `eq:indicator_approx`, `eq:indicator_approx_squared`, `prop:update`, `thm:bound` | Soft projections for robust data-driven control |
| `2604.23428` | `v2->v3` | +647/-261 | 371 | 3 | `2.1`, `2.2`, `2.7` | Associated primes of powers of closed neighborhood ideals and dia |
| `2605.08367` | `v1->v2` | +548/-158 | 208 | 3 | `3.3`, `4.1`, `5.4` | Canonical parameters on marginally trapped surfaces in the Minkow |
| `2603.19343` | `v2->v3` | +328/-84 | 62 | 3 | `2.1`, `eq:Fexpanded`, `eq:Lexpanded` | Quadratic Reduction and Classical Multiple-Index Fibonacci-Lucas  |
| `2602.17878` | `v1->v2` | +2039/-2774 | 1544 | 2 | `2.3`, `3.1` | Improved Analysis of Restarted Accelerated Gradient and Augmented |
| `2602.16406` | `v1->v2` | +2476/-1167 | 1322 | 2 | `2.1`, `3.1` | Bounds and Constructions of Codes for Ordered Composite DNA Seque |
| `2605.23362` | `v1->v2` | +907/-580 | 670 | 2 | `5.1`, `5.2` | Instance-Optimal Estimation with Multiple LLM Judges on a Budget |
| `2602.12711` | `v1->v3` | +849/-301 | 315 | 2 | `10`, `11` | Another Way to Lower the Bound for Distinct Squares |
| `2604.23104` | `v1->v2` | +689/-851 | 233 | 2 | `4.4`, `5.1` | Rank One Completion for Higher Order Tensors |
| `2603.17014` | `v2->v3` | +1106/-368 | 222 | 2 | `10`, `11` | A space-time dual-pairing summation-by-parts framework for forwar |
| `2606.14432` | `v1->v2` | +220/-284 | 178 | 2 | `3.1`, `3.3` | The Brezis-Ekeland-Nayroles principle in metric spaces: time-cont |
| `2609.24332` | `v1->v2` | +790/-598 | 156 | 2 | `2.1`, `prop:knn_preimage_consistency` | Autoencoders vs. Numerical Analysis--Informed Manifold Learning f |
| `2603.25286` | `v2->v3` | +288/-120 | 62 | 2 | `3.4`, `5.3` | Negative Avoiding Sequences |
| `2610.01818` | `v1->v2` | +120/-196 | 19 | 2 | `thm:predictive-concentration`, `thm:predictive-concentration-kl` | Markov chain Monte Carlo for predictively oriented posteriors |
| `2603.13587` | `v1->v2` | +2590/-1043 | 1252 | 1 | `2.4` | State-space models through the lens of ensemble control |
| `2610.21692` | `v1->v2` | +955/-506 | 522 | 1 | `3.3` | On the Complexity of Finding Stationary Points in Stochastic $(L_ |
| `2608.05428` | `v1->v2` | +1184/-600 | 405 | 1 | `2.1` | Characterizations of independence between order statistics and ra |
| `2608.05190` | `v1->v2` | +478/-546 | 279 | 1 | `13` | Some Generalizations of the Bridge and Torch Problem |
| `2607.04377` | `v1->v2` | +521/-415 | 251 | 1 | `1.1` | Landau-type theorems for $K$-quasiregular harmonic mappings |
| `2610.13585` | `v1->v2` | +287/-632 | 176 | 1 | `10` | How far is Kolmogorov-Loveland randomness from Martin-Löf randomn |
| `2602.19657` | `v1->v2` | +484/-236 | 154 | 1 | `2.2` | Exploration of Always $S$-Connected Temporal Graphs |
| `2602.15285` | `v1->v2` | +569/-724 | 125 | 1 | `eq:weighted-poly` | Tensor Decomposition for Non-Clifford Gate Minimization |
| `2609.23605` | `v1->v2` | +301/-289 | 85 | 1 | `eq:koz-as-ra` | Hilbert functions over the exterior algebra and f-vectors in high |
| `2610.38871` | `v1->v2` | +135/-124 | 48 | 1 | `4.1` | Connecting Base-Extension Semantics, Beth Semantics, and Ecumenic |
| `2604.04760` | `v1->v2` | +41/-45 | 32 | 1 | `lem:rigidification` | Optimal Lower Bounds for Symmetric Modular Circuits |
| `2604.21756` | `v1->v2` | +1592/-993 | 935 | 0 | -- | Maximum principle and local stability for a class of coupled nonl |
| `2604.17964` | `v1->v2` | +1292/-494 | 554 | 0 | -- | Mismatch Capacity under Stochastic Decoding |
| `2605.05860` | `v1->v2` | +1130/-373 | 436 | 0 | -- | A closer target setting approach to boundary problems with the Ru |
| `2602.14314` | `v1->v2` | +1449/-487 | 420 | 0 | -- | The construction of $q$-analogues via $_3ϕ_2$-series and $q$-diff |
| `2607.10764` | `v1->v2` | +3240/-2743 | 307 | 0 | -- | A Unified Dual Framework for Sparse-Array Near-Field Beam Focusin |
| `2607.29261` | `v2->v3` | +616/-326 | 295 | 0 | -- | A note on the lower boundary condition for Ekman flows |
| `2607.21320` | `v1->v2` | +1025/-524 | 291 | 0 | -- | Post Completeness in Conditional Logic |
| `2609.30976` | `v1->v2` | +527/-892 | 290 | 0 | -- | Geometric Dissipation Structures and the Koszul Form |
| `2606.02941` | `v1->v2` | +301/-214 | 257 | 0 | -- | On Local Finiteness of Modal K4 Algebras |
| `2610.14839` | `v1->v2` | +813/-913 | 235 | 0 | -- | Parameter-Free Adaptive Extragradient Methods for Generalized-Smo |
| `2604.19134` | `v1->v2` | +278/-545 | 222 | 0 | -- | Arc search in graphs via Szegedy walks |
| `2607.16003` | `v1->v2` | +217/-206 | 198 | 0 | -- | Accelerated Exact Recovery from Noisy Data via Averaging and Nois |
| `2605.18248` | `v1->v2` | +574/-2801 | 193 | 0 | -- | Decidability of MSO Reparameterization over Countable Chains |
| `2609.22304` | `v1->v2` | +345/-165 | 190 | 0 | -- | On series involving $\\binom{4k}{k}^{-1}$ |
| `2602.00272` | `v1->v2` | +296/-428 | 167 | 0 | -- | A Fault-Tolerant Version of Safra's Termination Detection Algorit |
| `2609.22825` | `v3->v4` | +365/-254 | 167 | 0 | -- | The $ϕ$-conjugation of quaternionic matrices and generalized Auto |
| `2604.23760` | `v1->v2` | +448/-372 | 165 | 0 | -- | Regret-Optimal Control for Finite-State Systems |
| `2609.06428` | `v1->v2` | +434/-406 | 157 | 0 | -- | A two-categorical Snake Lemma |
| `2604.19688` | `v1->v2` | +487/-162 | 141 | 0 | -- | Quantum Eigenvalue Transformations for Arbitrary Matrices |
| `2603.25642` | `v1->v2` | +457/-468 | 132 | 0 | -- | Advances in Exact and Approximate Group Closeness Centrality Maxi |
| `2603.17058` | `v1->v2` | +203/-1131 | 122 | 0 | -- | Asymmetric Nash Seeking via Best Response Maps: Global Linear Con |
| `2603.04994` | `v1->v2` | +413/-245 | 109 | 0 | -- | Stochastic Optimal Feedforward-Feedback Control for Partially Obs |
| `2609.03049` | `v2->v3` | +158/-136 | 89 | 0 | -- | Power sums of critical points of gap polynomials for symmetric an |
| `2604.12410` | `v3->v4` | +182/-171 | 84 | 0 | -- | Notes on some inequalities, resulting uncertainty relations and c |
| `2604.13297` | `v1->v2` | +285/-166 | 68 | 0 | -- | Structure- and Stability-Preserving Learning of Port-Hamiltonian  |
| `2602.11035` | `v1->v2` | +127/-110 | 66 | 0 | -- | Towards Term-based Verification of Diagrammatic Equivalence |
| `2608.06335` | `v2->v3` | +48/-119 | 62 | 0 | -- | On number of cyclic $n$-roots and disjointness of Fourier support |
| `2604.18533` | `(unspecified)->v2` | +77/-76 | 46 | 0 | -- | Hamiltonian dynamics from pure dissipation |
| `2603.25219` | `v1->v2` | +154/-125 | 45 | 0 | -- | The 27-qubit Counterexample to the LU-LC Conjecture is Minimal |
| `2603.16527` | `v1->v7` | +134/-39 | 44 | 0 | -- | Logarithmic-depth quantum state preparation of polynomials |
| `2605.09738` | `v2->v3` | +100/-37 | 44 | 0 | -- | Lacunary recurrences and 2-adic properties of Eisenstein series |
| `2603.14933` | `v1->v2` | +146/-23 | 40 | 0 | -- | From Herbrand schemes to functional interpretation |
| `2605.10437` | `v1->v2` | +233/-38 | 40 | 0 | -- | Separation Logic for Verifying Physical Collisions of CNC Program |
