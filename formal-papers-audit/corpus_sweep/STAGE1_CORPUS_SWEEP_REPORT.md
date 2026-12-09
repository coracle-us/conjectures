# Stage 1 Corpus Sweep: Provenance, Withdrawals & Version Drift (`formal-papers-2025` & `formal-papers-2026`)

**Swept At:** `2026-12-09T02:51:11Z`  
**`formal-papers-2026` live `main`:** `d4a7bca5639b1831d6a30dcec0a37887422ae2ab` (2026-12-09 00:30:19 +0000)  
**`formal-papers-2025` live `main`:** `6ef2753ce1aa0af97ab518e696ca3cd9f6a75421` (2026-12-07 19:01:38 +0000)  

---

## 1. Aggregate Summary by Repository

| Metric | `formal-papers-2026` | `formal-papers-2025` | Combined |
|---|---:|---:|---:|
| Total `arxiv/*` entries on live `main` | 4,897 | 4,253 | 9,150 |
| Refutation / counterexample repos (`has_refuted_section` or `ce_hits > 0`) | 2,635 | 3,073 | 5,708 |
| Confirmed author-withdrawn papers on live `main` | 0 | 0 | 0 |
| Confirmed withdrawn refutation repos | 0 | 0 | 0 |
| All entries with `live_version > formalized_version` | 186 | 107 | 293 |
| Refutation repos with `live_version > formalized_version` | 102 | 74 | 176 |
| Unflagged non-withdrawn refutation drift (Stage 2 `.tex` diff targets) | 102 | 74 | 176 |
| YAML missing `arxiv_version` | 1 | 0 | 1 |
| YAML impossible `yaml_version > live_version` | 0 | 0 | 0 |
| YAML `sources[].id` base-ID mismatch | 0 | 0 | 0 |

---

## 2. Confirmed Author-Withdrawn Papers Still on Public `main` (0)

*No confirmed author-withdrawn papers found.*

---

## 3. Hard YAML Provenance Anomalies (`yaml_version > live_version` or ID mismatch: 0)

*None detected.*

---

## 4. Refutation Repos with Live arXiv Version Drift (176 total; Stage 2 `.tex` Diff Shortlist)

| Repo | arXiv ID | Drift | `has_v1_scope_notice` | Withdrawn? | Cat | Title |
|---|---|---|---:|---:|---|---|
| `formal-papers-2026` | `2601.12383` | `v1->v2` | `False` | `False` | `math.OC` | An efficient penalty decomposition algorithm for minimization over sparse symmet |
| `formal-papers-2026` | `2601.17030` | `v4->v5` | `False` | `False` | `math.DS` | The Hydra Map and Numen Formalisms for Collatz-Type Problems |
| `formal-papers-2026` | `2601.22187` | `v2->v3` | `False` | `False` | `math.GM` | A root finding method with arbitrary order of convergence |
| `formal-papers-2026` | `2602.00272` | `v1->v2` | `False` | `False` | `cs.DC` | A Fault-Tolerant Version of Safra's Termination Detection Algorithm |
| `formal-papers-2026` | `2602.02245` | `v1->v2` | `False` | `False` | `quant-ph` | Sampling two-dimensional isometric tensor network states |
| `formal-papers-2026` | `2602.11035` | `v1->v2` | `False` | `False` | `cs.LO` | Towards Term-based Verification of Diagrammatic Equivalence |
| `formal-papers-2026` | `2602.12711` | `v1->v3` | `False` | `False` | `cs.DM` | Another Way to Lower the Bound for Distinct Squares |
| `formal-papers-2026` | `2602.14314` | `v1->v2` | `False` | `False` | `math.CO` | The construction of $q$-analogues via $_3ϕ_2$-series and $q$-difference equation |
| `formal-papers-2026` | `2602.15285` | `v1->v2` | `False` | `False` | `quant-ph` | Tensor Decomposition for Non-Clifford Gate Minimization |
| `formal-papers-2026` | `2602.16406` | `v1->v2` | `False` | `False` | `cs.IT` | Bounds and Constructions of Codes for Ordered Composite DNA Sequences |
| `formal-papers-2026` | `2602.17878` | `v1->v2` | `False` | `False` | `math.OC` | Improved Analysis of Restarted Accelerated Gradient and Augmented Lagrangian Met |
| `formal-papers-2026` | `2602.19657` | `v1->v2` | `False` | `False` | `cs.DS` | Exploration of Always $S$-Connected Temporal Graphs |
| `formal-papers-2026` | `2603.04994` | `v1->v2` | `False` | `False` | `math.OC` | Stochastic Optimal Feedforward-Feedback Control for Partially Observable Sensori |
| `formal-papers-2026` | `2603.05897` | `v1->v2` | `False` | `False` | `math.ST` | A Minimax Theory of Nonparametric Regression Under Covariate Shift |
| `formal-papers-2026` | `2603.13587` | `v1->v2` | `False` | `False` | `math.OC` | State-space models through the lens of ensemble control |
| `formal-papers-2026` | `2603.14933` | `v1->v2` | `False` | `False` | `cs.LO` | From Herbrand schemes to functional interpretation |
| `formal-papers-2026` | `2603.16375` | `v1->v3` | `False` | `False` | `cs.LO` | Monoidal categories graded by partial commutative monoids |
| `formal-papers-2026` | `2603.16527` | `v1->v7` | `False` | `False` | `quant-ph` | Logarithmic-depth quantum state preparation of polynomials |
| `formal-papers-2026` | `2603.17014` | `v2->v3` | `False` | `False` | `math.NA` | A space-time dual-pairing summation-by-parts framework for forward and adjoint w |
| `formal-papers-2026` | `2603.17058` | `v1->v2` | `False` | `False` | `cs.GT` | Asymmetric Nash Seeking via Best Response Maps: Global Linear Convergence and Ro |
| `formal-papers-2026` | `2603.19343` | `v2->v3` | `False` | `False` | `math.CO` | Quadratic Reduction and Classical Multiple-Index Fibonacci-Lucas Identities |
| `formal-papers-2026` | `2603.24317` | `v1->v2` | `False` | `False` | `cs.GT` | Efficient Equilibrium Computation in Symmetric First-Price Auctions |
| `formal-papers-2026` | `2603.25219` | `v1->v2` | `False` | `False` | `quant-ph` | The 27-qubit Counterexample to the LU-LC Conjecture is Minimal |
| `formal-papers-2026` | `2603.25286` | `v2->v3` | `False` | `False` | `math.CO` | Negative Avoiding Sequences |
| `formal-papers-2026` | `2603.25337` | `v1->v2` | `False` | `False` | `cs.PL` | On Representability of Multiple-Valued Functions by Linear Lambda Terms Typed wi |
| `formal-papers-2026` | `2603.25642` | `v1->v2` | `False` | `False` | `cs.DS` | Advances in Exact and Approximate Group Closeness Centrality Maximization |
| `formal-papers-2026` | `2603.27302` | `v1->v2` | `False` | `False` | `cs.PL` | Folding the dragon |
| `formal-papers-2026` | `2603.27972` | `v1->v2` | `False` | `False` | `math.OC` | A Framework for Exploring Social Interactions in Multiagent Decision-Making for  |
| `formal-papers-2026` | `2604.00900` | `v1->v2` | `False` | `False` | `eess.SY` | Soft projections for robust data-driven control |
| `formal-papers-2026` | `2604.04760` | `v1->v2` | `False` | `False` | `cs.CC` | Optimal Lower Bounds for Symmetric Modular Circuits |
| `formal-papers-2026` | `2604.08759` | `v1->v2` | `False` | `False` | `cs.IT` | Optimal Multi-bit Generative Watermarking Schemes Under Worst-Case False-Alarm C |
| `formal-papers-2026` | `2604.12410` | `v3->v4` | `False` | `False` | `quant-ph` | Notes on some inequalities, resulting uncertainty relations and correlations |
| `formal-papers-2026` | `2604.13297` | `v1->v2` | `False` | `False` | `eess.SY` | Structure- and Stability-Preserving Learning of Port-Hamiltonian Systems |
| `formal-papers-2026` | `2604.17964` | `v1->v2` | `False` | `False` | `cs.IT` | Mismatch Capacity under Stochastic Decoding |
| `formal-papers-2026` | `2604.18533` | `unspecified(v?)->v2` | `False` | `False` | `quant-ph` | Hamiltonian dynamics from pure dissipation |
| `formal-papers-2026` | `2604.19134` | `v1->v2` | `False` | `False` | `quant-ph` | Arc search in graphs via Szegedy walks |
| `formal-papers-2026` | `2604.19688` | `v1->v2` | `False` | `False` | `quant-ph` | Quantum Eigenvalue Transformations for Arbitrary Matrices |
| `formal-papers-2026` | `2604.21756` | `v1->v2` | `False` | `False` | `math.AP` | Maximum principle and local stability for a class of coupled nonlinear thermo--r |
| `formal-papers-2026` | `2604.21922` | `v1->v2` | `False` | `False` | `cs.DS` | Characterizing Streaming Decidability of CSPs via Non-Redundancy |
| `formal-papers-2026` | `2604.23104` | `v1->v2` | `False` | `False` | `math.NA` | Rank One Completion for Higher Order Tensors |
| `formal-papers-2026` | `2604.23428` | `v2->v3` | `False` | `False` | `math.AC` | Associated primes of powers of closed neighborhood ideals and diameters of graph |
| `formal-papers-2026` | `2604.23760` | `v1->v2` | `False` | `False` | `math.OC` | Regret-Optimal Control for Finite-State Systems |
| `formal-papers-2026` | `2604.24237` | `v2->v3` | `False` | `False` | `cs.DS` | Computational Complexity of the Interval Ordering Problem |
| `formal-papers-2026` | `2604.27548` | `v1->v2` | `False` | `False` | `cs.DS` | Smallest suffixient set maintenance in near-real-time |
| `formal-papers-2026` | `2605.04688` | `v1->v2` | `False` | `False` | `math.NA` | Hamiltonian Interface Dynamics for Reduced-Order Optimization of Incompressible  |
| `formal-papers-2026` | `2605.05860` | `v1->v2` | `False` | `False` | `math.OC` | A closer target setting approach to boundary problems with the Russell graph mea |
| `formal-papers-2026` | `2605.05944` | `v1->v2` | `False` | `False` | `math.OC` | Universal Adaptive Proximal Gradient Methods via Gradient Mapping Accumulation |
| `formal-papers-2026` | `2605.08367` | `v1->v2` | `False` | `False` | `math.DG` | Canonical parameters on marginally trapped surfaces in the Minkowski 4-space |
| `formal-papers-2026` | `2605.09738` | `v2->v3` | `False` | `False` | `math.NT` | Lacunary recurrences and 2-adic properties of Eisenstein series |
| `formal-papers-2026` | `2605.10437` | `v1->v2` | `False` | `False` | `cs.LO` | Separation Logic for Verifying Physical Collisions of CNC Programs |
| `formal-papers-2026` | `2605.13074` | `v1->v2` | `False` | `False` | `cs.DS` | Computing Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the D |
| `formal-papers-2026` | `2605.18248` | `v1->v2` | `False` | `False` | `cs.LO` | Decidability of MSO Reparameterization over Countable Chains |
| `formal-papers-2026` | `2605.21020` | `v1->v2` | `False` | `False` | `eess.SP` | Microwave Linear Analog Computer (MiLAC)-Aided MIMO Radar Sensing: Transmit Beam |
| `formal-papers-2026` | `2605.23362` | `v1->v2` | `False` | `False` | `cs.LG` | Instance-Optimal Estimation with Multiple LLM Judges on a Budget |
| `formal-papers-2026` | `2605.28333` | `v1->v2` | `False` | `False` | `cs.DS` | High-Quality Multi-Constraint Hypergraph Partitioning via Greedy Rebalancing |
| `formal-papers-2026` | `2606.01128` | `v1->v2` | `False` | `False` | `cs.LG` | Local MixVR: Breaking the Communication-Sample Dependence in Distributed Learnin |
| `formal-papers-2026` | `2606.02941` | `v1->v2` | `False` | `False` | `math.LO` | On Local Finiteness of Modal K4 Algebras |
| `formal-papers-2026` | `2606.07153` | `v1->v2` | `False` | `False` | `math.NA` | No-Harm Physics-Informed Inverse Learning with Residual-Calibrated Uncertainty |
| `formal-papers-2026` | `2606.09302` | `v2->v3` | `False` | `False` | `math.OC` | Inverse Problems for Costs and Controls in LQG MFGs via Mean Field Trajectories |
| `formal-papers-2026` | `2606.09785` | `v1->v2` | `False` | `False` | `math.CO` | Biclique decompositions from Welzl orders |
| `formal-papers-2026` | `2606.11515` | `v1->v2` | `False` | `False` | `math.OC` | Exponential Adaptive Smoothing and Importance Sampling for Optimization of the C |
| `formal-papers-2026` | `2606.14432` | `v1->v2` | `False` | `False` | `math.MG` | The Brezis-Ekeland-Nayroles principle in metric spaces: time-continuous setting |
| `formal-papers-2026` | `2606.22614` | `v2->v3` | `False` | `False` | `math.CO` | Height functions on the $m \\times n$ Miura-ori flip graph: degree sequence and  |
| `formal-papers-2026` | `2606.23573` | `v1->v2` | `False` | `False` | `cs.LO` | An Infinitary Lambda Calculus with Global Trace Condition (Extended Abstract) |
| `formal-papers-2026` | `2606.23727` | `v1->v4` | `False` | `False` | `quant-ph` | Pauli-Z Moment Matrices in the Variational Quantum Power Method: Goemans-William |
| `formal-papers-2026` | `2606.27041` | `v1->v2` | `False` | `False` | `cs.LO` | Formalizing a Many-Sorted Hybrid Polyadic Modal Logic in Lean |
| `formal-papers-2026` | `2606.27191` | `v1->v2` | `False` | `False` | `math.CA` | On the parabolic Hausdorff dimension of orthogonal projections |
| `formal-papers-2026` | `2606.28234` | `v1->v2` | `False` | `False` | `quant-ph` | Noise-Directed Adaptive Remapping for Integer Optimization: from qubits to (enco |
| `formal-papers-2026` | `2606.31791` | `v1->v2` | `False` | `False` | `quant-ph` | Context-Verified, Error-Budget-Aware Decomposition Selection for Toffoli Network |
| `formal-papers-2026` | `2607.04377` | `v1->v2` | `False` | `False` | `math.CV` | Landau-type theorems for $K$-quasiregular harmonic mappings |
| `formal-papers-2026` | `2607.07439` | `v3->v4` | `False` | `False` | `cs.DS` | On the Assadi Liu Tarjan Auction Algorithm for Bipartite Matching: Simplificatio |
| `formal-papers-2026` | `2607.09222` | `v1->v2` | `False` | `False` | `math.OC` | Polyhedral extended formulations that approximate the Gomory closure for packing |
| `formal-papers-2026` | `2607.10764` | `v1->v2` | `False` | `False` | `cs.IT` | A Unified Dual Framework for Sparse-Array Near-Field Beam Focusing With Spatial  |
| `formal-papers-2026` | `2607.16003` | `v1->v2` | `False` | `False` | `math.NA` | Accelerated Exact Recovery from Noisy Data via Averaging and Noise-Aware Adaptiv |
| `formal-papers-2026` | `2607.21320` | `v1->v2` | `False` | `False` | `math.LO` | Post Completeness in Conditional Logic |
| `formal-papers-2026` | `2607.22764` | `v1->v2` | `False` | `False` | `cs.DS` | A Comparison of Two Dynamic k-d Trees |
| `formal-papers-2026` | `2607.23155` | `v1->v3` | `False` | `False` | `cs.DM` | Eternal Vertex Cover Problem on Halin Graphs |
| `formal-papers-2026` | `2607.25049` | `v2->v3` | `False` | `False` | `cs.RO` | FIRMGrasp: A Friction-Informed Risk Margin for Robust Grasp Synthesis |
| `formal-papers-2026` | `2607.29261` | `v2->v3` | `False` | `False` | `physics.flu-dyn` | A note on the lower boundary condition for Ekman flows |
| `formal-papers-2026` | `2608.05190` | `v1->v2` | `False` | `False` | `math.GM` | Some Generalizations of the Bridge and Torch Problem |
| `formal-papers-2026` | `2608.05428` | `v1->v2` | `False` | `False` | `math.ST` | Characterizations of independence between order statistics and rank indicators |
| `formal-papers-2026` | `2608.06335` | `v2->v3` | `False` | `False` | `math.CA` | On number of cyclic $n$-roots and disjointness of Fourier supports |
| `formal-papers-2026` | `2608.07352` | `v1->v2` | `False` | `False` | `cs.DS` | Learning Nearest-Neighbor Maps from Adaptive Queries |
| `formal-papers-2026` | `2608.13374` | `v1->v2` | `False` | `False` | `math.PR` | Nearly sharp comparison results for sliced and max-sliced Wasserstein distances |
| `formal-papers-2026` | `2608.17664` | `v1->v2` | `False` | `False` | `math.NA` | On Robust Alpha-Damping Viscous Scheme |
| `formal-papers-2026` | `2609.03049` | `v2->v3` | `False` | `False` | `math.AC` | Power sums of critical points of gap polynomials for symmetric and pseudo-symmet |
| `formal-papers-2026` | `2609.06281` | `v2->v3` | `False` | `False` | `math.CO` | About the Cramér Large Deviation Property for Bell Polynomials |
| `formal-papers-2026` | `2609.06428` | `v1->v2` | `False` | `False` | `math.CT` | A two-categorical Snake Lemma |
| `formal-papers-2026` | `2609.16976` | `v1->v2` | `False` | `False` | `math.ST` | Exact finite-sample inference for multi-mixed fractional Brownian motion with dr |
| `formal-papers-2026` | `2609.22304` | `v1->v2` | `False` | `False` | `math.GM` | On series involving $\\binom{4k}{k}^{-1}$ |
| `formal-papers-2026` | `2609.22825` | `v3->v4` | `False` | `False` | `math.RA` | The $ϕ$-conjugation of quaternionic matrices and generalized Autonne-Takagi fact |
| `formal-papers-2026` | `2609.23605` | `v1->v2` | `False` | `False` | `math.CO` | Hilbert functions over the exterior algebra and f-vectors in higher rank I: Amat |
| `formal-papers-2026` | `2609.24332` | `v1->v2` | `False` | `False` | `math.NA` | Autoencoders vs. Numerical Analysis--Informed Manifold Learning for Navier--Stok |
| `formal-papers-2026` | `2609.30976` | `v1->v2` | `False` | `False` | `math.DG` | Geometric Dissipation Structures and the Koszul Form |
| `formal-papers-2026` | `2609.34620` | `v1->v2` | `False` | `False` | `math.NA` | Spectral analysis of a class of IRK stage preconditioners for linear wave equati |
| `formal-papers-2026` | `2610.01818` | `v1->v2` | `False` | `False` | `stat.ME` | Markov chain Monte Carlo for predictively oriented posteriors |
| `formal-papers-2026` | `2610.11872` | `v1->v2` | `False` | `False` | `math.PR` | Explicit upper bounds on the threshold of one-dimensional long-range percolation |
| `formal-papers-2026` | `2610.13585` | `v1->v2` | `False` | `False` | `cs.CC` | How far is Kolmogorov-Loveland randomness from Martin-Löf randomness? |
| `formal-papers-2026` | `2610.14839` | `v1->v2` | `False` | `False` | `math.OC` | Parameter-Free Adaptive Extragradient Methods for Generalized-Smooth Variational |
| `formal-papers-2026` | `2610.21692` | `v1->v2` | `False` | `False` | `math.OC` | On the Complexity of Finding Stationary Points in Stochastic $(L_0, L_1)$-Smooth |
| `formal-papers-2026` | `2610.38871` | `v1->v2` | `False` | `False` | `cs.LO` | Connecting Base-Extension Semantics, Beth Semantics, and Ecumenical Logic |
| `formal-papers-2026` | `2610.39313` | `v1->v2` | `False` | `False` | `math.OC` | An Alternative Settlement Rule for State-of-Charge-Limited Resources in Electric |
| `formal-papers-2025` | `2501.09208` | `v2->v3` | `False` | `False` | `math.CO` | Refined enumeration of two-rowed set-valued standard tableaux via two-coloured M |
| `formal-papers-2025` | `2501.13114` | `v3->v4` | `False` | `False` | `math.LO` | Continuous Algebra: Algebraic Semantics for Continuous Propositional Logic |
| `formal-papers-2025` | `2501.14660` | `v1->v2` | `False` | `False` | `math-ph` | Mean-field limit from general mixtures of experts to quantum neural networks |
| `formal-papers-2025` | `2501.17576` | `v1->v3` | `False` | `False` | `cs.LO` | Model-checking real-time systems: revisiting the alternating automaton route |
| `formal-papers-2025` | `2502.01827` | `v1->v2` | `False` | `False` | `cs.IT` | Relatively-Secure LLM-Based Steganography via Constrained Markov Decision Proces |
| `formal-papers-2025` | `2502.05180` | `v4->v5` | `False` | `False` | `math.OC` | Proof of Soland's conjecture on the efficient solutions to a multicriteria optim |
| `formal-papers-2025` | `2502.06520` | `v2->v3` | `False` | `False` | `math.CO` | Cancellation of a critical pair in discrete Morse theory and its effect on (co)b |
| `formal-papers-2025` | `2502.12754` | `v1->v2` | `False` | `False` | `math.DS` | Density of shapes of periodic tori in the cubic case |
| `formal-papers-2025` | `2502.12939` | `v1->v3` | `False` | `False` | `cs.LO` | Logic and Computation through the Lens of Semirings |
| `formal-papers-2025` | `2502.13889` | `v1->v4` | `False` | `False` | `quant-ph` | On the Addressability Problem on CSS Codes |
| `formal-papers-2025` | `2503.02566` | `v1->v2` | `False` | `False` | `cs.DM` | Hierarchy of Hub Covering Problems |
| `formal-papers-2025` | `2503.04101` | `v2->v3` | `False` | `False` | `quant-ph` | Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones |
| `formal-papers-2025` | `2503.16089` | `v2->v3` | `False` | `False` | `cs.CC` | Query-Efficient Fixpoints of $\\ell_p$-Contractions |
| `formal-papers-2025` | `2504.01733` | `v2->v5` | `False` | `False` | `cs.AI` | Epistemic Skills: Reasoning about Knowledge and Oblivion |
| `formal-papers-2025` | `2504.06287` | `v2->v3` | `False` | `False` | `q-fin.RM` | Jointly Exchangeable Collective Risk Models: Interaction, Structure, and Limit T |
| `formal-papers-2025` | `2504.08109` | `v1->v2` | `False` | `False` | `math.LO` | Twist-structures isomorphic to modal Nelson lattices |
| `formal-papers-2025` | `2504.17327` | `v1->v2` | `False` | `False` | `cs.DS` | Simpler Universally Optimal Dijkstra |
| `formal-papers-2025` | `2504.17861` | `v1->v2` | `False` | `False` | `math.NA` | Efficient iterative techniques for solving tensor problems with the T-product |
| `formal-papers-2025` | `2504.19470` | `v2->v3` | `False` | `False` | `quant-ph` | Non-Standard Oracles for Bounded-Error Complexity Classes |
| `formal-papers-2025` | `2504.20978` | `v2->v3` | `False` | `False` | `math.CO` | Coloring graphs as complete graph invariants |
| `formal-papers-2025` | `2505.00701` | `v1->v3` | `False` | `False` | `quant-ph` | A log-depth in-place quantum Fourier transform that rarely needs ancillas |
| `formal-papers-2025` | `2505.00922` | `v2->v4` | `False` | `False` | `cs.DS` | Cluster deletion in cographs, permutation graphs, and graphs with bounded clique |
| `formal-papers-2025` | `2505.00940` | `v3->v4` | `False` | `False` | `cs.LG` | StablePCA: Distributionally Robust Learning of Shared Representations from Multi |
| `formal-papers-2025` | `2505.04013` | `v1->v2` | `False` | `False` | `cs.LO` | SAT-Solving the Poset Cover Problem |
| `formal-papers-2025` | `2505.04048` | `v1->v2` | `False` | `False` | `cs.DS` | The Kinetic Hourglass Data Structure for Computing the Bottleneck Distance of Dy |
| `formal-papers-2025` | `2505.08018` | `v2->v3` | `False` | `False` | `math.CO` | The polytope of all $q$-rank functions |
| `formal-papers-2025` | `2505.08959` | `v1->v2` | `False` | `False` | `math.AP` | Monotonicity of the Laplace Transform for dissipative systems: Magnetic Inductio |
| `formal-papers-2025` | `2505.09353` | `v2->v5` | `False` | `False` | `cs.FL` | Deterministic Suffix-reading Automata |
| `formal-papers-2025` | `2505.09584` | `v1->v3` | `False` | `False` | `math.CO` | Tropical Fermat-Weber Points over Spaces of $M$-Ultrametrics |
| `formal-papers-2025` | `2505.10246` | `v2->v4` | `False` | `False` | `cs.SC` | An Algorithm for Computing the Leading Monomials of a Minimal Groebner Basis of  |
| `formal-papers-2025` | `2505.11203` | `v1->v3` | `False` | `False` | `math.AG` | Homotopy properties of regular mappings into real retract rational varieties |
| `formal-papers-2025` | `2505.17623` | `v1->v2` | `False` | `False` | `cs.CR` | \\texttt{Range-Arithmetic}: Verifiable Deep Learning Inference on an Untrusted P |
| `formal-papers-2025` | `2505.17969` | `v1->v2` | `False` | `False` | `math.NA` | A new class of finite difference methods: The zigzag schemes |
| `formal-papers-2025` | `2505.21774` | `v1->v2` | `False` | `False` | `math.PR` | The friendship paradox for trees |
| `formal-papers-2025` | `2505.23541` | `v1->v2` | `False` | `False` | `math.ST` | Upper and lower bounds for local Lipschitz stability of Bayesian posteriors |
| `formal-papers-2025` | `2506.08225` | `v1->v2` | `False` | `False` | `cs.DS` | Testing Suffixient Sets |
| `formal-papers-2025` | `2506.12271` | `v1->v2` | `False` | `False` | `math.CO` | Oriented hypergraphs and generalizing the Harary-Sachs theorem to integer matric |
| `formal-papers-2025` | `2506.12921` | `v1->v2` | `False` | `False` | `cs.DM` | Shortest Paths in a Weighted Simplicial Complex |
| `formal-papers-2025` | `2506.15636` | `v1->v2` | `False` | `False` | `quant-ph` | Quantum Error Correction Exploiting Degeneracy to Approach the Hashing Bound |
| `formal-papers-2025` | `2506.20188` | `v1->v2` | `False` | `False` | `math.NA` | DefElement: an encyclopedia of finite element definitions |
| `formal-papers-2025` | `2506.21415` | `v2->v3` | `False` | `False` | `math-ph` | Hamiltonian formulation of the quasineutral Vlasov-Poisson system |
| `formal-papers-2025` | `2506.22269` | `v1->v3` | `False` | `False` | `math.CO` | Density of Traceable Graphs |
| `formal-papers-2025` | `2507.12581` | `v2->v3` | `False` | `False` | `stat.ME` | Cross-World Assumption and Refining Prediction Intervals for Individual Treatmen |
| `formal-papers-2025` | `2507.22528` | `v2->v3` | `False` | `False` | `math.CO` | Supersymmetric Schur polynomials have saturated Newton polytopes |
| `formal-papers-2025` | `2508.00371` | `v1->v2` | `False` | `False` | `math.DG` | A Riemannian viewpoint on the Amari-Cencov $α$-connections and Proudman-Johnson  |
| `formal-papers-2025` | `2508.05469` | `v4->v5` | `False` | `False` | `cs.LG` | Let's Measure Information Step-by-Step: AI-Based Evaluation Beyond Vibes |
| `formal-papers-2025` | `2508.06343` | `v1->v2` | `False` | `False` | `cs.DM` | On Approximate MMS Allocations on Restricted Graph Classes |
| `formal-papers-2025` | `2508.08381` | `v1->v3` | `False` | `False` | `cs.DS` | Competitive Online Transportation Simplified |
| `formal-papers-2025` | `2508.19965` | `v2->v3` | `False` | `False` | `math.NA` | High-order nonuniform time-stepping and MBP-preserving linear schemes for the ti |
| `formal-papers-2025` | `2509.02963` | `v2->v3` | `False` | `False` | `math.CO` | Combinatorics behind discriminants of polynomial systems |
| `formal-papers-2025` | `2509.05009` | `v3->v4` | `False` | `False` | `cs.CC` | Computing the Elementary Symmetric Polynomials in Positive Characteristics |
| `formal-papers-2025` | `2509.06360` | `v1->v5` | `False` | `False` | `quant-ph` | Subspace Variational Quantum Simulation: Fidelity Lower Bounds as Measures of Tr |
| `formal-papers-2025` | `2509.15074` | `v1->v2` | `False` | `False` | `cs.FL` | Weighted Automata for Exact Inference in Discrete Probabilistic Programs |
| `formal-papers-2025` | `2509.26426` | `v1->v2` | `False` | `False` | `cs.DS` | A Linear-Time 1.5-Approximation for Broadcasting in k-Cycle Graphs |
| `formal-papers-2025` | `2509.26493` | `v1->v2` | `False` | `False` | `math.CO` | A Generalisation of Sperner's Theorem Using Weighted Chains |
| `formal-papers-2025` | `2510.02399` | `v1->v2` | `False` | `False` | `quant-ph` | Simple Quantum Algorithm for Approximate $k$-Mismatch Problem |
| `formal-papers-2025` | `2510.12244` | `v5->v6` | `False` | `False` | `math.OC` | Bilateral facial reduction: qualification-free subdifferential calculus and exac |
| `formal-papers-2025` | `2510.14764` | `v1->v2` | `False` | `False` | `math-ph` | Quantum Knizhnik-Zamolodchikov Equations and Integrability of Quantum Field Theo |
| `formal-papers-2025` | `2510.16420` | `v1->v4` | `False` | `False` | `quant-ph` | Exact Quantum Circuit Optimization is co-NQP-hard |
| `formal-papers-2025` | `2510.18584` | `v1->v2` | `False` | `False` | `cs.DM` | Weighted Treedepth is NP-complete on Graphs of Bounded Degree |
| `formal-papers-2025` | `2510.20288` | `v1->v5` | `False` | `False` | `cs.DS` | Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond Metric  |
| `formal-papers-2025` | `2510.25569` | `v1->v2` | `False` | `False` | `cs.LG` | A Framework for Bounding Deterministic Risk with PAC-Bayes: Applications to Majo |
| `formal-papers-2025` | `2511.01754` | `v2->v3` | `False` | `False` | `cs.LO` | Access Hoare Logic |
| `formal-papers-2025` | `2511.03030` | `v3->v4` | `False` | `False` | `math.HO` | Carl Størmer and his Numbers |
| `formal-papers-2025` | `2511.07711` | `v3->v4` | `False` | `False` | `math.OC` | Geometric Conditions for Lossless Convexification in Linear Optimal Control with |
| `formal-papers-2025` | `2511.09461` | `v1->v2` | `False` | `False` | `quant-ph` | Shorter width truncated Taylor series for Hamiltonian dynamics simulations |
| `formal-papers-2025` | `2511.12854` | `v1->v3` | `False` | `False` | `cs.DS` | Indirect Coflow Scheduling |
| `formal-papers-2025` | `2511.14127` | `v1->v2` | `False` | `False` | `cs.CC` | Symmetric Distributions from Shallow Circuits |
| `formal-papers-2025` | `2511.18226` | `v1->v2` | `False` | `False` | `cs.CR` | Utilizing Circulant Structure to Optimize the Implementations of Linear Layers |
| `formal-papers-2025` | `2512.02822` | `v1->v2` | `False` | `False` | `cs.CR` | Decryption Through Polynomial Ambiguity: Noise-Enhanced High-Memory Convolutiona |
| `formal-papers-2025` | `2512.05526` | `v1->v2` | `False` | `False` | `cs.LG` | Credal and Interval Deep Evidential Classifications |
| `formal-papers-2025` | `2512.08554` | `v1->v4` | `False` | `False` | `cs.DM` | Extended formulations for induced tree and path polytopes of chordal graphs |
| `formal-papers-2025` | `2512.13519` | `v2->v3` | `False` | `False` | `math.GT` | Récurrence ou non minimalité des adhérences des d'orbites irréguliéres du flot h |
| `formal-papers-2025` | `2512.15383` | `v1->v2` | `False` | `False` | `stat.ME` | Interpretable Multivariate Conformal Prediction with Fast Transductive Standardi |
