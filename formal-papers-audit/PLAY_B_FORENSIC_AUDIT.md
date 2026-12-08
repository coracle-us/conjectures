# Play B Forensic Audit: Blind Evaluation of Formalized Paper Refutations (`formal-papers-2026`)

## 1. Executive Summary & Precision Estimates

All **12/12** preregistered papers from [`PREREGISTERED_COHORT.json`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/PREREGISTERED_COHORT.json) were blindly adjudicated under strict firewall separation:
1. `@tex-extractor` extracted verbatim definitions, standing assumptions, algorithms, and theorem statements directly from raw arXiv LaTeX sources (`sources/<id>/`) into `play_b/specs/<id>.md` (all 12/12 `TEX_AVAILABLE`, 0 `PDF_ONLY`).
2. `@lean-extractor` extracted exact Lean 4 definitions, negated/refuted theorem signatures, concrete counterexample witnesses, and `status.axioms` from `repos/formal-papers-2026/arxiv/<id>/` (`formalization.yaml` + `.lean` files only, never `README.md`) into `play_b/lean/<id>.md`. All 12/12 use only standard axioms `["propext", "Classical.choice", "Quot.sound"]` with `sorry_count = 0` and `sorry_in_definitions = 0`.
3. `@referee` performed blind semantic diffs (`play_b/specs/<id>.md` vs. `play_b/lean/<id>.md`) prior to consulting any `README.md`, and wrote and executed **12 zero-code-reuse exact Python/C verifiers** (`verify_<id>.py`, zero floating-point arithmetic) directly from the `.tex` Spec Sheet definitions.

### Classification Summary & Exact Wilson 95% Confidence Intervals ($N = 12$)

| Metric | Count | Point Estimate | Exact Wilson 95% CI ($z = 1.96$) |
|---|---:|---:|---|
| **Any Genuine Mathematical Refutation** (`GENUINE_MAIN_REFUTATION` + `GENUINE_MINOR_ERRATUM`) | **11 / 12** | **91.7%** | **[64.61%, 98.51%]** |
| `GENUINE_MAIN_REFUTATION` | 9 / 12 | 75.0% | [46.77%, 91.11%] |
| `GENUINE_MINOR_ERRATUM` | 2 / 12 | 16.7% | [4.70%, 44.80%] |
| `AI_SEMANTIC_SHIFT` | 1 / 12 | 8.3% | [1.49%, 35.39%] |
| `AMBIGUOUS_SPEC` | 0 / 12 | 0.0% | [0.00%, 24.25%] |
| `PDF_ONLY` | 0 / 12 | 0.0% | [0.00%, 24.25%] |

> [!NOTE]
> The sole `AI_SEMANTIC_SHIFT` (`2601.12383`) reflects **arXiv version drift** against live `https://arxiv.org/src/2601.12383`: arXiv now serves a revised manuscript (`PDQN2_revised.tex`) that patched the original bugs, whereas the Lean formalization (confirmed in a post-blind cross-check of [`README.md`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers-2026/arxiv/2601.12383/README.md)) targeted v1 (`PDQN.tex`, 2026-01-18). Against the live arXiv `.tex` sources, true-refutation precision is **11/12 (91.7%)**; against the frozen versions formalized at the time, **0/12** exhibit unprovoked AI definitional fabrication.

---

## 2. Per-Paper Adjudication Ledger (12 / 12)

| arXiv ID | Title | Verdict | Primary Disproved Claims | Exact Verifier Result | Verdict File |
|---|---|---|---|---|---|
| `2601.18450` *(pilot)* | Heavy Columns in Binary Matrices with Distinct Rows | `GENUINE_MAIN_REFUTATION` | Theorem 2 (`thm:main2`) | `ALL_CHECKS_PASSED_2601_18450` (5×4 & 5×5 witnesses + all column perms) | [2601.18450.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2601.18450.md) |
| `2604.01507` *(pilot)* | Quantum Walk CharPoly Distinguishes Prime-Order SRGs | `GENUINE_MAIN_REFUTATION` | Main Theorem (`thm:main`), Sec. 2.1 circulant claim, `prop:key`, `lem:formula`, Sec. 5 Step 1 | `ALL_CHECKS_PASSED_2604_01507` (52-prime CRT over $\mathbb{Z}[\lambda]$ + $\mathbb{Q}(\zeta_{13}), \mathbb{Q}(\zeta_{17})$) | [2604.01507.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2604.01507.md) |
| `2601.12383` | Penalty Decomposition over Sparse Symmetric Sets | `AI_SEMANTIC_SHIFT` | `thm:locmin-CCAM`, `lem:uniform-bound`, `prop:uniform-penalty-bound`, `thm:BCD_convergence`(ii), outer convergence | `ALL_CHECKS_PASSED_2601_12383` (shows all 10 fail to refute live `PDQN2_revised.tex`) | [2601.12383.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2601.12383.md) |
| `2602.18305` | Anisimov's Problem: CFG in Group Languages | `GENUINE_MAIN_REFUTATION` | Eq. (8), Main Theorem `th2th` `(i)⇒(iii),(iv)`, Algorithm 1 / Theorem `tttt3` | `ALL_CHECKS_PASSED_2602_18305` (4-NT CNF grammar in $\mathfrak{L}(F_4)$ rejected by Alg. 1) | [2602.18305.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2602.18305.md) |
| `2602.21429` | Safe Generative Sampling with Constricting Barriers | `GENUINE_MAIN_REFUTATION` | Theorem 4.3 (`thm:discrete-kl`, `eqn:discrete-kl`) for smooth feedback & Alg. 1 QP | `ALL_CHECKS_PASSED_2602_21429` (KL $> 301/200 > 81/100$; Alg. 1 atom $D_{\mathrm{KL}}=\infty$) | [2602.21429.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2602.21429.md) |
| `2603.00210` | Universal NP-Hardness of Clustering (v1) | `GENUINE_MINOR_ERRATUM` | Appendix A: `thm:undef_opt`, `thm:incomplete_opt`, `thm:incomplete_corr`, `thm:perfect_undec` (main `thm:ucp_npcomplete` proved) | `ALL_CHECKS_PASSED_2603_00210` (bounded $\Delta_0/\Sigma_1$ decidability of `OPT` and `PerfectCert_T`) | [2603.00210.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2603.00210.md) |
| `2604.25467` | Subspace Optimization for Heterogeneous FL | `GENUINE_MAIN_REFUTATION` | Theorem 1 (`thm:convergence`), Corollary 1 (harmonic rate), Lemma 3 mixed term | `ALL_CHECKS_PASSED_2604_25467` (256-bit dyadic interval moment recurrence over 1200 rounds: $\min\mathbb{E}\|\nabla F\|^2 \ge 1 > \mathrm{RHS}$) | [2604.25467.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2604.25467.md) |
| `2605.13434` | Rescaled Asynchronous SGD | `GENUINE_MINOR_ERRATUM` | Sec. 10.2 Delay-Adaptive baseline `eq:delta-i` & $\Gamma_i, \alpha_{DA}, A_{DA}$ formulas (main theorems intact) | `ALL_CHECKS_PASSED_2605_13434` ($\tau=[1,2]$ & $[1,100]$ nonconstant delays $\{0,1\}$ vs claimed $1/2$) | [2605.13434.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2605.13434.md) |
| `2605.19702` | Hierarchy of Tinhofer Graphs | `GENUINE_MAIN_REFUTATION` | Theorem 1.2 (`introthmcharacterizationirtree`, $\forall k \ge 0$), Lemma 3.3, Sec. 5 `Lemma 5.1`, `Claim 5.2`, `Claim 5.3` | `ALL_CHECKS_PASSED_2605_19702` (exact 1-WL, quotient graphs, and explicit Sec. 5 automorphisms) | [2605.19702.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2605.19702.md) |
| `2606.16647` | Generalized Bell Polynomial Operators | `GENUINE_MAIN_REFUTATION` | Theorems 3.1, 3.3, 3.4, 3.5 & Eq. (36) | `ALL_CHECKS_PASSED_2606_16647` ($f(x)=2x+1$: $(e_f^{-1/2})^2 e_f^1 < 1$, $\langle 1|N_f^2|1\rangle = 3 \ne 2 = \phi_{2,f}(1)(1)$) | [2606.16647.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2606.16647.md) |
| `2607.25223` | Event-Triggered Discrete-Time Multivariable ESC | `GENUINE_MAIN_REFUTATION` | Theorem 1 (`thm:NETESC_2` dwell time $k_{l+1}-k_l \ge 2$), Theorem 4 (`thm:mainB`), `lem:A`, `lem:C`, `corpuschristi2`/`3`, `assumption_w` | `ALL_CHECKS_PASSED_2607_25223` ($\hat{G}[0]=0 \ne \hat{G}_{\mathrm{av}}[0]$, $k_1=1<2$, Schur non-expansivity & averaging failures) | [2607.25223.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2607.25223.md) |
| `2609.14537` | Controlling Quantum State Transfer in Rooted Products | `GENUINE_MAIN_REFUTATION` | Section 5 High-Fidelity Transfer Theorem (`Theorem 6`), `Lemma 6`, `Claim 2` (+ `Lemma 2` at $\lambda=0$, `Lemma 3` non-controllable) | `ALL_CHECKS_PASSED_2609_14537` (exact $\mathbb{Q}$ rank/Sturm/inverse + null-eigenvector ceiling $\delta^2/(1+\delta^2)$) | [2609.14537.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2609.14537.md) |

---

## 3. Verifier Scripts Index

All independent exact verifiers (zero floats, zero repo code reuse) are stored in [`formal-papers-audit/play_b/verdicts/`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/):
- [verify_2601.18450.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2601.18450.py)
- [verify_2604.01507.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2604.01507.py)
- [verify_2601.12383.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2601.12383.py)
- [verify_2602.18305.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2602.18305.py)
- [verify_2602.21429.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2602.21429.py)
- [verify_2603.00210.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2603.00210.py)
- [verify_2604.25467.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2604.25467.py)
- [verify_2605.13434.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2605.13434.py)
- [verify_2605.19702.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2605.19702.py)
- [verify_2606.16647.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2606.16647.py)
- [verify_2607.25223.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2607.25223.py)
- [verify_2609.14537.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2609.14537.py)
