# Play B Forensic Audit ($N = 30$): Blind Evaluation of Formalized Paper Refutations (`formal-papers-2026`)

## 1. Executive Summary & Firewall Protocol

Across **Arm 1 ($N = 12$)** ([`PREREGISTERED_COHORT.json`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/PREREGISTERED_COHORT.json)) and **Arm 2 ($N = 18$)** ([`PREREGISTERED_COHORT_ARM2.json`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/PREREGISTERED_COHORT_ARM2.json), unstratified uniform random sample seeded `20261207` from the 97-paper pool), **30 / 30** preregistered 2026 arXiv papers were blindly adjudicated with zero drops:

1. **Raw LaTeX Spec Extraction (`TEX_AVAILABLE` = 30/30, `PDF_ONLY` = 0/30):** `@tex-extractor` (Arm 1) and `@tex-arm2-a` / `@tex-arm2-b` (Arm 2 + `2601.12383v1`) downloaded raw arXiv sources and extracted verbatim definitions, standing assumptions, algorithms, and theorem statements + `.tex` line numbers into `play_b/specs/<id>.md` without reading any `.lean` files or repo `README.md`. Where arXiv served a `v2+` revision (`2601.12383`, `2601.06150`, `2606.29190`, `2607.08343`), `v1` was also downloaded and diffed.
2. **Lean Extraction (`sorry_count = 0`, standard axioms = 30/30; 5-paper `v4.36.0` kernel spot-check passed):** `@lean-extractor` (Arm 1) and `@lean-arm2` (Arm 2) extracted exact Lean 4 definitions, negated/refuted theorem signatures, concrete witnesses, and `status.axioms` solely from `formalization.yaml` and `Papers/*.lean` into `play_b/lean/<id>.md`. All **30/30** use only standard axioms `["propext", "Classical.choice", "Quot.sound"]` with `sorry_count = 0`, `sorry_in_definitions = 0`, and zero `sorry`/`axiom`/`ofReduceBool`/`trustCompiler` occurrences; in addition, `2601.10753`, `2601.18450`, `2603.00210`, `2604.06657`, and `2608.19538` passed independent Lean `v4.36.0` `lake build`, `lake exe axioms --root Papers` (3,446 total audited declarations), and `#print axioms` verification across all 26 checked headline theorems recorded in [`lean_kernel_spotcheck.json`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/lean_kernel_spotcheck.json).
3. **Blind Semantic Diff & Zero-Float Exact Verification (31/31 verifiers pass):** `@referee` (Arm 1) and `@referee-2` (Arm 2 + `2601.12383v1`) performed blind semantic diffs (`play_b/specs/<id>.md` vs. `play_b/lean/<id>.md`) prior to consulting any `README.md` (with `README.md` consulted post-diff only when needed to resolve version metadata or line-number shifts, explicitly logged per verdict), and wrote and executed **31 zero-float exact Python verifiers** (`12` Arm 1 + `2601.12383v1` + `18` Arm 2) encoding definitions and checking claims directly from the `.tex` Spec Sheets using `int`, `Fraction`, and exact algebraic/symbolic arithmetic (and where noted, e.g., `verify_2602.05953.py`, also re-verifying concrete witnesses surfaced by Lean alongside independent `.tex` checks).

---

## 2. Classification Summary: Arm 1 ($N = 12$), Arm 2 ($N = 18$), and Pooled ($N = 30$)

Wilson score 95% confidence intervals use $z = 1.96$ (approximate closed-form binomial score intervals; Arm 2 CIs characterize the 97-paper remaining pool without finite-population correction, while pooled $N = 30$ intervals and Arm 1 vs. Arm 2 two-sided Fisher's exact test $p$-values are descriptive cohort summaries comparing purposively selected Arm 1 [$N = 12$] with uniform Arm 2 [$N = 18$]).

### Unified Paper-Level Classification Rubric

- `GENUINE_MAIN_REFUTATION`: At least one core/headline theorem, bound, or algorithm guarantee explicitly stated in the paper (and matched without essential premise weakening on that claim) is genuinely falsified by a valid counterexample or impossibility proof.
- `GENUINE_MINOR_ERRATUM`: At least one genuine mathematical bug exists, but only in secondary remarks, standalone sub-lemmas, numerical constants, or non-headline assertions while the paper's core theorem(s) survive. *(Applied uniformly across both arms: e.g. Arm 1 `2605.13434` and Arm 2 `2601.10753`, `2602.04867`; Arm 1 `2603.00210` was upgraded from provisional `MINOR` to `GENUINE_MAIN_REFUTATION` vs. `v1` because Abstract Objective (iii) & Abstract Results highlight intrinsic certification limits as a core paper contribution, and all 4 Appendix certification-limit theorems `thm:undef_opt`, `thm:incomplete_opt`, `thm:incomplete_corr`, `thm:perfect_undec` [`main.tex:1795–1889`, compiled under Section 5 counters 5.6/5.8/5.9/5.10 because `\appendix` is commented out] are kernel-refuted by `refuted_thm_undef_opt`, `refuted_thm_incomplete_opt`, `refuted_thm_incomplete_corr`, and `refuted_thm_perfect_undec`, while live arXiv `v2` is scored separately below as `WITHDRAWN`.)*
- `WITHDRAWN`: Live arXiv hosts an author withdrawal notice replacing the manuscript body (`2603.00210v2`).
- `AI_SEMANTIC_SHIFT`: Lean's formal statement introduces an unprovoked semantic discrepancy or relies on a version revision so that no genuine error against the target version holds (`2601.12383` vs. live `v2+`).
- `AMBIGUOUS_SPEC` / `PDF_ONLY`: Paper-level ambiguity preventing clear falsification or unavailable raw TeX source.

> [!IMPORTANT]
> **Paper-Level vs. Claim-Level Fidelity:** The labels in Sections 2A–2B classify each **paper** by whether it contains **at least one** faithful, genuine mathematical refutation. A `GENUINE_MAIN_REFUTATION` paper-level label does **not** certify that every subsidiary Lean counterexample in that folder is shift-free—several repos mix genuine refutations with a helper premise repair or stripped qualifier on another sub-claim (cataloged explicitly in Section 2C). Accordingly, we do **not** report "0/30 unprovoked AI semantic shifts" at the individual claim level.

### 2A. Verdicts vs. Formalized arXiv Version (`v1` for `2601.12383` & `2603.00210`)

| Metric | Arm 1 ($N=12$) | Arm 1 Wilson 95% CI | Arm 2 ($N=18$) | Arm 2 Wilson 95% CI | Pooled ($N=30$) | Pooled Wilson 95% CI | Fisher Exact $p$ (Arm 1 vs Arm 2) |
|---|---:|---|---:|---|---:|---|---:|
| **Any Genuine Refutation** (`MAIN` + `MINOR`) | **12 / 12 (100.0%)** | [75.75%, 100.00%] | **18 / 18 (100.0%)** | [82.41%, 100.00%] | **30 / 30 (100.0%)** | [88.65%, 100.00%] | `1.0000` |
| `GENUINE_MAIN_REFUTATION` | 11 / 12 (91.7%) | [64.61%, 98.51%] | 16 / 18 (88.9%) | [67.20%, 96.90%] | 27 / 30 (90.0%) | [74.38%, 96.54%] | `1.0000` |
| `GENUINE_MINOR_ERRATUM` | 1 / 12 (8.3%) | [1.49%, 35.39%] | 2 / 18 (11.1%) | [3.10%, 32.80%] | 3 / 30 (10.0%) | [3.46%, 25.62%] | `1.0000` |
| `AI_SEMANTIC_SHIFT` | 0 / 12 (0.0%) | [0.00%, 24.25%] | 0 / 18 (0.0%) | [0.00%, 17.59%] | 0 / 30 (0.0%) | [0.00%, 11.35%] | `1.0000` |
| `AMBIGUOUS_SPEC` | 0 / 12 (0.0%) | [0.00%, 24.25%] | 0 / 18 (0.0%) | [0.00%, 17.59%] | 0 / 30 (0.0%) | [0.00%, 11.35%] | `1.0000` |
| `PDF_ONLY` | 0 / 12 (0.0%) | [0.00%, 24.25%] | 0 / 18 (0.0%) | [0.00%, 17.59%] | 0 / 30 (0.0%) | [0.00%, 11.35%] | `1.0000` |
| `WITHDRAWN` | 0 / 12 (0.0%) | [0.00%, 24.25%] | 0 / 18 (0.0%) | [0.00%, 17.59%] | 0 / 30 (0.0%) | [0.00%, 11.35%] | `1.0000` |

### 2B. Verdicts vs. Live arXiv Version (Latest Available Revision)

| Metric | Arm 1 ($N=12$) | Arm 1 Wilson 95% CI | Arm 2 ($N=18$) | Arm 2 Wilson 95% CI | Pooled ($N=30$) | Pooled Wilson 95% CI | Fisher Exact $p$ (Arm 1 vs Arm 2) |
|---|---:|---|---:|---|---:|---|---:|
| **Any Genuine Refutation** (`MAIN` + `MINOR`) | **10 / 12 (83.3%)** | [55.20%, 95.30%] | **18 / 18 (100.0%)** | [82.41%, 100.00%] | **28 / 30 (93.3%)** | [78.68%, 98.15%] | `0.1517` |
| `GENUINE_MAIN_REFUTATION` | 9 / 12 (75.0%) | [46.77%, 91.11%] | 16 / 18 (88.9%) | [67.20%, 96.90%] | 25 / 30 (83.3%) | [66.44%, 92.66%] | `0.3644` |
| `GENUINE_MINOR_ERRATUM` | 1 / 12 (8.3%) | [1.49%, 35.39%] | 2 / 18 (11.1%) | [3.10%, 32.80%] | 3 / 30 (10.0%) | [3.46%, 25.62%] | `1.0000` |
| `AI_SEMANTIC_SHIFT` | 1 / 12 (8.3%) | [1.49%, 35.39%] | 0 / 18 (0.0%) | [0.00%, 17.59%] | 1 / 30 (3.3%) | [0.59%, 16.67%] | `0.4000` |
| `AMBIGUOUS_SPEC` | 0 / 12 (0.0%) | [0.00%, 24.25%] | 0 / 18 (0.0%) | [0.00%, 17.59%] | 0 / 30 (0.0%) | [0.00%, 11.35%] | `1.0000` |
| `PDF_ONLY` | 0 / 12 (0.0%) | [0.00%, 24.25%] | 0 / 18 (0.0%) | [0.00%, 17.59%] | 0 / 30 (0.0%) | [0.00%, 11.35%] | `1.0000` |
| `WITHDRAWN` | 1 / 12 (8.3%) | [1.49%, 35.39%] | 0 / 18 (0.0%) | [0.00%, 17.59%] | 1 / 30 (3.3%) | [0.59%, 16.67%] | `0.4000` |

> [!NOTE]
> No statistically significant difference exists between Arm 1 and Arm 2 on any paper-level metric (two-sided Fisher exact $p \in [0.1517, 1.0000]$). At the paper level against the formalized arXiv versions, **30 / 30 (100.0%, Wilson 95% CI [88.65%, 100.00%])** contain at least one genuine mathematical refutation (**27 / 30 [90.0%]** headline main refutations, **3 / 30 [10.0%]** minor errata). Against live arXiv, **28 / 30 (93.3%)** remain genuine (**25** `MAIN`, **3** `MINOR`), with **1** `AI_SEMANTIC_SHIFT` (`2601.12383` live `v2+` revision) and **1** `WITHDRAWN` (`2603.00210` `v2` withdrawal notice). Arm 1's archival pre-harmonization summary (`10 MAIN`, `2 MINOR` on live) is preserved in [`PLAY_B_FORENSIC_AUDIT.md`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/PLAY_B_FORENSIC_AUDIT.md).

### 2C. Claim-Level Fidelity & Mixed-Claim Caveats

Auditing individual formalized sub-claims against raw `.tex` reveals **6 papers** where a verified genuine refutation coexists with a claim-level semantic shift, omitted hypothesis, or notation caveat on another sub-claim:

| arXiv ID | Arm | Genuine Anchors Standing | Claim-Level Caveat / Semantic Discrepancy |
|---|---|---|---|
| `2607.25223` | Arm 1 | Proposition 4 (`a=b=c=0` vs. `S_1 >= S_3 > 0`), Lemma 2 (`1/24` vs. `-1/8`), Theorem 3, Lemma 10 (`N=2`) | Lean's `NonResonantHypothesis` (`IsNonResonantFreq`) **repaired** an unsatisfiable paper Assumption 1 (`<k, \omega>` vs. `\gamma |k|^{-\tau}` at `k = 0`), and `Theorem 4` omits the paper's compact-perturbation setting (`[2607.25223.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2607.25223.md)`). |
| `2608.19538` | Arm 2 | Theorem 1.1 (`theo:main`) & Theorem 1.2 (`theo:preproc`) on `canonicalPowerLawFamily` (disconnected $s=0$ pairs & connected core pairs w.h.p. in Lean); Sec. 4.1–4.2 deterministic inequalities | `Claim 4.1` drops the paper's **"with high probability"** (`w.h.p.`) probabilistic quantifier in Lean's `claim_coreroute_not_deterministic` / `K_{1,63}` star counterexample (whereas Lean proves `claim_coreroute_whp_*` positively for `weightCore`, while the paper also uses realized-degree `degreeCore`); Python checks `Claim 4.1` on `K_{1,63}`, Sec. 4.1–4.2, $n=64$ Chung–Lu bounds, and dominance witnesses $n_k = 2^{2^k}$ for $C \in \{1, 1000\}$ while general asymptotic and connected-core PBS runtime bounds rest on Lean (`[2608.19538.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2608.19538.md)`). |
| `2601.12383v1` | Arm 1 | `thm_locmin_CCAM_refuted`, `prop_uniform_penalty_bound_refuted`, `thm_BCD_convergence_ii_refuted`, Counterexamples A & B (`v1`) | `lem_uniform_bound` / `cor_autbd` refutations instantiate an unconstrained `EuclideanSpace ℝ (Fin 2)` ambient domain, whereas `PDQN.tex` (`v1`) Assumption 1 assumes bounded level sets and Theorem 4.1 assumes a compact feasible set $C$ (`[2601.12383v1.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2601.12383v1.md)`). |
| `2603.02031` | Arm 2 | Exact `[10, 1, 4]` / `d = 10`, $M_s = 10^3$, $p_e' = 0.02$ parameter falsification of Eq. `\eqref{rankincrease}` & App. A `[3, 1, 3]` rank-1 failure | Partial `AMBIGUOUS_SPEC` notation caveat: `Eq. (2)` omits explicit transpose $\mathbf{G}_s^T$ in $\mathbf{H}_s \mathbf{G}_s$, and `App. A` leaves $\tilde{\mathbf{h}}$ / $q$-ary vs. binary rank convention slightly loose—yet fails under the raw `.tex:194` `d = 10` regime regardless (`[2603.02031.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2603.02031.md)`). |
| `2604.06657` | Arm 2 | Lemma 3 (`Eq. (15)`) false in all three large-$N$ regimes in Lean (`uatfSinr -> 1/64 != 8/1105` under pilot contamination $M{=}1, K{=}2, \tau_{\mathrm{tr}}{=}1$; `Theta(N) -> inf` vs. `<= 1` under single-user $M{=}1, K{=}1$ and orthogonal pilots $M{=}1, K{=}2, \tau_{\mathrm{tr}}{=}2$); Theorem 2 (`Eq. (16)-(17)`) lower bound $> 1$ | Caveat on `≍` asymptotic notation in `Eq. (15)` (`bare_jrnl.tex:971-983`): a finite-$N$ discrepancy alone would not refute `≍`, so Lean (`Lemma3Disproof.lean`) proves all-$N$ large-$N$ limit divergence across all three regimes (pilot contamination, single-user, and orthogonal pilots), while `verify_2604.06657.py` checks finite exact formulas (`N=1..24` pilot contamination, `N=1..29` single-user, 5 orthogonal-pilot values) and the arithmetic limit gap `1/64 != 8/1105` (`[2604.06657.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2604.06657.md)`). |
| `2601.06150` | Arm 2 | Theorem 4.2, Theorem 4.3, Proposition 3.1 (`Pow(F_k)`), `lem:local` / Table 1 across both `v1` and `v2` | Sub-claim caveat on `Lemma 4.4`: Lean indexes Fibonacci start slightly differently (`F_1` vs. paper's shifted convention), while `Theorem 4.2`/`4.3` & Table 1 falsifications are unaffected (`[2601.06150.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2601.06150.md)`). |

---

## 3. Arm 2 Post-Hoc Subgroup Breakdowns ($N = 18$)

### 3A. Breakdown by `ce_hits` (`ce_hits == 0` vs. `ce_hits > 0`)

In [`PREREGISTERED_COHORT_ARM2.json`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/PREREGISTERED_COHORT_ARM2.json), `ce_hits` counts whole-word `counterexample` matches inside each paper's `README.md` (`recon.py`: `len(re.findall(r'\bcounterexample\b', readme_text.lower()))` — **not** Lean filenames or declaration names). Even when `ce_hits = 0`, Lean formalizations still contained formal refutations under names such as `disproof`, `refuted`, `no_go`, `not_isInterCovering`, and `Errata.lean`:

| Stratum | $N$ | Any Genuine Refutation | Wilson 95% CI | `GENUINE_MAIN_REFUTATION` | Wilson 95% CI | `GENUINE_MINOR_ERRATUM` | Wilson 95% CI | Papers |
|---|---:|---:|---|---:|---|---:|---|---|
| `ce_hits == 0` | 5 | **5 / 5 (100.0%)** | [56.55%, 100.00%] | 4 / 5 (80.0%) | [37.55%, 96.38%] | 1 / 5 (20.0%) | [3.62%, 62.45%] | `2602.04867` (Minor), `2602.05953`, `2603.02031`, `2604.06657`, `2608.19538` |
| `ce_hits > 0` | 13 | **13 / 13 (100.0%)** | [77.19%, 100.00%] | 12 / 13 (92.3%) | [66.69%, 98.63%] | 1 / 13 (7.7%) | [1.37%, 33.31%] | `2601.03330`, `2601.06150`, `2601.10753` (Minor), `2601.15323`, `2604.06055`, `2604.06818`, `2604.13113`, `2606.11515`, `2606.29190`, `2607.08343`, `2607.23688`, `2608.01151`, `2608.08981` |

Two-sided Fisher exact test comparing `ce_hits == 0` vs. `ce_hits > 0` on `GENUINE_MAIN_REFUTATION`: $p = 0.4902$.

### 3B. Breakdown by Primary arXiv Subject (`PREREGISTERED_COHORT_ARM2.json`)

| Primary Subject | $N$ | `MAIN` | `MINOR` | `ANY` | Papers |
|---|---:|---:|---:|---:|---|
| `cs.IT` (Information Theory) | 4 | 4 | 0 | 4 / 4 | `2603.02031`, `2604.06055`, `2604.06657`, `2607.23688` |
| `math.GM` (General Mathematics) | 3 | 3 | 0 | 3 / 3 | `2601.06150`, `2601.15323`, `2604.13113` |
| *(unlisted in cohort metadata)* | 3 | 3 | 0 | 3 / 3 | `2604.06818` (graph theory), `2606.11515` (optimization/CVaR), `2608.01151` (stochastic control) |
| `cs.DS` (Data Structures & Algorithms) | 2 | 2 | 0 | 2 / 2 | `2602.05953`, `2608.19538` |
| `cs.DC` (Distributed Computing) | 1 | 1 | 0 | 1 / 1 | `2608.08981` |
| `cs.LO` (Logic in CS) | 1 | 1 | 0 | 1 / 1 | `2601.03330` |
| `gr-qc` (General Relativity / Gravity) | 1 | 1 | 0 | 1 / 1 | `2607.08343` |
| `math-ph` (Mathematical Physics) | 1 | 1 | 0 | 1 / 1 | `2606.29190` |
| `math.CO` (Combinatorics) | 1 | 0 | 1 | 1 / 1 | `2602.04867` |
| `math.FA` (Functional Analysis) | 1 | 0 | 1 | 1 / 1 | `2601.10753` |
| **Total Arm 2** | **18** | **16** | **2** | **18 / 18** | All 18 Arm 2 papers |

*(Non-exclusive secondary tag counts across `PREREGISTERED_COHORT_ARM2.json`: `math.IT`: 4, `math.MP`: 3, `math-ph`: 3, `hep-th`: 2, `cs.SY`: 1, `eess.SY`: 1, `math.SP`: 1.)*

---

## 4. `2601.12383v1` Addendum (Version Drift Resolution for Arm 1)

In Arm 1 ([`PLAY_B_FORENSIC_AUDIT.md`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/PLAY_B_FORENSIC_AUDIT.md)), `2601.12383` (*An efficient penalty decomposition algorithm for minimization over sparse symmetric sets*) was classified `AI_SEMANTIC_SHIFT` against live arXiv (`PDQN2_revised.tex`, 6020 lines) because the authors revised the manuscript to introduce two-sequence limiting `CC-AM`, a bounded projection cap $C_\zeta$, revised $(\bar\theta, \bar\kappa, \Upsilon)$, constant-support slice `BCD` minimality, and an $\chi = 1$ objective filter.

To test whether `2601.12383` was an unprovoked AI shift or pure arXiv version drift, we downloaded `https://arxiv.org/src/2601.12383v1` (`PDQN.tex`, 3144 lines), extracted [`play_b/specs/2601.12383v1.md`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/specs/2601.12383v1.md), and ran an independent exact verifier [`verify_2601.12383v1.py`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2601.12383v1.py) (`ALL_CHECKS_PASSED_2601_12383V1`):

- **Result (`2601.12383v1.md`):** **`GENUINE_MAIN_REFUTATION` vs. `v1`** (`PDQN.tex`), **`AI_SEMANTIC_SHIFT` vs. live `v2+`** (`PDQN2_revised.tex`).
- Core theorem refutations match `PDQN.tex` (`v1`) verbatim, with one claim-level scope caveat on `lem_uniform_bound` / `cor_autbd`:
  1. `thm_locmin_CCAM_refuted` matches `v1` single-sequence Fréchet `CC-AM` (`PDQN.tex` L659–667, L775–784).
  2. **Claim-level caveat (`lem_uniform_bound`, `cor_autbd`, `lem_bounded_below_quadratic`, `cor_BCD_boundedness`):** Lean instantiates an unbounded Euclidean ambient space `EuclideanSpace ℝ (Fin 2)` without `PDQN.tex` Assumption 1's bounded-level-set hypothesis (`L1152–1233`) or Theorem 4.1's compact set $C$; however, `prop_uniform_penalty_bound_refuted`, `thm_BCD_convergence_ii_refuted`, `thm_locmin_CCAM_refuted`, and Counterexamples A–B stand independently on bounded domains.
  3. `prop_uniform_penalty_bound_refuted` tests the verbatim `v1` $\Upsilon$ formula (`L1473–1487`, yielding $29403/2 > 484 + 1/24$).
  4. `thm_BCD_convergence_ii_refuted` tests `v1` unconstrained `C \cap C_s` block-coordinate minimality (`L1676–1688`).
  5. Counterexample A (`lem:finite-restarts`, `thm:outer-original-CCM`, `cor:algo-convergence`) and Counterexample B (`thm:outer-model-CCAM`(iii) at `L1762` $\nabla_x \Phi_{(\rho^*, x^*)}(x^*, y^*) = 0$) match `v1` Algorithm 1 and Section 4.3 verbatim.
- Together with unifying `2603.00210` (`v1` refutation of all 4 Appendix certification-limit theorems backing Abstract Objective (iii) -> `GENUINE_MAIN_REFUTATION` vs. `v1`, `WITHDRAWN` vs. live `v2` withdrawal), Arm 1 paper-level precision against the formalized version is **12 / 12 (100.0%)** genuine refutations (**11 / 12** main, **1 / 12** minor), and pooled $N = 30$ paper-level precision against formalized versions is **30 / 30 (100.0%)** (**27 / 30** main, **3 / 30** minor).

---

## 5. Per-Paper Arm 2 Adjudication Ledger (18 / 18)

*(Arm 1's 12-row ledger is preserved in [`PLAY_B_FORENSIC_AUDIT.md`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/PLAY_B_FORENSIC_AUDIT.md); see [`2601.12383v1.md`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2601.12383v1.md) for the `2601.12383v1` addendum.)*

| arXiv ID | `ce_hits` | Versions (Form / Live) | Verdict (vs Form / vs Live) | Primary Disproved Claims | Exact Verifier Result | Verdict File |
|---|---:|---|---|---|---|---|
| `2601.03330` | 1 | `v1` / `v1` | `GENUINE_MAIN_REFUTATION` / `GENUINE_MAIN_REFUTATION` | `thm:chronology`, `thm:taxonomy`, `lem:binaryweak`, `lem:cycle_inconsistent`, Ex. 2 | `ALL_CHECKS_PASSED_2601_03330` (finite-state BD + 2-cycle & preemption systems) | [2601.03330.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2601.03330.md) |
| `2601.06150` | 2 | `v2`* / `v2` | `GENUINE_MAIN_REFUTATION` / `GENUINE_MAIN_REFUTATION` | `fiblucasn1` (Thm 4.2), `TheoremPOWERfIB` (Thm 4.3), `prop:Pow-value`, `lem:local` / `thm:summary-density`(iii), `defpren1`, Table 1 (`v1` Thm 4.2/4.3 also fail) | `ALL_CHECKS_PASSED_2601_06150` (`isqrt` Beatty `101`, `a_k >= 2^k/5`, non-const `Pow(F_k)`) | [2601.06150.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2601.06150.md) |
| `2601.10753` | 2 | `v1` / `v1` | `GENUINE_MINOR_ERRATUM` / `GENUINE_MINOR_ERRATUM` | Corollary 7.4 (`sf = -1 != 0`), Sec. A.4 `L784`, Prop. A.7 heat trace (`6` headline results stand; `L835` is a positive convention note) | `ALL_CHECKS_PASSED_2601_10753` (computed rank-1 crossing `sf=-1`, `L835` half-lattice convention check, `ζ'`, finite-`N` trace gap `> 4/5 N`) | [2601.10753.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2601.10753.md) |
| `2601.15323` | 2 | `v1` / `v1` | `GENUINE_MAIN_REFUTATION` / `GENUINE_MAIN_REFUTATION` | Theorem 1 multivariate order-6 convergence & stated 1D 6th-order error equation | `ALL_CHECKS_PASSED_2601_15323` (deg-5 2D Taylor term `!= 0` on `(u+2uv, v+u^2)`; 1D `x+x^2`, `x+x^3`) | [2601.15323.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2601.15323.md) |
| `2602.04867` | 0 | `v1`† / `v1` | `GENUINE_MINOR_ERRATUM` / `GENUINE_MINOR_ERRATUM` | `prop:general` ($m=4$), Sec. 6 `828`-block claim, `388`-block prob `27/28`, L95/L182 typos (`thm:main` 910-block stands) | `ALL_CHECKS_PASSED_2602_04867` (44,100-pair check, `10900744/12515965 != 27/28`, $m=4$ empty family) | [2602.04867.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2602.04867.md) |
| `2602.05953` | 0 | `v1`§ / `v1` | `GENUINE_MAIN_REFUTATION` / `GENUINE_MAIN_REFUTATION` | Body Thm 3.1 / Sec. 4–5 (`L289/481/672`) sole formal lower bound `lem:bmcf-lb` (3-batch prelude `OPT = BMCF = CΔ`; `BMCF <= 8 OPT` for `Δ >= 8`) | `ALL_CHECKS_PASSED_2602_05953` (exact DP `OPT` on collinear `C=1..3` & non-collinear `(1,8)/(2,10)`; exhaustive `BMCF` on collinear `C=1, Δ=8` len<=3; collinear `3x12` Lean witness) | [2602.05953.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2602.05953.md) |
| `2603.02031` | 0 | `v1` / `v1` | `GENUINE_MAIN_REFUTATION` / `GENUINE_MAIN_REFUTATION` | Theorem 1 (`\eqref{rankincrease}`) in large-block low-error regime ($M_s=10^3, d=10, p_e'=0.02$; raw `.tex:194`), App. A (`\eqref{mindist}` + `AMBIGUOUS_SPEC` notation caveat) | `ALL_CHECKS_PASSED_2603_02031` (`[10,1,4]` GV check, `[3,1,3]` rank 1, exact $M_s=1000, d=10$ cancellation $> e^{-42}$) | [2603.02031.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2603.02031.md) |
| `2604.06055` | 1 | `v1` / `v1` | `GENUINE_MAIN_REFUTATION` / `GENUINE_MAIN_REFUTATION` | Theorem 1 (`thm:singular_bbrs_one_shot_rate`), Corollary 3 (zero asymptotic log-redundancy), Stage-2 GRS bit recovery | `ALL_CHECKS_PASSED_2604_06055` ($A_k \in \{0,1\}$, 1024-block identity, `BEC(1/2,1/2)^n` for $n=2..200$) | [2604.06055.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2604.06055.md) |
| `2604.06657` | 0 | `v1` / `v1` | `GENUINE_MAIN_REFUTATION` / `GENUINE_MAIN_REFUTATION` | Lemma 3 (`Eq. (15)`) false in Lean across all 3 large-$N$ regimes (`Lemma3Disproof.lean`); Theorem 2 (`Eqs. (16)-(17)`) lower bound $> 1$ | `ALL_CHECKS_PASSED_2604_06657` (`1/64 != 8/1105` arithmetic gap; finite exact `N=1..24`, `N=1..29`, 5 orthogonal-pilot values; `psi(3) < -1/2` & Thm 2 `> 1`) | [2604.06657.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2604.06657.md) |
| `2604.06818` | 2 | `v1` / `v1` | `GENUINE_MAIN_REFUTATION` / `GENUINE_MAIN_REFUTATION` | Theorem 3.4 (`\label{3.7}`), Theorem 3.5 (`\label{3.9}` $k=2,3$) via $C_4 \circ K_1$, plus unguarded Thm 2.3(4) on $K_1, K_2$ | `ALL_CHECKS_PASSED_2604_06818` (exact DP/search on $C_4 \circ K_1$ for $k=2..10$, $K_1, K_2$) | [2604.06818.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2604.06818.md) |
| `2604.13113` | 4 | `v1` / `v1` | `GENUINE_MAIN_REFUTATION` / `GENUINE_MAIN_REFUTATION` | Theorem 2.3 (`\label{theoremfuzzzy001}`), Theorem 2.2 (`\label{conjecturefuzzy}`) star equality, Corollary 2.1 (`\label{fuzzycorollary01}`), Prop. 2.1 remark | `ALL_CHECKS_PASSED_2604_13113` (`14/9 > 10/9` on $K_5$+pendant, `201/800 > 363/1600`, `0 != 1/2`) | [2604.13113.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2604.13113.md) |
| `2606.11515` | 2 | `v1` / `v1` | `GENUINE_MAIN_REFUTATION` / `GENUINE_MAIN_REFUTATION` | Theorem 3.2 (`th:blockproxcovfvalues`), Theorem 3.3 (`th:blockproxconvergence`), Theorem 3.1 (`th:convergencesubprob`), Remark L255 | `ALL_CHECKS_PASSED_2606_11515` (3-scenario block-prox stalling, smooth Fejér step `36/5 > 27/4`) | [2606.11515.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2606.11515.md) |
| `2606.29190` | 1 | `v3` / `v3` | `GENUINE_MAIN_REFUTATION` / `GENUINE_MAIN_REFUTATION` | Theorem 1.2 (`thm:lift`), Lemma 6.2 (`|m|=1` & `m=2>1`), Lemma 6.3 (`depth 1`), Corollary 8.1 (`cor:SU(N)tropical`), Sec. 7.6 Narayana | `ALL_CHECKS_PASSED_2606_29190` (deg-6 quantum torus, $\mathbb{Q}(i,\sqrt{2})$ Airy/SU(2) lifts, tropical non-comm) | [2606.29190.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2606.29190.md) |
| `2607.08343` | 4 | `v1`§ / `v2` | `GENUINE_MAIN_REFUTATION` / `GENUINE_MAIN_REFUTATION` | Field eqs (`preq`, `pteq`, `generalreduced`), `rhopolyV`, Sec. 4–5 Cauchy–Euler & Tables 2–3 collapse, anisotropic de Sitter & `TdScondition` (`v1`→`v2` 14-line body diff alters zero equations) | `ALL_CHECKS_PASSED_2607_08343` (exact `Fraction` KS field eqs, chain rule `-8 != 0`, Table 3 `9*a3 != 0`, `exp(-X/4)` no-go) | [2607.08343.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2607.08343.md) |
| `2607.23688` | 4 | `v1` / `v1` | `GENUINE_MAIN_REFUTATION` / `GENUINE_MAIN_REFUTATION` | Sec. V Lemma 2 (Bang-Bang $\Psi$ optimality), `eq:condition2`, Lemma 1 (`lemma:Q-bound`), `eq:governing_ODE` | `ALL_CHECKS_PASSED_2607_23688` (`(4/5)cos t` gives `>= 1562/63 > 24`, `1/2 < 5/8 < 5/6`) | [2607.23688.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2607.23688.md) |
| `2608.01151` | 4 | `v1` / `v1` | `GENUINE_MAIN_REFUTATION` / `GENUINE_MAIN_REFUTATION` | Prop. 2 ($J_3$ discontinuity), Prop. 4 (infeasible Bellman minimizer), Prop. 5 ($J$ non-uniform tail & discontinuity), `(ξ₀, ψ₀)` init | `ALL_CHECKS_PASSED_2608_01151` (exact DP `doublingOCP`, 250-step dual ascent `nonuniqueOptOCP`) | [2608.01151.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2608.01151.md) |
| `2608.08981` | 4 | `v1` / `v1` | `GENUINE_MAIN_REFUTATION` / `GENUINE_MAIN_REFUTATION` | Lemma 4.3 (`th:sym`), Theorem 4.4 (`univ`), Corollary (no universal deterministic algorithm exists), Lemma 4.2 (`P_3`) | `ALL_CHECKS_PASSED_2608_08981` (depth-4 view symmetry & rendezvous on `prism1`/`prism2`, trap sim) | [2608.08981.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2608.08981.md) |
| `2608.19538` | 0 | `v1`§ / `v1` | `GENUINE_MAIN_REFUTATION` / `GENUINE_MAIN_REFUTATION` | Theorem 1.1 (`theo:main`) & Theorem 1.2 (`theo:preproc`) on `canonicalPowerLawFamily` (Lean); Sec. 4.1–4.2 inequalities; `Claim 4.1` (`K_{1,63}` omits `w.h.p.` in Lean) | `ALL_CHECKS_PASSED_2608_19538` (`K_{1,63}` unquantified Claim 4.1, dyadic $\beta=201/100$, $n=64$ Chung–Lu, $C\in\{1,1000\}$ $n_k=2^{2^k}$ witness) | [2608.19538.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/2608.19538.md) |

\* `2601.06150`: `formalization.yaml` lists `arxiv_version: "v1"` alongside `submitted_date: "2026-01-17"` (the `v2` submission date), and the Lean formalization matches `v2` (`Main.tex`, 965 lines); moreover, Section 4's primary refutations (`Theorem 4.2`, `Theorem 4.3`, `Pow(F_k) = aabaa + abababaabaaba`) fail identically against literal `v1`.  
† `2602.04867`: `formalization.yaml` lists `"2602.04867v2"` with `submitted_date: "2026-02-04"` / `updated_date: "2026-02-05"`, whereas arXiv's sole live version is `v1` (`Wed, 4 Feb 2026`; `main.tex`, 577 lines), which matches the formalized text verbatim.  
§ Version provenance reconciled in [`version_provenance_reconciliation.json`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/version_provenance_reconciliation.json): `2607.08343` arXiv `v1` (`2026-07-09`) vs. `v2` (`2026-07-13`) diff is `14` lines (two prose rewordings, `0` equation changes), while `formalization.yaml` lists `arxiv_version: "v1"` alongside `submitted_date: "2026-07-13"` / `updated_date: "2026-07-14"`; `2608.19538` and `2602.05953` omit `arxiv_version`/dates in `formalization.yaml`, and arXiv live serves only `v1` for both (`2026-08-20` and `2026-02-05`).

---

## 6. Complete Verifier Scripts Index (31 / 31 Verified Passing, Zero Floats)

All 31 independent exact verifier scripts live in [`formal-papers-audit/play_b/verdicts/`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/) and exited `0`:

### Arm 1 + `2601.12383v1` (13 scripts)
- [verify_2601.12383.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2601.12383.py) (`ALL_CHECKS_PASSED_2601_12383`)
- [verify_2601.12383v1.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2601.12383v1.py) (`ALL_CHECKS_PASSED_2601_12383V1`)
- [verify_2601.18450.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2601.18450.py) (`ALL_CHECKS_PASSED_2601_18450`)
- [verify_2602.18305.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2602.18305.py) (`ALL_CHECKS_PASSED_2602_18305`)
- [verify_2602.21429.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2602.21429.py) (`ALL_CHECKS_PASSED_2602_21429`)
- [verify_2603.00210.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2603.00210.py) (`ALL_CHECKS_PASSED_2603_00210`)
- [verify_2604.01507.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2604.01507.py) (`ALL_CHECKS_PASSED_2604_01507`)
- [verify_2604.25467.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2604.25467.py) (`ALL_CHECKS_PASSED_2604_25467`)
- [verify_2605.13434.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2605.13434.py) (`ALL_CHECKS_PASSED_2605_13434`)
- [verify_2605.19702.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2605.19702.py) (`ALL_CHECKS_PASSED_2605_19702`)
- [verify_2606.16647.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2606.16647.py) (`ALL_CHECKS_PASSED_2606_16647`)
- [verify_2607.25223.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2607.25223.py) (`ALL_CHECKS_PASSED_2607_25223`)
- [verify_2609.14537.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2609.14537.py) (`ALL_CHECKS_PASSED_2609_14537`)

### Arm 2 (18 scripts)
- [verify_2601.03330.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2601.03330.py) (`ALL_CHECKS_PASSED_2601_03330`)
- [verify_2601.06150.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2601.06150.py) (`ALL_CHECKS_PASSED_2601_06150`)
- [verify_2601.10753.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2601.10753.py) (`ALL_CHECKS_PASSED_2601_10753`)
- [verify_2601.15323.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2601.15323.py) (`ALL_CHECKS_PASSED_2601_15323`)
- [verify_2602.04867.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2602.04867.py) (`ALL_CHECKS_PASSED_2602_04867`)
- [verify_2602.05953.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2602.05953.py) (`ALL_CHECKS_PASSED_2602_05953`)
- [verify_2603.02031.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2603.02031.py) (`ALL_CHECKS_PASSED_2603_02031`)
- [verify_2604.06055.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2604.06055.py) (`ALL_CHECKS_PASSED_2604_06055`)
- [verify_2604.06657.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2604.06657.py) (`ALL_CHECKS_PASSED_2604_06657`)
- [verify_2604.06818.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2604.06818.py) (`ALL_CHECKS_PASSED_2604_06818`)
- [verify_2604.13113.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2604.13113.py) (`ALL_CHECKS_PASSED_2604_13113`)
- [verify_2606.11515.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2606.11515.py) (`ALL_CHECKS_PASSED_2606_11515`)
- [verify_2606.29190.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2606.29190.py) (`ALL_CHECKS_PASSED_2606_29190`)
- [verify_2607.08343.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2607.08343.py) (`ALL_CHECKS_PASSED_2607_08343`)
- [verify_2607.23688.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2607.23688.py) (`ALL_CHECKS_PASSED_2607_23688`)
- [verify_2608.01151.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2608.01151.py) (`ALL_CHECKS_PASSED_2608_01151`)
- [verify_2608.08981.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2608.08981.py) (`ALL_CHECKS_PASSED_2608_08981`)
- [verify_2608.19538.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_b/verdicts/verify_2608.19538.py) (`ALL_CHECKS_PASSED_2608_19538`)
