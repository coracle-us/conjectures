# Stage 3 Targeted Patch Adjudication: Top 10 `HIGH_LIKELIHOOD_PATCH` `formal-papers-2026` Refutations

**Issue Filed Upstream (`formal-papers-2026#30`):** https://github.com/google-deepmind/formal-papers-2026/issues/30 *(reported 3 confirmed author-withdrawn papers `2602.14772`, `2606.07153`, `2606.23727` + sole missing-version anomaly `2604.18533` at live `main` @ `b3529bfa73`; verified and closed by `@elkhrt` on 2026-12-09 after removing all 3 withdrawn repos from public `main` and restoring `arxiv_version: "v1"` + the `v1` scope banner on `2604.18533`)*  
**Verdicts Across Top 10 Drifted Refutations Ranked by Stage 2 `.tex` Target Hits:**

| Outcome | Count | Papers |
|---|---:|---|
| **`PATCHED_IN_LIVE`** | **8 / 10 (80.0%)** | `2605.05944`, `2607.25049`, `2606.11515`, `2605.21020`, `2605.13074`, `2607.23155`, `2605.04688`, `2606.01128` |
| **`PARTIALLY_PATCHED`** | **1 / 10 (10.0%)** | `2607.09222` |
| **`UNPATCHED_STILL_FAILS`** | **1 / 10 (10.0%)** | `2603.24317` |
| **`AMBIGUOUS`** | **0 / 10 (0.0%)** | -- |

---

## Per-Paper Summary Matrix

| arXiv ID | Drift | Verdict | Key Evidence (`v_form` vs. `v_live`) |
|---|---|---|---|
| `2605.05944` | `v1 -> v2` | **`PATCHED_IN_LIVE`** | `v2` replaces `log(t)` bounds with shifted logs `\log(1+t)`, `\log(1+(1+\sigma^2)t)`, `\log(1+(1+\sigma^2)t^3)` across all 4 $t=1$ counterexample targets and removes unused `ass:bd-stoch` from `cor:lip-acc-deter`. |
| `2607.25049` | `v2 -> v3` | **`PATCHED_IN_LIVE`** | `v3` reduces `lem:linearscaling` to vertex affinity, adds full regularity/null-atom hypotheses to `thm:diff`, and removes `rem:epsmu_curve` (false global piecewise linearity). |
| `2606.11515` | `v1 -> v2` | **`PATCHED_IN_LIVE`** | `v2` restricts `th:blockproxcovfvalues` & `th:blockproxconvergence` to full blocks $\mathcal{B}_k=\{1,\ldots,n\}$, adds nonincreasing `\beta_j` to `th:convergencesubprob`, and comments out / sign-fixes `eq:expsmoothedcvarnorm`. *(Note: `2606.11515` was in our `v1.1` `N=30` cohort as `GENUINE_MAIN_REFUTATION` against `v1` and is now patched in live `v2`.)* |
| `2605.21020` | `v1 -> v2` | **`PATCHED_IN_LIVE`** | `v2` eliminates all PDD errors (`P1`–`P9`, Sec. III-E/F) via `eq:opt_cov_sdp` (with $\mathrm{tr}(\mathbf{R}_x) \le P_T$), transposes fractional shifts in `eq:2ddft_L`, adds `\pi` in `eq:electrical_recovery`, and switches `\arctan` to `atan2` in `eq:physical_recovery`. |
| `2603.24317` | `v1 -> v2` | **`UNPATCHED_STILL_FAILS`** | `lem:lipschitz-invert-algo` (missing $n^2$ prefactor, slope $2 > (100/99)^4$ at $n=2$) and `prop:monotonicity-g-x-wrt-t` stay verbatim unpatched in `v2`. |
| `2607.09222` | `v1 -> v2` | **`PARTIALLY_PATCHED`** | `v2` comments out `lem:induction-covering` and adds $n \ge 2$ to `thm:constructive-main-2`, yet leaves $f(n,\delta) \le 2\delta\log^2 n$ (`v2` L1000) and `thm:main-1` missing $mn \ge 2$ unpatched. |
| `2605.13074` | `v1 -> v2` | **`PATCHED_IN_LIVE`** | `v2` adds explicit connectedness `(a) connected` to both `def:ultrabubble` and `def:superbubble`, eliminating both disconnected reachability counterexamples. |
| `2607.23155` | `v1 -> v3` | **`PATCHED_IN_LIVE`** | `v3` splits $F = F_1 \cup F_2$ in `algo:main` so root $r$ is permitted in $F_2$ (fixing the 7-vertex counterexample) and strengthens `thm:improvedboundalgo1(ii)` to $l \ge 2\lceil n/3\rceil$. |
| `2605.04688` | `v1 -> v2` | **`PATCHED_IN_LIVE`** | `v2` scales chord smoothing by $\Delta s_j$ with exact $1/(N_p-1)$ error bound in Sec. 4.2 and adopts Bertsekas projected Armijo in Alg. 4.1 Step (1). |
| `2606.01128` | `v1 -> v2` | **`PATCHED_IN_LIVE`** | `v2` tightens step size to $\eta \le 1/(8LT)$ in `lem:dist`/`lem:diff` (excluding $t=50$ witness), fixes expectation mismatch, and tightens $\eta$ + factor-of-2 proof bound in `lem:error-bound`. |
