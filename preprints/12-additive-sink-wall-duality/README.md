# Preprint 12: Universal Nimber Structure, the Winning Ways Formula, and Proof of the Additive Sink–Wall Duality Conjecture

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25023543.svg)](https://doi.org/10.5281/zenodo.25023543)

**Author:** Jon McBee (Independent Researcher, Coracle · `jon@coracle.us` · ORCID [`0009-0000-7524-4470`](https://orcid.org/0009-0000-7524-4470))  
**Zenodo Preprint DOI (`v1.0`):** [`10.5281/zenodo.25023543`](https://doi.org/10.5281/zenodo.25023543) ([Zenodo Record](https://zenodo.org/records/25023543)) · **Concept DOI:** [`10.5281/zenodo.25023542`](https://doi.org/10.5281/zenodo.25023542)  
**Hexagon Math:** [`hexagon:2612.01256`](https://hexagonmath.org/abs/2612.01256) *(submitted, pending moderation; [receipt](https://hexagonmath.org/submit/4a357d9c-4209-45e9-bf7e-01e4fbe572a5))*  
**License:** CC BY 4.0

Complete, unconditional resolution and **zero-Mathlib Lean 4.33.1** formalization of **Bhagat–Larsson–Manabe–Yamashita's Additive Sink–Wall Duality Conjecture** ([`arXiv:2601.18715v3`](https://arxiv.org/abs/2601.18715v3), Eq.~(3) / `eq:conj`) together with the unconditional **Winning Ways (1982) / Flammenkamp (1997)** closed form across all 3-move additive subtraction games $S(m, \delta) = \{m, m + \delta, 2m + \delta\}$ ($m, \delta \ge 1$).

## Summary of Main Results

Let $d := \delta \bmod 2m \in [0, 2m-1]$, $q := \lfloor \delta / (2m) \rfloor$,
$$D(m,\delta) = \begin{cases}(q+1)m & d \le m,\\ qm + d & d > m,\end{cases}
\qquad
p(m,\delta) = \begin{cases}3m + 2\delta - d & d \le m,\\ \dfrac{m}{\gcd(m,d)}(m + 2\delta + d) & d > m,\end{cases}$$
and $w_n := n + m\lfloor n/m \rfloor + (m+\delta)\lfloor n/D(m,\delta) \rfloor$ ($n \ge 0$).

1. **Universal Additive Wall & Sink Nimber Theorems (`UniversalNimbers.lean`):**
   Without assuming periodicity, for every $0 < s_1 < s_2$ and $S = \{s_1, s_2, s_1 + s_2\}$:
   - $\vW(x) = 1 \iff x \ge s_1 \wedge \vW(x - s_1) = 0$;
   - $\vW(x) = 2 \iff \vW(x + s_2) = 0$;
   - For $y \ge 1$: $\vS(y) = 0 \iff y \ge s_3 + 1 \wedge \vW(y - s_3 - 1) = 0$, $\vS(y) = 1 \iff \vW(y - 1) = 0$, $\vS(y) = 2 \iff y \ge s_1 + 1 \wedge \vW(y - s_1 - 1) = 0$, and value $3$ otherwise.
2. **Unconditional Winning Ways / Flammenkamp Formula & Palindromicity (`WinningWaysFormula.lean`):**
   For all $m, \delta \ge 1$ (linear and quadratic regimes alike, with no primitivity constraint):
   - $\vW(x) = 0 \iff \exists\, n \ge 0,\, w_n = x$;
   - $w_{n+N} = w_n + p$ for all $n \ge 0$, and $w_n + w_{N-1-n} = p - (2m + \delta) - 1$ for $0 \le n < N$.
3. **Pure Periodicity & Full Sink–Wall Duality (`Duality.lean`):**
   For all $m, \delta \ge 1$:
   - $\vW$ is purely periodic from $x = 0$ and $\vS$ is purely periodic from $y = 1$, both with period $p(m, \delta)$;
   - $\vW(x) = \sigma\!\bigl(\vS(p - ((x + s_2) \bmod p))\bigr)$ for all $x \ge 0$, and symmetrically $\vS(y) = \sigma\!\bigl(\vW((p - ((y + s_2) \bmod p)) \bmod p)\bigr)$ for all $y \ge 1$, where $\sigma = (0\; 2)(1)(3)$.
4. **Corrections to Section 3 of `arXiv:2601.18715v3` (`Duality.lean`):**
   - Exact Wall nimber-2 set: $\mathcal{W}_2 = \{w_n - s_2 : w_n \ge s_2\} = \{[-w_n - s_2 - s_3 - 1]_p + kp : n, k \ge 0\}$.
   - Formal counterexample (`sec3_W2_typo_counterexample`) refuting Section 3's printed $\mathcal{W}_2 = \{[-w_n - s_1]_p + kp\}$ at $S = \{2,5,7\}$ ($p = 22$, $w_0 = 0$, $s_1 = 2 \implies [-0-2]_{22} = 20$ where $\vW(20) = 3 \ne 2$).
   - Formal counterexample (`sec3_item4_sign_typo_counterexample`) refuting the Section 3 item~4 sign slip ($14 + 3 - x$ vs true $14 - 3 - x$ on $S = \{2,3,5\}$ at $y = 7$).

## Files in This Directory

- [`main.tex`](main.tex) / [`main.pdf`](main.pdf) — Standalone `amsart` manuscript ($13$ pages).
- `lean/` — Zero-Mathlib Lean 4.33.1 library (`2,274` LOC across five modules + `22`-line `audit_axioms.lean`):
  - `AdditiveSub/Defs.lean` — Core `mex`, `vWall`, `vSink`, `sigma`, `pPeriod`, `dJump`, `nPeriod`, `wSeq`.
  - `AdditiveSub/UniversalNimbers.lean` — Theorems 1 & 2 (`vWall_eq_*_iff`, `vSink_eq_*_iff`).
  - `AdditiveSub/WinningWaysFormula.lean` — Theorems 3 & 4 (`wSeq_at_nPeriod`, `wSeq_add_nPeriod`, `wSeq_palindromic`, `vWall_eq_zero_iff_mem_wSeq`).
  - `AdditiveSub/Duality.lean` — Theorem 5 & Corollary (`vWall_periodic`, `vSink_periodic`, `duality_rel`, `duality_eq_conj`, `duality_eq_conj_inv`, `vWall_eq_two_iff_mem_wSeq`, Section 3 counterexamples).
  - `AdditiveSub.lean` & `audit_axioms.lean` — Root library import and `#print axioms` verification for all 20 headline theorems.
- `verify/` — Standalone exact verifiers:
  - `verify_duality.c` — Exact integer C verifier checking all $7{,}200$ rulesets ($1 \le m \le 60$, $1 \le \delta \le 120$), including least-period minimality.
  - `verify_duality.py` — AST-enforced zero-float Python verifier ($800$ rulesets $1 \le m \le 20$, $1 \le \delta \le 40$ + worked examples).
- [`email_to_authors.md`](email_to_authors.md) — Draft correspondence to Bhagat, Larsson, Manabe, and Yamashita.

## Reproducibility

```bash
# 1. Zero-Mathlib Lean 4.33.1 build and axiom audit
cd lean && lake build && lake env lean audit_axioms.lean

# 2. Independent exact C and zero-float Python verifiers
gcc -O3 -Wall -Wextra -Werror verify/verify_duality.c -o /tmp/verify_duality && /tmp/verify_duality
python3 verify/verify_duality.py

# 3. Rebuild preprint PDF
/opt/homebrew/bin/tectonic main.tex
```
