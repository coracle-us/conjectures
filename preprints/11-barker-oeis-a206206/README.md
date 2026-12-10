# Preprint 11: Exact Enumeration, Sharp Recurrence Threshold, and Complete Two-Variable Closed Form for OEIS A206206

**Author:** Jon McBee (Independent Researcher, Coracle · `jon@coracle.us` · ORCID [`0009-0000-7524-4470`](https://orcid.org/0009-0000-7524-4470))  
**License:** CC BY 4.0  
**Zenodo DOI:** [`10.5281/zenodo.25052431`](https://doi.org/10.5281/zenodo.25052431) (Concept DOI: [`10.5281/zenodo.25052430`](https://doi.org/10.5281/zenodo.25052430)) · **Hexagon Math:** [`2612.01070`](https://hexagonmath.org/abs/2612.01070) *(submitted)*

Complete resolution, independent exact Python verification suite, OEIS drafts, and Lean 4.33.1 + Mathlib formalization for [OEIS A206206](https://oeis.org/A206206) and its fixed-width column sequences `A206202`–`A206205` (building on Preprint 09 for the main diagonal [OEIS A206198](https://oeis.org/A206198), DOI [`10.5281/zenodo.24938332`](https://doi.org/10.5281/zenodo.24938332)).

## Main Results

Let $T(R, C)$ ($R, C \ge 1$) be the number of $R \times C$ arrays over $\{0,1,2,3\}$ in which every contiguous $2\times 3$ and $3\times 2$ subblock has exactly one strictly increasing edge along its clockwise boundary $6$-cycle. In OEIS `A206206`, column $k = R - 1$ and row $n = C - 1$ record $T(k+1, n+1)$ (with $T(R,C) = T(C,R)$). Define $w'(0)=1$, $w'(1)=1$, $w'(2)=3$, and $w'(d) = 10\,w'(d-3)$ for $d \ge 3$.

1. **Complete Closed Form ($R \ge 6, C \ge R + 8$ and $R \ge 7, 0 \le C - R \le 7$):**
   For all $R \ge 6$ and $C \ge R + 8$,
   $$T(R, C) \;=\; 10^{\lfloor R/3 \rfloor + \lfloor C/3 \rfloor - 7}\, K_2[R \bmod 3,\, C \bmod 3],$$
   where $K_2$ is an explicit symmetric $3\times 3$ integer matrix (immediately explaining all cross-row symmetries such as $T(6,19) = T(7,18)$, $T(7,20) = T(8,19)$, $T(6,20) = T(8,18)$, and $T(8,21) = 100\,T(6,17)$). For $0 \le s = C - R \le 7$ ($R \ge 7$, and $R=6$), $T(R, R+s) = 2\bigl(A(s)\alpha(R,s) + B(s)\beta(R,s)\bigr)$.
2. **Sharp Threshold $C \ge R + 11$ ($n > k + 10$ in `A206206`) & Refutation of $n > k + 5$:**
   - $T(R, C) = 10\,T(R, C - 3)$ holds unconditionally for all $R \ge 6$ and $C \ge R + 11$ (proving `A206204`'s empirical $a(n) = 10\,a(n-3)$ for $n > 16$ and yielding exact rational generating functions for `A206203`–`A206205`).
   - Every $s \in \{6, 7, 8, 9, 10\}$ has strictly positive transient $\mathrm{diff}(R, R+s) > 0$, with exact final transient
     $$T(R, R+10) - 10\,T(R, R+7) \;=\; 32\,w'(R-5)^2 \qquad (\text{values } 32, 288, 3200, 3200, \dots).$$
3. **Obstructions for $R \le 5$:**
   - $T(1, C) = 4^C$; $T(2, 3k+2) \ge 4\cdot 25^k$; $T(3, 12k+2) \ge 4\cdot 16{,}902^k$.
   - Explicit $5\times 7$ $\mathrm{AD} \to \mathrm{MD}$ bridge and $3\times 3$ matrix squaring bounds yield $T(4, 24N+2) \ge 4(10^8 + 24{,}000)^N$ and $T(5, 36N+2) \ge 4(10^{12} + 300{,}000)^N$, proving $T(R, C)/10^{C/3} \to \infty$ for all $R \le 5$.
   - Exact DP for $R=5$ (`A206202`) matches $T(5, C) = 10\,T(5, C-3) + T(5, C-9)$ for $20 \le C \le 35$.

## Files

- [`main.tex`](main.tex) — Complete `amsart` manuscript.
- [`main.pdf`](main.pdf) — Compiled PDF.
- [`oeis-a206206.lean`](oeis-a206206.lean) — Lean 4.33.1 + Mathlib formalization (`17,915` lines, `995,225` bytes, namespace `OMA.S_oeis_a206206`; zero `sorry`, zero `native_decide`, zero `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`). Key theorems: `T_symm`, `closed_form_ge6_mul10`, `closed_form_ge6`, `recurrence_ge6`, `cross_row_equalities`, `sharpness_diff10_ge6`, `diff_pos_6_to_10_ge6`, `closed_form_col_ge6_mul10`, `recurrence_col_ge6`, `closed_form_col_ge7_le7`, and `recurrence_fails_le5`.
- [`verify_all_checks.py`](verify_all_checks.py) — Standalone independent Python cross-check script (8 checks covering symmetries, forcing patches, closed forms, exact DP, bridge gadget, GFs, and matrix-squaring bounds).
- [`oeis_drafts.md`](oeis_drafts.md) — Ready-to-paste OEIS updates for `A206206` and `A206202`–`A206205`, plus reviewer reply note.

## Reproducibility

```sh
# 1. Standalone independent Python verification
python3 verify_all_checks.py

# 2. Rebuild PDF
/opt/homebrew/bin/tectonic main.tex

# 3. Verify Lean 4.33.1 formalization (from formal-conjectures root)
cd ../../lefttosolve/repos/formal-conjectures && lake env lean ../../../preprints/11-barker-oeis-a206206/oeis-a206206.lean
```
