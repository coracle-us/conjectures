# Preprint 09: Proof of Colin Barker's Conjecture for OEIS A206198

This directory contains the publication preprint, compiled PDF, and OEIS update note proving Colin Barker's (2018) rational generating function and linear recurrence $a(n) = 100\,a(n-3)$ ($n > 7$) for [OEIS A206198](https://oeis.org/A206198).

## Main Results

Let $a(n)$ ($n \ge 1$) be the number of $(n+1)\times(n+1)$ arrays over $\{0,1,2,3\}$ in which every contiguous $2\times 3$ and $3\times 2$ subblock has exactly one strictly increasing edge along its clockwise boundary $6$-cycle.

1. **Structural Closed Formula ($m = n+1 \ge 7$):**
   $$a(n) = 2\bigl(2 \cdot 25792\, w(m-6)\, w(m-7) + 876\, w(m-5)^2\bigr),$$
   where $w(0)=1$, $w(1)=3$, $w(2)=w(3)=10$, and $w(d) = 10\,w(d-3)$ for $d \ge 4$.
2. **Recurrence:** $a(n) = 100\, a(n-3)$ for all $n > 7$.
3. **Rational Generating Function:**
   $$\sum_{n=1}^{\infty} a(n) x^n = \frac{4x(64 + 265x + 1284x^2 + 1830x^3 + 3234x^4 - 7224x^5 - 5440x^6)}{1 - 100x^3},$$
   with initial terms $a(1)=256$, $a(2)=1060$, $a(3)=5136$, $a(4)=32920$, $a(5)=118936$, $a(6)=484704$, $a(7)=3270240$.

## Files

- [`mcbee-2026-barker-a206198.tex`](mcbee-2026-barker-a206198.tex) — Complete `amsart` manuscript.
- [`mcbee-2026-barker-a206198.pdf`](mcbee-2026-barker-a206198.pdf) — Compiled PDF.
- [`oeis-a206198.lean`](oeis-a206198.lean) — Verified Lean 4.33.1 + Mathlib formal proof (`10,286` lines, `517,046` bytes).
- [`verify_all_checks.py`](verify_all_checks.py) — Independent Python exact cross-check script.
- [`oeis_comment_draft.md`](oeis_comment_draft.md) — Ready-to-paste OEIS A206198 `%C` / `%F` / `%H` update note.

## Formal Verification & Reproducibility

- **Lean 4 Artifact:** `10,286` lines (`517,046` bytes) in Lean `4.33.1` + Mathlib ([`oeis-a206198.lean`](oeis-a206198.lean)), proving `OMA.S_oeis_a206198.main` via `OMA.solution`.
- **Axioms & Hygiene:** Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, zero custom axioms.
- **Verification Receipt:** `#55739` ([`https://lefttosolve.com/r/55739`](https://lefttosolve.com/r/55739)).
- **Build PDF:**
  ```sh
  /opt/homebrew/bin/tectonic mcbee-2026-barker-a206198.tex
  ```
- **Independent Python Cross-Check:**
  ```sh
  python3 verify_all_checks.py
  ```
