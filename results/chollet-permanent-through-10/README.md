# Resolution of Chollet's Permanent Conjecture Through Order $n = 10$

## Main Result

**Theorem.** *For every order $1 \le n \le 10$ and all $n \times n$ complex Hermitian positive semidefinite (PSD) matrices $A$ and $B$,*
$$\operatorname{per}(A \circ B) \;\le\; \operatorname{per}(A)\operatorname{per}(B),$$
*where $(A \circ B)_{ij} = A_{ij} B_{ij}$ is the Hadamard (entrywise) product and $\operatorname{per}(M) = \sum_{\sigma \in S_n} \prod_{i=1}^n M_{i,\sigma(i)}$.*

This advances the unrestricted complex PSD frontier by **four full orders** beyond the August 2026 record of $n \le 6$ (**Q. Li, Q. Zhao, and W. Luo**, *"Chollet's Permanent Conjecture Through Order Six via Border Induction"*, Preprints.org, 31 Aug 2026, `doi:10.20944/preprints202608.2196.v1`, `https://www.preprints.org/manuscript/202608.2196`), completely resolving orders **$n = 7, 8, 9, 10$** with 100% exact rational, zero-floating-point, self-verifying certificates and a Lean 4.27.0 kernel-verified certificate suite.

### Relation to Prior Work
- **Unrestricted order-$n$ frontier:** Chollet (1982) and Bapat–Sunder (1985) posed the conjecture; Gregorac–Hentzel (1987) proved $n \le 3$; G. Hutchinson (2021, *Special Matrices* 9, `doi:10.1515/spma-2020-0126`) proved $n = 4$ (real PSD) and K. Rodtes (2024, `arXiv:2211.02839`) proved $n = 4$ (complex PSD); **Li–Zhao–Luo (31 Aug 2026, `doi:10.20944/preprints202608.2196.v1`, `https://www.preprints.org/manuscript/202608.2196`)** proved $1 \le n \le 6$ via single-border induction (of which Section 2 of `PROOF.md` gives a self-contained exposition). Our new contribution settles unrestricted complex Hermitian PSD orders **$n = 7, 8, 9, 10$**.
- **Complementary structural / low-rank results:** Sa-nguansin–Rodtes (Nov 2025, *LMA* 73(18), `doi:10.1080/03081087.2025.2588584`) treated annulus-restricted off-diagonals; Pant–Singh (`arXiv:2604.24192v3`, 21 Nov 2026) treated bipartite-support symmetric $Z$-matrices and one-point sums; Yicen Ma (`arXiv:2609.37461`, Sep 2026) proved quantitative bounds specifically for $\operatorname{rank}(A) \le 4$ ($n \ge 10$ and order-9 tight frames), noting orders 7–9 and unrestricted ranks remained open.

---

## Proof Overview

Every step of the proof is self-contained given Lieb's permanental inequality (1966) and uses **zero floating-point arithmetic**:

| Order $n$ | Small-Entry Regime ($r \le \varepsilon_n$) | Double-Border Regime ($r \in [r_{\mathrm{lo}}, 1)$) | Edge Case ($r = 1$) | Exact Certificates |
|---:|:---|:---|:---|:---|
| **$1\text{--}6$** | — | Single-border ($q \to q+1$) at $t = \sqrt{2}$ | included | $(m+1) \le 2^m \le (m+1)^2$ ($0 \le m \le 5$) |
| **$7$** | *(not needed)* | $5 \to 7$ on **$[0, 1]$** (1 quadratic piece) | $t = \tfrac{5}{3},\, M = \tfrac{54}{25}$ | **47** Sylvester/param minors (+ $k=0$ exact) |
| **$8$** | $2 \times 2$ Lieb on $[0, \tfrac{7}{20}]$ ($C_{aa} < \tfrac{2}{7}$) | $6 \to 8$ on **$[\tfrac{3}{10}, 1]$** (overlaps $[0.30, 0.35]$) | $t = \tfrac{5}{3},\, M = \tfrac{54}{25}$ | **63** Sylvester/param minors (`sub = 1`) |
| **$9$** | $2 \times 2$ Lieb on $[0, \tfrac{8}{25}]$ ($C_{aa} < \tfrac{2}{9}$) | $7 \to 9$ on **$[\tfrac{8}{25}, 1]$** (meets at $0.32$) | $t = \tfrac{5}{3},\, M = \tfrac{54}{25}$ | **79** Sylvester/param minors (`sub = 1`) |
| **$10$** | **$3 \times 3$ Triangle-Packing Lieb + Okumura Traceless Cubic SOS** on $[0, \tfrac{9}{25}]$ | **$8 \to 10$ on $[\tfrac{9}{25}, 1]$** via 3 **constant-$(t_1, t_2)$, linear-$\mu(r)$** pieces (max degree $\le 60$!) | $t = \tfrac{5}{3},\, M = \tfrac{54}{25}$ | **4** small-entry Bernstein polys (`sub = 1`) + **$3 \times 97 = 291$** Sylvester/param minors |

### Key Technical Innovations
1. **Two-Parameter Double-Border Induction ($q \to q + 2$):** Scales the two orthogonal eigendirections of a maximal $2 \times 2$ principal block $\begin{pmatrix} 1 & r \\ r & 1 \end{pmatrix}$ by two distinct parameters $(t_1(r), t_2(r))$ with $t_1, t_2 > 1$. The border operators on $\operatorname{Sym}^k(\mathbb{C}^2)$ decouple into even/odd symmetric tridiagonal blocks whose leading principal minors (after positive diagonal congruence) are pure univariate polynomials in $\mathbb{Q}[r]$ (no square roots). Using piecewise-constant $(t_1, t_2)$ and piecewise-linear $\mu(r)$ on $n = 10$ reduces the maximum $5 \times 5$ Sylvester minor degree from $300$ down to **$60$**.
2. **$3 \times 3$ Triangle-Packing Lieb + Okumura Traceless Cubic SOS Bound ($n = 10$):** At $n = 10$, the $2 \times 2$ matching Lieb bound saturates near $\varepsilon = 0.3110$, short of our double-border regime at $r = \frac{9}{25} = 0.36$. Replacing $2 \times 2$ matchings by uniform $[3, 3, 3, 1]$ triangle packings (with $2|abc| \le \frac{2\varepsilon}{3}(|a|^2 + |b|^2 + |c|^2)$, convex Jensen-exponential lower bound $R_2$, and 6-term alternating rational Taylor bound $L_6(M)$) paired with Okumura's (1974) sharp traceless cubic bound $\operatorname{tr}(X^3) \le \frac{n-2}{\sqrt{n(n-1)}} \|X\|_F^3$ (proved via an elementary 2-line SOS) and the cycle-index exponential formula pushes the small-entry threshold to $\varepsilon_{10} = \frac{9}{25} = 0.360$, cleanly meeting our double-border regime!
3. **Pure-Rational $r = 1$ Edge Case ($n = 7..10$):** Single-rank double border at $t = \frac{5}{3}, M = \frac{54}{25}$ closes the $r = 1$ equal-border-row case simultaneously for all $7 \le n \le 10$ with exact rational arithmetic (no $\sqrt{3}$ needed).

### Observed Schedule-Search Limits ($n = 11, 12$)

The table below records the exact $2 \times 2$ matching Lieb root alongside the observed reach of our initial numerical schedule search (not proved universal lower bounds over all admissible double-border schedules or block-Lieb refinements):

| Order $n$ | $2 \times 2$ Lieb $\varepsilon$ | Block-Lieb + SOS (initial search) | Double-Border $r$ (initial search) | $r = 1$ Single-Rank | Status / Remaining Gap |
|---:|---:|---:|---:|:---:|:---|
| **$10$** | $0.3110$ | $0.3612$ | $0.3573$ | Closes ($t = \tfrac{5}{3}$) | **CLOSED** (certified seam at $0.36$) |
| **$11$** | $0.2863$ | $0.3445$ | $0.4181$ | Closes ($t = 1.56$) | **Open** (refined gap $\subseteq (0.345, 0.417)$, width $\le 0.072$) |
| **$12$** | $0.2771$ | $0.3326$ | $0.4585$ | Closes ($t = 1.52$) | **Open** (refined DB reaches $0.457$) |

Targeted rational schedule refinement improves slightly on every initial search threshold for $8 \le n \le 12$ (valid double-border schedules extend down to $r = 0.192, 0.294, 0.356, 0.417, 0.457$ respectively, and $[3,3,3,2]$ triangle-packing reaches $\varepsilon = \frac{69}{200} = 0.345$ at $n = 11$, narrowing the uncertified $n = 11$ gap to a subset of $(0.345, 0.417)$), while still leaving $n = 11, 12$ open. Closing $n \ge 11$ naturally points toward anisotropic $3$-parameter triple-border induction ($q \to q + 3$) or sharper block-Lieb / permanental cycle bounds.

---

## Reproducibility & Package Contents

| File | Purpose |
|:---|:---|
| `PROOF.md` | Complete, self-contained publication-grade mathematical proof for $1 \le n \le 10$ and observed schedule-search limits for $n = 11, 12$. |
| `prove_chollet_through_10.py` | Standalone zero-floating-point exact rational (`fractions.Fraction`) certifier for ALL $1 \le n \le 10$ (Python 3 stdlib only, zero external dependencies). Certifies all **480** double-border checks (**438** Sylvester minors + **42** scalar Schur/Loewner checks), all **4** $n=10$ small-entry Bernstein polynomials, and all integer/rational Lieb & edge-case checks in **6.0 s** with independent Bernstein-to-monomial re-expansion self-checks. |
| `exact_proof_log.txt` | Full verbatim verification transcript of `prove_chollet_through_10.py`. |
| `audit_chollet_through_10.cpp` | Independent C++20 **empirical floating-point diagnostic** (separate from the exact proof) testing intermediate matrices, Schur complements, Loewner inequalities, Lieb bounds, traceless Frobenius spectral bounds, and double-border spectral bounds across **7,000** random and boundary complex Hermitian PSD matrices at $n = 7, 8, 9, 10$ (exits `0` with 0 violations, `1` on any violation). |
| `CholletCertificates.lean` | Self-contained, zero-import (`Init` only, no Mathlib), `sorry`-free pure Lean 4 formalization **kernel-verified under `leanprover/lean4:v4.27.0`** (`exit 0`, 0 errors, 0 warnings, 0 escape tokens; 49 named theorems incl. private lemmas: 23 zero-axiom and 26 `[propext]`-only). Uses zero-GCD pure-integer `IPoly` arithmetic and $O(k)$ `combFast` to kernel-prove `bernsteinSum_pos` plus all prerequisite, small-entry, and 207/480 double-border certificates (see exact scope boundary below). |

### How to Run

1. **Exact Rational Proof Verification (Python 3 stdlib only, ~6 seconds):**
   ```bash
   python3 prove_chollet_through_10.py
   ```
2. **Independent C++20 Empirical Floating-Point Diagnostic (~2 seconds):**
   ```bash
   c++ -O3 -std=c++20 audit_chollet_through_10.cpp -o audit_chollet_through_10
   ./audit_chollet_through_10
   ```
3. **Pure Lean 4 Kernel Verification (verified under `leanprover/lean4:v4.27.0`, ~24 seconds):**
   ```bash
   lean CholletCertificates.lean
   ```

### Exact Formal Verification Scope Boundary
To keep verification boundaries strictly transparent:
- **Kernel-verified in `leanprover/lean4:v4.27.0` (`exit 0`, 0 errors, 0 warnings, 0 `sorry`/`axiom`/`native_decide`/`partial`; across all 49 named theorems incl. private lemmas, 23 use zero axioms and 26 depend only on `[propext]`):**
  - Standalone rational positivity lemma `bernsteinSum_pos` proved by structural induction on `Nat`;
  - All prerequisite and small-entry certificates: `combFast_eq_comb_le10`, $n = 1..6$ single-border, $r = 1$ ($n = 7..10$), $n = 8, 9$ Lieb matchings, ALL 4 $n = 10$ small-entry Bernstein pieces + constants + exact divisibility of `P_int10`, and $n = 7, k = 0$ identities;
  - **207 / 480** exact rational/integer double-border checks via `by decide`: all 42 Schur/Loewner scalar parameter checks ($n = 7..10$), all 135 $n = 10$ Lower Sylvester minors ($k = 0..8$), and 30 $n = 10$ Upper Sylvester minors ($k = 0..3$).
- **Certified in zero-floating-point Python (`prove_chollet_through_10.py`, 6.00 s) + independent Möbius–Descartes & Sturm audit (and encoded as the unproved executable Boolean `verifyAllDoubleBorderThrough10 : Bool` in Lean):**
  - Remaining **273 / 480** double-border checks (all 273 remaining Sylvester minors out of 438 minors + 42 scalar checks: $n = 10$ Upper $k = 4..8$, 105 minors of degree $\le 60$; $n = 7$ L/U $k = 1..5$, 40 minors deg $\le 126$; $n = 8$ L/U $k = 0..6$, 56 minors deg $\le 184$; $n = 9$ L/U $k = 0..7$, 72 minors deg $\le 224$).
- **Formal bridge note & human-audited analytical reduction:**
  - Neither the standalone rational lemma `bernsteinSum_pos` nor the unproved Boolean `verifyAllDoubleBorderThrough10` is formally linked inside Lean to real-interval positivity of `IPoly.certifyPositive` or to complex matrix permanents. The complex matrix permanent symmetric-tensor decomposition ($\operatorname{Sym}^k(\mathbb{C}^2)$), Schur complements, Lieb's permanental inequality (1966), $3 \times 3$ triangle-packing Jensen–exponential lower bound, Okumura's (1974) traceless cubic SOS bound, and Sylvester's criterion reside in `PROOF.md` (and are empirically sanity-checked in double precision across 7,000 complex PSD matrices by `audit_chollet_through_10.cpp`).
