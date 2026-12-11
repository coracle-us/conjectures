# Preprint 18: Exact $(S_p \times S_q) \times C_2^r$ Wedderburn Reduction and Symbolic Facial Reduction for Marcus's Block-Permanent Inequality ($m = 3, 4, 5$)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25104282.svg)](https://doi.org/10.5281/zenodo.25104282)

**Author:** Jon McBee (Independent Researcher, Coracle · `jon@coracle.us` · ORCID [`0009-0000-7524-4470`](https://orcid.org/0009-0000-7524-4470))  
**Zenodo Preprint DOI (`v1.0`):** [`10.5281/zenodo.25104282`](https://doi.org/10.5281/zenodo.25104282) ([Zenodo Record](https://zenodo.org/records/25104282)) · **Concept DOI:** [`10.5281/zenodo.25104281`](https://doi.org/10.5281/zenodo.25104281)  
**License:** CC BY 4.0

## Overview

This preprint develops an exact two-stage $(S_p \times S_q) \times C_2^r$ Wedderburn block-diagonalization and automated symbolic/algebraic facial reduction pipeline over $\mathbb{Q}(\sqrt{2}, \sqrt{3}, \sqrt{5})$ for the Walled-Brauer–Schur (`WB-Schur`) SDP hierarchy applied to Marcus's $(m, 2)$ block-permanent inequality $P_m(A) := \operatorname{per}(A) - d_{\mathbf{1}}^{C_2 \wr S_m}(A) \ge 0$ for $m \in \{3, 4, 5\}$ ($171$, $1{,}995$, and $28{,}976$ matching orbits).

### Prior-Art Boundary
- Marcus's $(m,2)$ block-permanent inequality is prior-proved and Lean-verified for $m \le 4$ (and $m = 5, k \ge 3$) by Tubbenhauer (`arXiv:2611.22058`).
- **Open $m = 5, k = 2$ ($K_{9,9}$, $28{,}976$ orbits) remains open:** our $m = 5$ results are presented strictly as scalable Wedderburn + exact `Zero-RHS` facial-reduction computational benchmarks and dual cross-audits.

## Main Results

1. **Exact Weyl-Certified Proof for $m = 3$ ($K_{5,5}$, $171$ orbits):**
   - Two automated RREF + radical-snapping facial reduction rounds (`0.12s`) compress `m3.sdp` from $195$ blocks ($426$ dims, $882$ `svec`) to **$30$ blocks ($74$ dims, $162$ `svec`, $\operatorname{rk}(A_{\mathrm{sym}}) = 51$)**, unlocking strict Slater interiority $t^* = +1.07420040 \times 10^{-4}$ ($\|A_{\mathrm{red}} x - c\|_2 = 1.329 \times 10^{-16}$).
   - Rigorous Weyl perturbation margin in exact integer $c_{\mathrm{orig}}$ units: $\lambda_{\min}(X_q) = +0.21385385$ vs. max block repair $1.334 \times 10^{-14}$ (**$1.603 \times 10^{13}\times$ safety margin**; $2.751 \times 10^{5}\times$ at $D = 10^6$ rational rounding).
2. **Exact `Clarabel` Two-Step Farkas Hierarchy at $m = 4$ ($K_{7,7}$, $1{,}995$ orbits) & First-Order Warning:**
   - Stage-1 `Zero-RHS` FR + `Clarabel` exposes exact two-step Farkas gaps across incomplete subset selections: `m4_j3` ($-3.688 \times 10^{-5}$) $\to$ `m4_cross` ($-2.577 \times 10^{-7}$, `gap = 7.79e-15`) $\to$ `m4_all` ($-2.365 \times 10^{-7}$, `gap = 3.24e-15`) $\to$ `m4_full dim<=50` ($-5.981 \times 10^{-8}$, `gap = 5.95e-15`).
   - Proves that `SCS`'s sub-integer residual on `m4_all` ($\max|Ax_+ - c| = 0.4232 < 0.5$) masked a real $2.365 \times 10^{-7}$ Farkas obstruction caused by omitting the two $J$-orbit pairs $\{1,2,3\}$ and $\{1,3,5\}$. Adding them (`m4_full.sdp`, $2{,}194$ blocks) destroys `m4_all`'s Farkas ray across $125$ blocks ($\lambda_{\min} = -0.1633$).
3. **Full-Coverage $m = 5$ ($K_{9,9}$, $28{,}976$ Orbits) Wedderburn Benchmarks:**
   - Preserving row-orthogonality $AA^T = \operatorname{diag}(\mathrm{cnt}_o)$ enables `SCS QDLDL --no-normalize` to achieve $\|Ax_+ - c\|_2 = 3.041 \times 10^{-6}$ ($\max_{\mathrm{PSD}} = 31.99$ vs. $\|c\|_2 = 4.090 \times 10^7$).
   - Stage-1 `Zero-RHS` FR kills $472$ exact boundary directions across $366$ blocks ($40$ non-coordinate) with `0.000e+00` snapping error.

## Files

- [`main.tex`](main.tex) — Complete `amsart` manuscript.
- [`main.pdf`](main.pdf) — Compiled PDF.
- [`src/solve_f3_wb_wedderburn.c`](src/solve_f3_wb_wedderburn.c) — Exact $(S_p \times S_q) \times C_2^r$ Wedderburn engine, 8-thread ADMM, dual auditor, and `.sdp` exporter.
- [`src/symbolic_fr_cert.py`](src/symbolic_fr_cert.py) — Exact `Zero-RHS` exposing cone, RREF + $\mathbb{Q}(\sqrt{2},\sqrt{3},\sqrt{5})$ radical-snap FR, Weyl certifier, and stabilized `SCS` polish.
- [`src/verify_wedderburn_conic.py`](src/verify_wedderburn_conic.py) — Independent `Clarabel` / `SCS` verifier with strictly-PSD projections.
- [`src/facial_reduction_cert.py`](src/facial_reduction_cert.py) — Spectral rank-gap and coordinate-submatrix reduction diagnostics.
- [`certs/m3_sym_fr.npz`](certs/m3_sym_fr.npz) — Exact $30$-block symbolic FR & strict-Slater certificate state for $m = 3$.

## Reproducibility

```sh
# 1. Compile the Wedderburn C engine (macOS Accelerate / LAPACK)
gcc -O3 -Wall -Wextra -Werror -Wno-deprecated-declarations -framework Accelerate \
  src/solve_f3_wb_wedderburn.c -o /tmp/wb_marcus

# 2. Export m=3, m=4 (complete 10-orbit m4_full), and m=5 .sdp systems
/tmp/wb_marcus 3 120 0 0 9 0 120 - - /tmp/m3.sdp
/tmp/wb_marcus 4 100000 0 63 9 0 100000 - - /tmp/m4_full.sdp
/tmp/wb_marcus 5 6000 0 64 9 2 1200 - - /tmp/m5_j4_0123.sdp

# 3. Verify m=3 symbolic FR + Weyl certification (standalone)
uv run --offline --with clarabel --with scipy python3 src/symbolic_fr_cert.py full-symbolic-fr /tmp/m3.sdp --save /tmp/m3_fr.npz
uv run --offline --with clarabel --with scipy python3 src/symbolic_fr_cert.py certify-exact /tmp/m3.sdp certs/m3_sym_fr.npz

# 4. Run m=4 / m=5 Stage-1 Zero-RHS FR & SCS QDLDL --no-normalize checks
uv run --offline --with clarabel --with scipy python3 src/symbolic_fr_cert.py zero-rhs-reduce /tmp/m4_full.sdp
uv run --offline --with clarabel --with scs --with scipy python3 src/verify_wedderburn_conic.py /tmp/m5_j4_0123.sdp --solver scs --no-normalize --tol 1e-8 --max-iters 3000

# 5. Rebuild PDF
/opt/homebrew/bin/tectonic main.tex
```
