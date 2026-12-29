# Preprint 63 — Exact Unoriented Colored Interval Ukkonen Theory, Re-Entrant $\delta$-Coalescence Phase Oscillations, and Two-Color Homometric Sets

**Author:** Jon McBee (`jon@coracle.us`, Independent Researcher — Coracle, ORCID `0009-0000-7524-4470`)  
**Date:** December 28, 2026  
**Target Journal:** *Journal of Computational Biology* — Research Article  
**Companion Computational & Formal Package:** [`../../compbio/05-coalescent-homometric-graphs/`](../../compbio/05-coalescent-homometric-graphs/)

## Live Zenodo Publication
- **Concept DOI (all versions):** `10.5281/zenodo.25732377` ([https://doi.org/10.5281/zenodo.25732377](https://doi.org/10.5281/zenodo.25732377))
- **Version 1.0 DOI (latest):** `10.5281/zenodo.25732378` ([https://doi.org/10.5281/zenodo.25732378](https://doi.org/10.5281/zenodo.25732378)) — [record](https://zenodo.org/records/25732378)
- **License:** CC BY 4.0

## Files & Verified Checksums
| Version | File | Size (bytes) | MD5 | SHA-256 |
|---|---|---:|---|---|
| v1.0 | `mcbee-2026-coalescent-interval-ukkonen-homometry.pdf` | 313,644 | `ef75eb9b1482634b255735d7351e5d88` | `75e28eebf5d2d2820e81b2e34c323f3e01d1a550d8600ecb878fa2f31de99f6a` |
| v1.0 | `mcbee-2026-coalescent-interval-ukkonen-homometry-verify.zip` | 137,009 | `cadc5489ddacc1dd58067250d625b205` | `242ded2bd092be28e6754757a0706a2ed68101421f84f5ae312179e75d4074e1` |

---

## Contents

- [`manuscript.tex`](manuscript.tex) / [`manuscript.pdf`](manuscript.pdf) — Complete *Journal of Computational Biology* Research Article manuscript featuring three native Okabe–Ito vector TikZ figures and full proofs of Window–Sub-Barcode Duality (Theorem 2.1), the Exact Unoriented Colored Interval Ukkonen Theorem (Theorem 2.2), Negative-Evidence Resolution (Proposition 2.3), Re-Entrant $\delta$-Coalescence Phase Oscillations & Core-Symmetrization Drops (Theorems 3.1–3.2), and Multicolor / $\delta$-Coalescent / $\delta$-Quantized Homometric Point Sets (Theorems 4.1–4.3).
- [`cover_letter.md`](cover_letter.md) — Editorial submission cover letter addressed to the Editor-in-Chief of *Journal of Computational Biology*.
- [`reproduce.sh`](reproduce.sh) — One-command end-to-end reproduction script compiling and running all four C++20 solvers (`probe_a_ukkonen.cpp`, `probe_b_nonmonotone.cpp`, `probe_c_homometric.cpp`, `probe_bc_deep.cpp`), executing the independent zero-code-reuse Python `fractions.Fraction` verification suite (`verify_coalescent_assembly.py`), checking the zero-Mathlib Lean 4.33.1 formalization (`CoalescentAssembly.lean`, 861 LOC, `0 sorry`), and compiling `manuscript.pdf` via `tectonic`.

## Quick Verification

```bash
bash preprints/63-coalescent-interval-ukkonen-homometry/reproduce.sh
```

## Journal Submission Package

Upload-ready editorial submission package for ***Journal of Computational Biology* (Mary Ann Liebert, Inc. — Original Research Article)**:
- Submission folder: [`jcb_submission/`](jcb_submission/) (`jcb_manuscript.tex`, `jcb_manuscript.pdf`, `cover_letter.md`, `cover_letter.tex`, `cover_letter.pdf`, `submission_checklist.md`)
- Upload-ready archive: [`jcb_submission.zip`](jcb_submission.zip)
