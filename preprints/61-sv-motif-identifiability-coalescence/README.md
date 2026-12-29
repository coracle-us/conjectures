# Preprint 61 — Exact Combinatorial $(\delta,\varepsilon)$-Identifiability of Structural Variants and Optimal Multi-Color Motif Panel Design Under Optical Coalescence

**Author:** Jon McBee (`jon@coracle.us`, Independent Researcher — Coracle, ORCID `0009-0000-7524-4470`)  
**Date:** December 28, 2026  
**Target Journal:** *Bioinformatics* (Oxford University Press) — Original Paper, Genome Analysis  
**Companion Computational & Formal Package:** [`../../compbio/03-sv-motif-identifiability/`](../../compbio/03-sv-motif-identifiability/)

## Live Zenodo Publication
- **Concept DOI (all versions):** `10.5281/zenodo.25732269` ([https://doi.org/10.5281/zenodo.25732269](https://doi.org/10.5281/zenodo.25732269))
- **Version 1.0 DOI (latest):** `10.5281/zenodo.25732270` ([https://doi.org/10.5281/zenodo.25732270](https://doi.org/10.5281/zenodo.25732270)) — [record](https://zenodo.org/records/25732270)
- **License:** CC BY 4.0

## Files & Verified Checksums
| Version | File | Size (bytes) | MD5 | SHA-256 |
|---|---|---:|---|---|
| v1.0 | `mcbee-2026-sv-motif-identifiability-coalescence.pdf` | 309,544 | `4db7a869bffd17ce4315b7c50b0e6dca` | `8fa6a70b533fd878fb0a3dcf8895e08a048ce3f226cf5259b41084b74df91743` |
| v1.0 | `mcbee-2026-sv-motif-identifiability-coalescence-verify.zip` | 5,001,986 | `8c6a744a5536c4b6d70223beffe9541c` | `aa8d76a29819e74dec65b28bdfeb1faa3563e53a2efd22e7f1a43c9a63256beb` |

---

## Contents

- [`manuscript.tex`](manuscript.tex) / [`manuscript.pdf`](manuscript.pdf) — Full *Bioinformatics*-formatted manuscript with three native Okabe–Ito vector TikZ figures.
- [`cover_letter.md`](cover_letter.md) — Editorial submission cover letter for *Bioinformatics* (Genome Analysis Associate Editor).
- [`reproduce.sh`](reproduce.sh) — One-command end-to-end reproduction script compiling both C++20 engines (`fuzz_sv_theorems.cpp`, `solve_motif_ilp.cpp` with `-Wall -Wextra -Werror`), running the $1.6 \times 10^6$-trial `__int128` fuzzer, executing the independent zero-code-reuse Python `fractions.Fraction` verifier and brute-force $0.00\%$-gap ILP auditor (`verify_sv_theory.py`), running the public `T2T-CHM13v2.0` / GIAB `HG002` runner self-test (`benchmark_public_t2t_giab.py --self-test`), checking all Lean 4.33.1 theorems in `SVIdentifiability.lean` (`0 sorry`, `0 native_decide`), and rebuilding `manuscript.pdf` via `tectonic`.

## Quick Verification

```bash
bash preprints/61-sv-motif-identifiability-coalescence/reproduce.sh
```

## Journal Submission Package

Upload-ready editorial submission package for ***Bioinformatics* (Oxford University Press — Original Paper, Genome Analysis)**:
- Submission folder: [`bioinformatics_submission/`](bioinformatics_submission/) (`manuscript.tex`, `manuscript.pdf`, `cover_letter.md`, `cover_letter.tex`, `cover_letter.pdf`, `submission_checklist.md`)
- Upload-ready archive: [`bioinformatics_submission.zip`](bioinformatics_submission.zip)
