# Preprint 62 — Shortest Double-Stranded Sequences Covering All Spaced $k$-mers: Strand-Projection Duality, Parity Obstructions, and Palindrome-Barrier Collapse

**Author:** Jon McBee (`jon@coracle.us`, Independent Researcher — Coracle, ORCID `0009-0000-7524-4470`)  
**Date:** December 28, 2026  
**Target Journal:** *Journal of Computational Biology* (Mary Ann Liebert, Inc.) — Research Article  
**Companion Computational & Formal Package:** [`../../compbio/04-spaced-seed-rc-debruijn/`](../../compbio/04-spaced-seed-rc-debruijn/)

## Live Zenodo Publication
- **Concept DOI (all versions):** `10.5281/zenodo.25732365` ([https://doi.org/10.5281/zenodo.25732365](https://doi.org/10.5281/zenodo.25732365))
- **Version 1.0 DOI (latest):** `10.5281/zenodo.25732366` ([https://doi.org/10.5281/zenodo.25732366](https://doi.org/10.5281/zenodo.25732366)) — [record](https://zenodo.org/records/25732366)
- **License:** CC BY 4.0

## Files & Verified Checksums
| Version | File | Size (bytes) | MD5 | SHA-256 |
|---|---|---:|---|---|
| v1.0 | `mcbee-2026-spaced-seed-double-stranded-debruijn.pdf` | 282,941 | `7ea0e676b8bc24f10eafdd3725ec2cc5` | `bb02ae49f654c897a057f17053ffb692ef5e6e81d9fe298cc01985f289c3f175` |
| v1.0 | `mcbee-2026-spaced-seed-double-stranded-debruijn-verify.zip` | 105,896 | `4738cee89a8753ea2ea155593bf38b4b` | `4849d1f73b8f2cec4891427636faabf63c1dcaf5c306822a14b79a32b432c806` |

---

## Contents

- [`manuscript.tex`](manuscript.tex) / [`manuscript.pdf`](manuscript.pdf) — Full *Journal of Computational Biology* Research Article manuscript with single-paragraph JCB abstract, keywords, complete theorem proofs, four exact master tables, and three native Okabe–Ito vector TikZ figures.
- [`cover_letter.md`](cover_letter.md) — Submission cover letter addressed to the Editor-in-Chief, *Journal of Computational Biology*.
- [`reproduce.sh`](reproduce.sh) — One-command end-to-end reproduction script compiling the C++20 exact/SA search engine (`spaced_rc_search.cpp`), running the six-suite zero-code-reuse pure-stdlib Python verifier (`verify_spaced_rc.py`), checking `SpacedSeedRC.lean` (`712 LOC`, `0 sorry`, `0 native_decide`) under Lean 4.33.1 when available, and rebuilding `manuscript.pdf` via `tectonic`.

## Quick Verification

```bash
bash preprints/62-spaced-seed-double-stranded-debruijn/reproduce.sh
```

## Journal Submission Package

Upload-ready editorial submission package for ***Journal of Computational Biology* (Mary Ann Liebert, Inc. — Original Research Article)**:
- Submission folder: [`jcb_submission/`](jcb_submission/) (`jcb_manuscript.tex`, `jcb_manuscript.pdf`, `cover_letter.md`, `cover_letter.tex`, `cover_letter.pdf`, `submission_checklist.md`)
- Upload-ready archive: [`jcb_submission.zip`](jcb_submission.zip)
