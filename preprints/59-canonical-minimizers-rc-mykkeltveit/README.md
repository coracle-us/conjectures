# Preprint 59 — Canonical Minimizers Can Beat Every Forward Minimizer at Even $k$: Exact Rational Optima, Tie-Breaking Parity, and the Reverse-Complement Decycling Dichotomy

**Author:** Jon McBee (`jon@coracle.us`, Independent Researcher — Coracle, ORCID `0009-0000-7524-4470`)  
**Date:** December 28, 2026 (Version 2.0)  
**Target Journal:** *Bioinformatics* (Oxford University Press) — Original Paper, Sequence Analysis  
**Companion Computational & Formal Package:** [`../../compbio/01-canonical-minimizers/`](../../compbio/01-canonical-minimizers/)

## Live Zenodo Publication
- **Concept DOI (all versions):** `10.5281/zenodo.25732235` ([https://doi.org/10.5281/zenodo.25732235](https://doi.org/10.5281/zenodo.25732235))
- **Version 2.0 DOI (latest):** `10.5281/zenodo.25738376` ([https://doi.org/10.5281/zenodo.25738376](https://doi.org/10.5281/zenodo.25738376)) — [record](https://zenodo.org/records/25738376)
- **Version 1.0 DOI:** `10.5281/zenodo.25732236` ([https://doi.org/10.5281/zenodo.25732236](https://doi.org/10.5281/zenodo.25732236)) — [record](https://zenodo.org/records/25732236)
- **License:** CC BY 4.0

## Files & Verified Checksums
| Version | File | Size (bytes) | MD5 | SHA-256 |
|---|---|---:|---|---|
| **v2.0** | `mcbee-2026-canonical-minimizers-rc-mykkeltveit.pdf` | 299,774 | `35870de1b17b5581c50fd44a59eb38f3` | `d5b226bb61139d2688494eaa378f9f873e02adfee49e13165da0b2638ad124b5` |
| **v2.0** | `mcbee-2026-canonical-minimizers-rc-mykkeltveit-verify.zip` | 512,457 | `389645b5e7d504b0e929e7b97517079b` | `fdcd070351cad770aa58066238905594d1565fc6527ecf9ef30814161bf43d5e` |
| v1.0 | `mcbee-2026-canonical-minimizers-rc-mykkeltveit.pdf` | 289,205 | `ec42b3810f2ec8b98f2200b4ac903b08` | `3483be45a48313190a94bc46c7862dd1a4c074bba6640ae16aa48157f9ff849c` |
| v1.0 | `mcbee-2026-canonical-minimizers-rc-mykkeltveit-verify.zip` | 140,188 | `8069eace10c747f6d474c1faa1ee93d7` | `1541b25daaa94191fda564bb2b9a98175af251bde5ecff4ae3e0319496d9b81f` |

---

## Contents

- [`manuscript.tex`](manuscript.tex) / [`manuscript.pdf`](manuscript.pdf) — Full *Bioinformatics*-formatted Version 2.0 manuscript with three native vector TikZ figures, including Theorem 3.3 (`CanonicalForwardObstruction.canonical_forward_kille_obstruction`) and exact single-stranded DNA forward attainment at $(3, 4)$ ($439/1024$) and $(3, 19)$ ($3198579280805/8796093022208$).
- [`cover_letter.md`](cover_letter.md) — Editorial submission cover letter for *Bioinformatics* (Sequence Analysis Associate Editor).
- [`bioinformatics_submission/`](bioinformatics_submission/) & [`bioinformatics_submission.zip`](bioinformatics_submission.zip) — Ready-to-upload ScholarOne *Bioinformatics* submission bundle (`manuscript.pdf`, `manuscript.tex`, `cover_letter.pdf`, `cover_letter.tex`, `cover_letter.md`, `submission_checklist.md`).
- [`reproduce.sh`](reproduce.sh) — One-command end-to-end reproduction script compiling all four C++20 solvers (`probe_canonical_density.cpp`, `probe_rc_mykkeltveit.cpp`, `probe_deep_extensions.cpp`, `dna_forward_kille/solve_dna_n22_mincut.cpp`), running both zero-code-reuse Python `fractions.Fraction` verifiers (`verify_independent.py` Suites 1–6 and `dna_forward_kille/verify_dna_forward_kille.py` Gates 1–4), checking all 11 Lean 4.33.1 theorems across `CanonicalMinimizers.lean` and `CanonicalForwardObstruction.lean` (`[propext, Quot.sound]`, `0 sorry`, `0 native_decide`), and rebuilding `manuscript.pdf` via `tectonic`.

## Quick Verification

```bash
bash preprints/59-canonical-minimizers-rc-mykkeltveit/reproduce.sh
```
