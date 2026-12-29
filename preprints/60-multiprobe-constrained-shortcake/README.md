# Preprint 60 — Exact Bounded-Length Multi-Probe and Biochemically Constrained Double-Stranded $k$-mer Library Design

**Author:** Jon McBee (`jon@coracle.us`, Independent Researcher — Coracle, ORCID `0009-0000-7524-4470`)  
**Date:** December 28, 2026  
**Target Journal:** *Bioinformatics* (Oxford University Press) — Original Paper, Sequence Analysis  
**Companion Computational & Formal Package:** [`../../compbio/02-multiprobe-shortcake/`](../../compbio/02-multiprobe-shortcake/)

## Live Zenodo Publication
- **Concept DOI (all versions):** `10.5281/zenodo.25732252` ([https://doi.org/10.5281/zenodo.25732252](https://doi.org/10.5281/zenodo.25732252))
- **Version 1.0 DOI (latest):** `10.5281/zenodo.25732253` ([https://doi.org/10.5281/zenodo.25732253](https://doi.org/10.5281/zenodo.25732253)) — [record](https://zenodo.org/records/25732253)
- **License:** CC BY 4.0

## Files & Verified Checksums
| Version | File | Size (bytes) | MD5 | SHA-256 |
|---|---|---:|---|---|
| v1.0 | `mcbee-2026-multiprobe-constrained-shortcake.pdf` | 306,954 | `4bc74b7e61c8dcd70ca7d2a919f747da` | `207cf033d2b207280bd7d6f685d4b36ec4f2f709b58dcb41ce50e5ef62914541` |
| v1.0 | `mcbee-2026-multiprobe-constrained-shortcake-verify.zip` | 9,879,191 | `8d666ad300b8b19af1f7dcf6ff4690bc` | `88bd0ce3333e93114d94bd6a0d6cdfd6138eb8b1f5bfab0a6d4120609bac09e7` |

---

## Contents

- [`manuscript.tex`](manuscript.tex) / [`manuscript.pdf`](manuscript.pdf) — Full *Bioinformatics*-formatted manuscript with three native Okabe–Ito vector TikZ figures, complete rigorous proofs of Generalized $\operatorname{rc}$-Eulerian Halving with Fixed Vertices, Closed-Form Palindrome Imbalance $I_q(2m) = q^m - q$, and Unified Endpoint-Absorption Blossom Reduction, and four benchmark tables.
- [`cover_letter.md`](cover_letter.md) — Editorial submission cover letter for *Bioinformatics* (Sequence Analysis Associate Editor).
- [`reproduce.sh`](reproduce.sh) — End-to-end reproduction script compiling the exact C++20 solver (`multiprobe_solver.cpp`, `-Wall -Wextra -Werror`), running the independent zero-code-reuse pure-Python verifier (`verify_multiprobe.py`) across all $82$ unconstrained benchmarks, $9$ small-$N$ transition curves, and $40$ biochemically constrained dsDNA sequence files (`138` sequence files total: `77` unconstrained bounded-length + `21` small-$N$ witnesses + `40` constrained circular/bounded), checking `MultiProbeHalving.lean` (`709` LOC, `0 sorry`, `0 native_decide`) in Lean 4.33.1, and compiling `manuscript.pdf` via `tectonic`.

## Quick Verification

```bash
bash preprints/60-multiprobe-constrained-shortcake/reproduce.sh
```

*(Pass `--regenerate` to re-run `/tmp/multiprobe_solver` from scratch before running `verify_multiprobe.py`, regenerating all `138` DNA and binary sequence files in ~55 seconds.)*

## Journal Submission Package

Upload-ready editorial submission package for ***Bioinformatics* (Oxford University Press — Original Paper, Sequence Analysis)**:
- Submission folder: [`bioinformatics_submission/`](bioinformatics_submission/) (`manuscript.tex`, `manuscript.pdf`, `cover_letter.md`, `cover_letter.tex`, `cover_letter.pdf`, `submission_checklist.md`)
- Upload-ready archive: [`bioinformatics_submission.zip`](bioinformatics_submission.zip)
