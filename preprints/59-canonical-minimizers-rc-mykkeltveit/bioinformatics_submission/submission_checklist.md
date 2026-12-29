# *Bioinformatics* (Oxford University Press) — ScholarOne Submission Checklist

**Portal:** `https://mc.manuscriptcentral.com/bioinformatics`  
**Subject Area:** Sequence Analysis  
**Publisher:** Oxford University Press (OUP)  
**Article Type:** Original Paper  
**Target Title:** *Canonical Minimizers Can Beat Every Forward Minimizer at Even $k$: Exact Rational Optima, Tie-Breaking Parity, and the Reverse-Complement Decycling Dichotomy*

---

## 1. Pre-Upload Author Actions (Please Confirm Before Submitting)
- [x] **Affiliation set to independent:** Listed cleanly as `Independent Researcher (Coracle)` across manuscript, cover letter, and Zenodo v2.0 metadata (`ORCID: 0009-0000-7524-4470`).
- [x] **Zenodo v2.0 published & MD5/SHA-256 verified:**
  - **Concept DOI (all versions):** `10.5281/zenodo.25732235` (<https://doi.org/10.5281/zenodo.25732235>)
  - **Version 2.0 DOI (latest):** `10.5281/zenodo.25738376` (<https://doi.org/10.5281/zenodo.25738376>)
  - **Version 1.0 DOI:** `10.5281/zenodo.25732236` (<https://doi.org/10.5281/zenodo.25732236>)
- [ ] **Select Sequence Analysis Associate Editor** in ScholarOne portal dropdown (recommended Sequence Analysis AEs: **Prof. Yann Ponty**, CNRS / École Polytechnique; or **Prof. Christina Boucher**, University of Florida).
- [ ] **Verify institutional email addresses for Suggested Reviewers** in ScholarOne directory:
  1. **Dr. Guillaume Marçais** (Carnegie Mellon University — `$k$-nonical space`, *Bioinformatics* 2024; minimizers & universal hitting sets)
  2. **Dr. Ragnar Groot Koerkamp** (ETH Zürich — Kille *et al.* forward density bounds, *Bioinformatics* 2025; mod-minimizers & innermost canonical tie-breaking)
  3. **Dr. Yaron Orenstein** (Bar-Ilan University — `DOCKS`, decycling-set minimizers, and `OptMini`)
  4. **Dr. Todd J. Treangen** (Rice University — senior author of Kille *et al.*, *Bioinformatics* 2025)

---

## 2. File-by-File Upload Mapping (ScholarOne)

| ScholarOne Designation | Local File Path | Notes |
|---|---|---|
| Cover Letter | `bioinformatics_submission/cover_letter.pdf` (source: `cover_letter.tex` / `cover_letter.md`) | Single-page PDF addressed to Associate Editor, Sequence Analysis; cites Zenodo Version 2.0 DOI `10.5281/zenodo.25738376` & Concept DOI `10.5281/zenodo.25732235` |
| Main Document — PDF (for peer review) | `bioinformatics_submission/manuscript.pdf` | Standalone OUP *Bioinformatics* Original Paper (13 pages) with structured abstract and 3 native Okabe–Ito vector TikZ figures |
| Main Document — LaTeX Source | `bioinformatics_submission/manuscript.tex` | Self-contained single-file LaTeX source (zero external image files required; compiles via `tectonic` / `pdflatex` with zero `Overfull \hbox` warnings) |
| Supplementary Code & Data Archive | Zenodo Version 2.0 DOI `10.5281/zenodo.25738376` (Concept DOI `10.5281/zenodo.25732235`) | `CanonicalMinimizers.lean` (`443` LOC) + `CanonicalForwardObstruction.lean` (`360` LOC; `11` zero-Mathlib theorems, `0 sorry`), four C++20 solvers, two zero-code-reuse Python `Fraction` verifiers, and exact DNA/binary certificates |

---

## 3. OUP *Bioinformatics* Policy, Formatting & Reproducibility Checks
- [x] **Structured Abstract (4 mandatory OUP headings):** `Motivation`, `Results`, `Availability and implementation`, and `Contact` (`jon@coracle.us`).
- [x] **Availability and implementation:** Permanent open-source links to GitHub (`https://github.com/coracle-us/conjectures` under `compbio/01-canonical-minimizers/` and `preprints/59-canonical-minimizers-rc-mykkeltveit/`) and Zenodo (`10.5281/zenodo.25732235` / `10.5281/zenodo.25738376`) under MIT / CC BY 4.0 licenses.
- [x] **Self-contained vector figures:** All 3 figures (`fig:crossover`, `fig:rcmds`, `fig:dna`) are native TikZ vector graphics using the Okabe–Ito colorblind-safe palette, with zero raster artifacts.
- [x] **Formal & empirical verification:** Both `CanonicalMinimizers.lean` and `CanonicalForwardObstruction.lean` compile under `leanprover/lean4:v4.33.1` with `0 sorry`, `0 native_decide`, and `[propext, Quot.sound]` only; `verify_independent.py` (Suites 1–6) and `verify_dna_forward_kille.py` (Gates 1–4) audit every rational table, decycling set, and DNA forward witness from scratch with zero code reuse.
- [x] **OUP AI-Assisted Research Disclosure, Competing Interests, and Funding:** Transparent disclosure of Google Antigravity research tooling, independent authorship, no external funding, and zero competing interests.
