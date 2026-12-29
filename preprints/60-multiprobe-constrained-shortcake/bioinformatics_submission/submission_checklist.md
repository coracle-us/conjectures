# *Bioinformatics* (Oxford University Press) — ScholarOne Submission Checklist

**Portal:** `https://mc.manuscriptcentral.com/bioinformatics`  
**Subject Area:** Sequence Analysis  
**Publisher:** Oxford University Press (OUP)  
**Article Type:** Original Paper  
**Target Title:** *Exact Bounded-Length Multi-Probe and Biochemically Constrained Double-Stranded $k$-mer Library Design*

---

## 1. Pre-Upload Author Actions (Please Confirm Before Submitting)
- [x] **Affiliation set to independent:** Listed cleanly as `Independent Researcher (Coracle)` across manuscript, cover letter, and Zenodo v1.0 metadata (`ORCID: 0009-0000-7524-4470`).
- [x] **Zenodo v1.0 published & MD5/SHA-256 verified:**
  - **Concept DOI (all versions):** `10.5281/zenodo.25732252` (<https://doi.org/10.5281/zenodo.25732252>)
  - **Version 1.0 DOI:** `10.5281/zenodo.25732253` (<https://doi.org/10.5281/zenodo.25732253>)
- [ ] **Select Sequence Analysis Associate Editor** in ScholarOne portal dropdown (recommended Sequence Analysis AEs: **Prof. Yann Ponty**, CNRS / École Polytechnique; or **Prof. Christina Boucher**, University of Florida).
- [ ] **Verify institutional email addresses for Suggested Reviewers** in ScholarOne directory:
  1. **Dr. Yaron Orenstein** (Bar-Ilan University — co-author of `ShortCAKE`, *Bioinformatics* 2013)
  2. **Dr. Martha L. Bulyk** (Brigham and Women's Hospital / Harvard Medical School — universal PBM design, *Nat. Biotechnol.* 2006; *J. Comput. Biol.* 2008)
  3. **Dr. Samantha J. Riesenfeld** (University of Chicago — compact all-$k$-mer enhancer libraries, *Genome Biol.* 2013)
  4. **Dr. Rayan Chikhi** (Institut Pasteur — de Bruijn graph algorithms and compact $k$-mer representations)

---

## 2. File-by-File Upload Mapping (ScholarOne)

| ScholarOne Designation | Local File Path | Notes |
|---|---|---|
| Cover Letter | `bioinformatics_submission/cover_letter.pdf` (source: `cover_letter.tex` / `cover_letter.md`) | Single-page PDF addressed to Associate Editor, Sequence Analysis; cites Zenodo DOIs `10.5281/zenodo.25732253` & `10.5281/zenodo.25732252` |
| Main Document — PDF (for peer review) | `bioinformatics_submission/manuscript.pdf` | Standalone OUP *Bioinformatics* Original Paper with structured abstract and 3 native Okabe–Ito vector TikZ figures |
| Main Document — LaTeX Source | `bioinformatics_submission/manuscript.tex` | Self-contained single-file LaTeX source (zero external image files required; compiles via `tectonic` / `pdflatex`) |
| Supplementary Code & Data Archive | Zenodo Version 1.0 DOI `10.5281/zenodo.25732253` (Concept DOI `10.5281/zenodo.25732252`) + local `mcbee-2026-multiprobe-constrained-shortcake-verify.zip` | `MultiProbeHalving.lean` (`709` LOC, `0 sorry`), `multiprobe_solver.cpp`, `verify_multiprobe.py`, JSON LP-dual certificates, `138` verified sequence/probe files |

---

## 3. OUP *Bioinformatics* Policy, Formatting & Reproducibility Checks
- [x] **Structured Abstract (4 mandatory OUP headings):** `Motivation`, `Results`, `Availability and implementation`, and `Contact` (`jon@coracle.us`).
- [x] **Availability and implementation:** Permanent open-source links to GitHub (`https://github.com/coracle-us/conjectures` under `compbio/02-multiprobe-shortcake/` and `preprints/60-multiprobe-constrained-shortcake/`) and Zenodo (`10.5281/zenodo.25732252` / `10.5281/zenodo.25732253`) under MIT / CC BY 4.0 licenses.
- [x] **Self-contained vector figures:** All 3 figures (`fig:architecture`, `fig:savings`, `fig:obstructions`) are native TikZ vector graphics using the Okabe–Ito colorblind-safe palette, with zero raster artifacts.
- [x] **Exact citation hygiene:** Orenstein and Shamir (2013) cited accurately as *Bioinformatics* **29**(13), i71–i79 (`doi:10.1093/bioinformatics/btt230`) alongside the 2015 corrigendum *Bioinformatics* **31**(8), 1340 (`doi:10.1093/bioinformatics/btv084`), plus companion Preprint #58 v3.0 (`doi:10.5281/zenodo.25729145`).
- [x] **Formal & empirical verification:** `MultiProbeHalving.lean` compiles under `leanprover/lean4:v4.33.1` with `0 sorry`, `0 native_decide`, and standard axioms only; `verify_multiprobe.py` audits all $82$ unconstrained benchmarks and $138$ sequence files from scratch with zero code reuse.
- [x] **OUP AI-Assisted Research Disclosure, Competing Interests, and Funding:** Transparent disclosure of Google Antigravity research tooling, independent authorship, no external funding, and zero competing interests.
