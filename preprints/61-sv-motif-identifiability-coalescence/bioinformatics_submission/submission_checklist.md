# *Bioinformatics* (Oxford University Press) — ScholarOne Submission Checklist

**Portal:** `https://mc.manuscriptcentral.com/bioinformatics`  
**Subject Area:** Genome Analysis  
**Publisher:** Oxford University Press (OUP)  
**Article Type:** Original Paper  
**Target Title:** *Exact Combinatorial $(\delta,\varepsilon)$-Identifiability of Structural Variants and Optimal Multi-Color Motif Panel Design Under Optical Coalescence*

---

## 1. Pre-Upload Author Actions (Please Confirm Before Submitting)
- [x] **Affiliation set to independent:** Listed cleanly as `Independent Researcher (Coracle)` across manuscript, cover letter, and Zenodo v1.0 metadata (`ORCID: 0009-0000-7524-4470`).
- [x] **Strict public-science & zero-proprietary compliance audit passed:** Verified programmatically (`0` hits) across `manuscript.tex`, `cover_letter.*`, and verification code—zero proprietary hardware/calibration constants or closed file formats appear anywhere; relies exclusively on public academic models (Rayleigh–Abbe diffraction coalescence $\delta$, interval sizing tolerance $\varepsilon$), public human reference assemblies (`T2T-CHM13v2.0`, `GRCh38`), GIAB `HG002`, and `REBASE` (`REBASE-40` and canonical 6-mers).
- [x] **Zenodo v1.0 published & MD5/SHA-256 verified:**
  - **Concept DOI (all versions):** `10.5281/zenodo.25732269` (<https://doi.org/10.5281/zenodo.25732269>)
  - **Version 1.0 DOI:** `10.5281/zenodo.25732270` (<https://doi.org/10.5281/zenodo.25732270>)
- [ ] **Select Genome Analysis Associate Editor** in ScholarOne portal dropdown (recommended Genome Analysis AEs: **Prof. Can Alkan**, Bilkent University; or **Prof. Tobias Marschall**, Heinrich Heine University Düsseldorf).
- [ ] **Verify institutional email addresses for Suggested Reviewers** in ScholarOne directory:
  1. **Dr. Yoav Shechtman** (Technion — senior author of `PatternCode`, Nogin *et al.*, *Bioinformatics* 2023)
  2. **Dr. Yuval Ebenstein** (Tel Aviv University — multi-color single-molecule optical genome mapping, *ACS Nano* 2014, 2016; *Bioinformatics* 2023)
  3. **Dr. David Porubský** (University of Washington — recurrent human NAHR inverted-LCR inversions, *Cell* 2022)
  4. **Dr. Mihai Pop** (University of Maryland — computational methods for optical mapping, *GigaScience* 2014)

---

## 2. File-by-File Upload Mapping (ScholarOne)

| ScholarOne Designation | Local File Path | Notes |
|---|---|---|
| Cover Letter | `bioinformatics_submission/cover_letter.pdf` (source: `cover_letter.tex` / `cover_letter.md`) | Single-page PDF addressed to Associate Editor, Genome Analysis; cites Zenodo DOIs `10.5281/zenodo.25732270` & `10.5281/zenodo.25732269` |
| Main Document — PDF (for peer review) | `bioinformatics_submission/manuscript.pdf` | Standalone OUP *Bioinformatics* Original Paper with structured abstract and 3 native Okabe–Ito vector TikZ figures |
| Main Document — LaTeX Source | `bioinformatics_submission/manuscript.tex` | Self-contained single-file LaTeX source (zero external image files required; compiles via `tectonic` / `pdflatex`) |
| Supplementary Code & Data Archive | Zenodo Version 1.0 DOI `10.5281/zenodo.25732270` (Concept DOI `10.5281/zenodo.25732269`) + local `mcbee-2026-sv-motif-identifiability-coalescence-verify.zip` | `SVIdentifiability.lean` (`692` LOC, `0 sorry`), `fuzz_sv_theorems.cpp` ($1.6\times 10^6$ `__int128` trials), `solve_motif_ilp.cpp`, `verify_sv_theory.py`, `benchmark_public_t2t_giab.py`, `ilp_certificate.json` |

---

## 3. OUP *Bioinformatics* Policy, Formatting & Reproducibility Checks
- [x] **Structured Abstract (4 mandatory OUP headings):** `Motivation`, `Results`, `Availability and implementation`, and `Contact` (`jon@coracle.us`).
- [x] **Availability and implementation:** Open-source MIT / CC BY 4.0 links to GitHub (`https://github.com/coracle-us/conjectures` under `compbio/03-sv-motif-identifiability/` and `preprints/61-sv-motif-identifiability-coalescence/`) and Zenodo (`10.5281/zenodo.25732269` / `10.5281/zenodo.25732270`).
- [x] **Self-contained vector figures:** All 3 figures (`fig:geometry`, `fig:pareto`, `fig:breakdown`) are native TikZ vector graphics using the Okabe–Ito colorblind-safe palette.
- [x] **Formal & exact rational verification:** `SVIdentifiability.lean` compiles cleanly under `leanprover/lean4:v4.33.1` with `0 sorry`, `0 native_decide`, and standard axioms only; `verify_sv_theory.py` independently audits all rational claims and brute-force verifies $0.00\%$-gap `REBASE-40` ILP optimality.
- [x] **OUP AI-Assisted Research Disclosure, Competing Interests, and Funding:** Transparent disclosure of Google Antigravity research tooling, independent authorship, no external funding, and zero competing financial interests.
