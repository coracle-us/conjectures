# *Journal of Computational Biology* (JCB) — ScholarOne Submission Checklist

**Portal:** `https://mc.manuscriptcentral.com/jcb`  
**Editor-in-Chief:** Prof. Mona Singh (Princeton University)  
**Publisher:** Mary Ann Liebert, Inc. (SAGE distribution)  
**Article Type:** Original Research Article  
**Target Title:** *Shortest Double-Stranded Sequences Covering All Spaced $k$-mers: Strand-Projection Duality, Parity Obstructions, and Palindrome-Barrier Collapse*

---

## 1. Pre-Upload Author Actions (Please Confirm Before Submitting)
- [x] **Affiliation set to independent:** Listed cleanly as `Independent Researcher (Coracle)` across manuscript, cover letter, and Zenodo v1.0 metadata (`ORCID: 0009-0000-7524-4470`).
- [x] **Zenodo v1.0 published & MD5/SHA-256 verified:**
  - **Concept DOI (all versions):** `10.5281/zenodo.25732365` (<https://doi.org/10.5281/zenodo.25732365>)
  - **Version 1.0 DOI:** `10.5281/zenodo.25732366` (<https://doi.org/10.5281/zenodo.25732366>)
- [ ] **Verify suggested reviewers' institutional email addresses** in ScholarOne directory:
  1. **Dr. Yaron Orenstein** (Bar-Ilan University — double-stranded $k$-mer sequence design, *Bioinformatics* 2013)
  2. **Dr. Michael A. Beer** (Johns Hopkins University — gapped $k$-mer regulatory sequence modeling `gkm-SVM`, *PLOS Comput. Biol.* 2014)
  3. **Dr. Abbas Alhakim** (American University of Beirut — comb de Bruijn sequences, *INTEGERS* 2014)
  4. **Dr. Joe Sawada** (University of Guelph — universal cycles and combinatorial de Bruijn constructions)

---

## 2. File-by-File Upload Mapping (ScholarOne)

| ScholarOne Designation | Local File Path | Notes |
|---|---|---|
| Cover Letter | `jcb_submission/cover_letter.pdf` (source: `cover_letter.tex` / `cover_letter.md`) | Single-page PDF addressed to Prof. Mona Singh, EIC; cites Zenodo DOIs `10.5281/zenodo.25732366` & `10.5281/zenodo.25732365` |
| Main Manuscript (PDF for review) | `jcb_submission/jcb_manuscript.pdf` | Standalone JCB Research Article with single-paragraph abstract, keywords, 4 exact tables, and 3 native Okabe–Ito vector TikZ figures |
| Main Manuscript Source | `jcb_submission/jcb_manuscript.tex` | Self-contained single-file LaTeX source (zero external image files required; compiles via `tectonic` / `pdflatex`) |
| Supplementary Data / Code | Zenodo Version 1.0 DOI `10.5281/zenodo.25732366` (Concept DOI `10.5281/zenodo.25732365`) + local `mcbee-2026-spaced-seed-double-stranded-debruijn-verify.zip` | `SpacedSeedRC.lean` (`712` LOC, `0 sorry`), `spaced_rc_search.cpp`, `verify_spaced_rc.py` (Suites 1–6) |

---

## 3. JCB Policy, Formatting & Reproducibility Checks
- [x] **Title, Author, Affiliation, Contact & ORCID:** Full title, `Jon McBee`, `Independent Researcher (Coracle)`, `jon@coracle.us`, and ORCID `0009-0000-7524-4470`.
- [x] **Single-paragraph JCB Abstract & Keywords:** Concise single-paragraph abstract paired with 6 indexing keywords (`spaced seeds`, `double-stranded de Bruijn sequences`, `reverse complement`, `protein-binding microarrays`, `gapped k-mer kernels`, `Lean 4 formal verification`).
- [x] **Exact citation hygiene:** Philippakis *et al.* (*J. Comput. Biol.* **15**(7), 655–665, 2008), Orenstein and Shamir (*Bioinformatics* **29**(13), i71–i79, 2013; corrigendum **31**(8), 1340, 2015), Cooper and Graham (2004), Alhakim, Butler, and Graham (2014), Ghandi *et al.* (2014), and companion Preprint #58 v3.0 (`doi:10.5281/zenodo.25729145`) cited with DOIs.
- [x] **Self-contained vector figures:** All 3 figures (`fig:duality`, `fig:decoupling`, `fig:collapse`) are native vector TikZ graphics in the Okabe–Ito colorblind-safe palette.
- [x] **Formal & empirical verification:** `SpacedSeedRC.lean` compiles cleanly under `leanprover/lean4:v4.33.1` with `0 sorry`, `0 native_decide`, and standard axioms only; `verify_spaced_rc.py` independently audits every witness-backed table cell and rational Farkas certificate.
- [x] **Mary Ann Liebert AI-Assisted Research Disclosure & Declarations:** Transparent disclosure of Google Antigravity research tooling, prior Zenodo preprint archive (`10.5281/zenodo.25732366`), no external funding, and zero competing financial interests.
