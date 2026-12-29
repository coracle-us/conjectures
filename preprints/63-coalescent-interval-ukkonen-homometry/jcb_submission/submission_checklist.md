# *Journal of Computational Biology* (JCB) — ScholarOne Submission Checklist

**Portal:** `https://mc.manuscriptcentral.com/jcb`  
**Editor-in-Chief:** Prof. Mona Singh (Princeton University)  
**Publisher:** Mary Ann Liebert, Inc. (SAGE distribution)  
**Article Type:** Original Research Article  
**Target Title:** *Exact Unoriented Colored Interval Ukkonen Theory, Re-Entrant $\delta$-Coalescence Phase Oscillations, and Two-Color Homometric Sets*

---

## 1. Pre-Upload Author Actions (Please Confirm Before Submitting)
- [x] **Affiliation set to independent:** Listed cleanly as `Independent Researcher (Coracle)` across manuscript, cover letter, and Zenodo v1.0 metadata (`ORCID: 0009-0000-7524-4470`).
- [x] **Zenodo v1.0 published & MD5/SHA-256 verified:**
  - **Concept DOI (all versions):** `10.5281/zenodo.25732377` (<https://doi.org/10.5281/zenodo.25732377>)
  - **Version 1.0 DOI:** `10.5281/zenodo.25732378` (<https://doi.org/10.5281/zenodo.25732378>)
- [ ] **Verify suggested reviewers' institutional email addresses** in ScholarOne directory:
  1. **Dr. Paul Medvedev** (Pennsylvania State University — bidirected de Bruijn genome assembly models, *J. Comput. Biol.* 2009)
  2. **Dr. Mihai Pop** (University of Maryland — parametric complexity of sequence assembly, *J. Comput. Biol.* 2009; optical mapping methods, *GigaScience* 2014)
  3. **Dr. Niranjan Nagarajan** (Genome Institute of Singapore / National University of Singapore — parametric assembly complexity, *J. Comput. Biol.* 2009; nanochannel genome mapping, *Nat. Biotechnol.* 2012)
  4. **Dr. Steven S. Skiena** (Stony Brook University — turnpike reconstruction and homometric point sets, *SoCG* 1990; Goodman–Pollack Festschrift 2003)

---

## 2. File-by-File Upload Mapping (ScholarOne)

| ScholarOne Designation | Local File Path | Notes |
|---|---|---|
| Cover Letter | `jcb_submission/cover_letter.pdf` (source: `cover_letter.tex` / `cover_letter.md`) | Single-page PDF addressed to Prof. Mona Singh, EIC; cites Zenodo DOIs `10.5281/zenodo.25732378` & `10.5281/zenodo.25732377` |
| Main Manuscript (PDF for review) | `jcb_submission/jcb_manuscript.pdf` | Standalone JCB Research Article with single-paragraph abstract, keywords, master summary table, and 3 native Okabe–Ito vector TikZ figures |
| Main Manuscript Source | `jcb_submission/jcb_manuscript.tex` | Self-contained single-file LaTeX source (zero external image files required; compiles via `tectonic` / `pdflatex`) |
| Supplementary Data / Code | Zenodo Version 1.0 DOI `10.5281/zenodo.25732378` (Concept DOI `10.5281/zenodo.25732377`) + local `mcbee-2026-coalescent-interval-ukkonen-homometry-verify.zip` | `CoalescentAssembly.lean` (`861` LOC, `0 sorry`), `probe_a_ukkonen.cpp`, `probe_b_nonmonotone.cpp`, `probe_bc_deep.cpp`, `probe_c_homometric.cpp`, `verify_coalescent_assembly.py` |

---

## 3. JCB Policy, Formatting & Reproducibility Checks
- [x] **Title, Author, Affiliation, Contact & ORCID:** Full title, `Jon McBee`, `Independent Researcher (Coracle)`, `jon@coracle.us`, and ORCID `0009-0000-7524-4470`.
- [x] **Single-paragraph JCB Abstract & Keywords:** Single-paragraph abstract paired with 7 indexing keywords (`genome map assembly`, `Ukkonen's theorem`, `bidirected de Bruijn graphs`, `optical site coalescence`, `homometric point sets`, `turnpike problem`, `Lean 4 formal verification`).
- [x] **Exact citation hygiene:** Nagarajan and Pop (*J. Comput. Biol.* **16**(7), 897–908, 2009), Medvedev and Brudno (*J. Comput. Biol.* **16**(8), 1101–1116, 2009), Ukkonen (1992), Bresler *et al.* (2013), Rosenblatt and Seymour (1982), Skiena, Smith, and Lemke (1990), and Valouev *et al.* (2006) cited with DOIs/ISBNs.
- [x] **Self-contained vector figures:** All 3 figures (`fig:ukkonen`, `fig:oscillation`, `fig:homometric`) are native vector TikZ graphics in the Okabe–Ito colorblind-safe palette.
- [x] **Formal & empirical verification:** `CoalescentAssembly.lean` compiles cleanly under `leanprover/lean4:v4.33.1` with `0 sorry`, `0 native_decide`, and standard axioms only; `verify_coalescent_assembly.py` independently audits all rational `fractions.Fraction` dualities, $W^*$ thresholds, 4-phase oscillations, and polynomial factorizations.
- [x] **Mary Ann Liebert AI-Assisted Research Disclosure & Declarations:** Transparent disclosure of Google Antigravity research tooling, prior Zenodo preprint archive (`10.5281/zenodo.25732378`), no external funding, and zero competing financial interests.
