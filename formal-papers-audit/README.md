# Forensic Audit of Autonomous Lean 4 Formalizations (`formal-papers-2026` & `PaperLib`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24988498.svg)](https://doi.org/10.5281/zenodo.24988498) [![Release](https://img.shields.io/badge/GitHub%20Release-formal--papers--audit--v1.1-blue)](https://github.com/coracle-us/conjectures/releases/tag/formal-papers-audit-v1.1)

**Author:** Jon McBee (Independent Researcher, Coracle · `jon@coracle.us` · ORCID [`0009-0000-7524-4470`](https://orcid.org/0009-0000-7524-4470))  
**Repository:** `https://github.com/coracle-us/conjectures` (`formal-papers-audit/`)  
**Preprint:** [`preprint/main.pdf`](preprint/main.pdf) ([`preprint/main.tex`](preprint/main.tex))  
**Zenodo Preprint DOI (`v1.1`):** [`10.5281/zenodo.24990455`](https://doi.org/10.5281/zenodo.24990455) ([Zenodo Record](https://zenodo.org/records/24990455)) · **Concept DOI:** [`10.5281/zenodo.24988498`](https://doi.org/10.5281/zenodo.24988498) *(supersedes `v1.0` [`10.5281/zenodo.24988499`](https://doi.org/10.5281/zenodo.24988499))*  
**GitHub Release:** [`formal-papers-audit-v1.1`](https://github.com/coracle-us/conjectures/releases/tag/formal-papers-audit-v1.1)  
**Audit Snapshot Date:** December 7, 2026  
**Pinned Upstream Commits Audited:**
- `google-deepmind/formal-papers-2026`: `8cd73ceae7ea5b64c09aafdc37ce69971b5175cc`
- `google-deepmind/formal-papers` (`PaperLib`): `d081ab71d92aad862e8210b75907fd7dde874dd7`
- **Upstream Response ([`google-deepmind/formal-papers-2026#26`](https://github.com/google-deepmind/formal-papers-2026/issues/26#issuecomment-7535122364)):** Maintainers confirmed `5/5` `formalization.yaml` metadata fixes on `main` (`74af66e` / `41c3a8d`), removed withdrawn `2603.00210` from public `main` ([`0104612`](https://github.com/google-deepmind/formal-papers-2026/commit/0104612f471dc9a87823e55ffc273517d65d56a7)), added a `v1` scope notice for `2601.12383`, and logged the 6 subsidiary claim-level caveats (`2608.19538`, `2601.12383`, etc.) for internal cleanup.
- **Post-`v1.1` Corpus Sweep & Upstream Response ([`google-deepmind/formal-papers-2026#30`](https://github.com/google-deepmind/formal-papers-2026/issues/30)):** Full 9,150-entry sweep across `formal-papers-2026` + `formal-papers-2025` ([`corpus_sweep/`](corpus_sweep/)) identified 3 remaining withdrawn `2026` entries (`2602.14772`, `2606.07153`, `2606.23727`) and 1 missing-version metadata regression (`2604.18533`); maintainers verified and fixed all 4 items on public `main`. Adjudication of the top-10 drifted refutations found `8/10` fully patched in live arXiv revisions (`1/10` partially patched, `1/10` unpatched).

---

## Headline Verified Findings

- **Play B — Refutation Fidelity ($N = 30$: Arm 1 $N = 12$ curated + Arm 2 $N = 18$ uniform sample from 97-paper pool, seed `20261207`):**
  - **Paper-level vs. formalized arXiv revisions:** **30 / 30 (100.0%, descriptive Wilson score 95% CI [88.65%, 100.00%])** contain at least one genuine mathematical error (**27 / 30** `GENUINE_MAIN_REFUTATION` [`11/12` Arm 1, `16/18` Arm 2]; **3 / 30** `GENUINE_MINOR_ERRATUM` [`1/12` Arm 1, `2/18` Arm 2]; two-sided Fisher exact $p = 1.0000$).
  - **Paper-level vs. live arXiv (2026-12-07):** **28 / 30 (93.3%, descriptive Wilson score 95% CI [78.68%, 98.15%])** remain genuine (**25 / 30** `MAIN`, **3 / 30** `MINOR`), with **1** `AI_SEMANTIC_SHIFT` (`2601.12383` patched in live `v2`) and **1** `WITHDRAWN` (`2603.00210` withdrawn at `v2`). Uniform Arm 2 achieves **18 / 18 (100.0%, [82.41%, 100.00%])** against both versions, characterizing the 97-paper remaining pool (`ce_hits == 0`: **5/5**; `ce_hits > 0`: **13/13**; Fisher $p = 0.4902$ on `MAIN`).
  - **Claim-level fidelity caveats:** **6 / 30 (20.0%)** papers mix valid refutations with subsidiary claim-level caveats (repaired premise, stripped `w.h.p.` quantifier, unconstrained ambient set, notation caveat, or indexing shift).

- **Play A — `PaperLib` Megatheorem Integrity ($N = 15$ selected targets):**
  - **0** mathematical bugs detected across **15** selected targets (**14** megatheorem-bearing files + **1** cohort metadata anomaly `MomentCurve.lean` with 0 `@[megatheorem]` declarations; **152 / 159** flagged `PaperLib` files carry automated sanity checks).

- **Exhaustive Lean `v4.36.0` Kernel Audit & Blind Cross-Family Integrity Audit (CoE I1–I4):**
  - **30 / 30** Play B packages built (`exit 0`, **22,729** audited declarations, 0 duplicates, 0 megatheorems, **176 / 176** `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, [`lean_kernel_spotcheck.json`](lean_kernel_spotcheck.json)).
  - **15 / 15** Play A `PaperLib` modules built (`exit 0`, **1,051** audited declarations, 0 duplicates, **15 / 15** expected megatheorems verified cleanly via `lake exe axioms --module` and `#print axioms`, [`play_a_kernel_check.json`](play_a_kernel_check.json)).
  - **33 / 33** exact zero-float Python verifier/differential test scripts exit `0` with `0` AST float flags and `0` markdown table diffs.

---

## One-Command Offline Reproduction

No network access is required to reproduce all Python checks, statistics, table generation, and PDF compilation:

```bash
# 1. Run all 33 zero-float verifiers, AST checks, stats, markdown diffs, preregistration & firewall lints
python3 formal-papers-audit/reproduce_all.py

# 2. Regenerate LaTeX tables and synchronized bibliography from JSON artifacts
python3 formal-papers-audit/preprint/generate_tables.py

# 3. Compile manuscript offline via Tectonic (uses tables/bibliography.tex; exit 0 offline)
cd formal-papers-audit/preprint && tectonic main.tex
```

*(Note: `repos/` [~1.5 GB upstream checkouts] and `sources/` [~50 MB raw arXiv `.tex` tarballs], as well as local `release/` upload bundles, are excluded via `.gitignore` and can be re-cloned/fetched at the pinned commit SHAs and arXiv versions listed above.)*

---

## Repository Layout (`formal-papers-audit/`)

| Path | Purpose |
|---|---|
| [`preprint/`](preprint/) | LaTeX source (`main.tex`), offline compiled `main.pdf`, deterministic generator (`generate_tables.py`), `tables/*.tex`, and `references.bib` |
| [`reproduce_all.py`](reproduce_all.py) | Master offline pipeline writing [`repro_check.json`](repro_check.json) |
| [`compute_stats.py`](compute_stats.py) | Wilson score 95% CIs, two-sided Fisher exact tests, and markdown diff verification |
| [`PREREGISTERED_COHORT.json`](PREREGISTERED_COHORT.json) | Frozen Arm 1 ($N=12$) and Play A ($N=15$) preregistration |
| [`PREREGISTERED_COHORT_ARM2.json`](PREREGISTERED_COHORT_ARM2.json) | Frozen Arm 2 ($N=18$, seed `20261207`) preregistration |
| [`PLAY_B_FORENSIC_AUDIT_N30.md`](PLAY_B_FORENSIC_AUDIT_N30.md) | Complete $N=30$ Play B forensic audit report (with [`PLAY_B_FORENSIC_AUDIT.md`](PLAY_B_FORENSIC_AUDIT.md) archival Arm 1 log) |
| [`PLAY_A_MEGATHEOREM_AUDIT.md`](PLAY_A_MEGATHEOREM_AUDIT.md) | Complete $N=15$ Play A megatheorem audit report |
| [`play_b/`](play_b/) | Firewall-separated `specs/`, `lean/`, and `verdicts/` (adjudication memos + 31 zero-float `verify_*.py` scripts) |
| [`play_a/`](play_a/) | Structural extractions and both zero-float differential Python suites (`oracle/test_*.py`) |
| [`lean_kernel_spotcheck.json`](lean_kernel_spotcheck.json) | Complete 30/30 Play B Lean `v4.36.0` `lake build`, `lake exe axioms --root Papers`, and `#print axioms` logs |
| [`play_a_kernel_check.json`](play_a_kernel_check.json) | Complete 15/15 Play A `PaperLib` Lean `v4.36.0` `lake build`, `lake exe axioms --module`, and `#print axioms` logs |
| [`arm1_version_history.json`](arm1_version_history.json), [`version_provenance_reconciliation.json`](version_provenance_reconciliation.json) | arXiv version histories and YAML provenance reconciliations |
| [`corpus_sweep/`](corpus_sweep/) | Post-`v1.1` 9,150-entry corpus sweep reports (`STAGE1`–`STAGE3`) and JSON datasets (`sweep_2025_2026.json`, `stage2_verified.json`, `stage3_top10_verdicts.json`) |
| [`ASTRA_FINAL_SIGNOFF.md`](ASTRA_FINAL_SIGNOFF.md) | Multi-pass read-only GPT-6.2 Astra pre-submission audit record |
