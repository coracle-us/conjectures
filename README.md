# Conjectures in Combinatorics, Matroid Theory, and Multilinear Algebra

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24591428.svg)](https://doi.org/10.5281/zenodo.24591428) [![Release](https://img.shields.io/github/v/release/coracle-us/conjectures)](https://github.com/coracle-us/conjectures/releases/tag/v0.2.0) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Mathematical proofs, explicit counterexamples, frontier advances, complete Lean 4.33.1 + Mathlib kernel-verified formalizations for all four papers (56,562 LOC, 0 `sorry`, 0 `native_decide`), and zero-floating-point verification artifacts in multilinear algebra, matroid theory, and graph theory.

[Lean 4 + Mathlib Formalizations](formal/) · [Full Catalogue & Scope Notes](CONTENTS.md) · [Standalone Preprints](preprints/) · [Literature Provenance](sources/PROVENANCE.md) · [Citation Metadata](CITATION.cff) · [License](LICENSE)

> **Important Notice:** These are unrefereed mathematical proofs, standalone preprints, Lean 4 formalizations, and reproducible verification packages, not peer-reviewed journal publications. Every claim carries an explicit, strictly honest scope label below, in [`formal/README.md`](formal/README.md), and in [`CONTENTS.md`](CONTENTS.md). Please cite original conjecture publications and prior-priority work separately.

---

## Verified Results Scoreboard (`v0.2.0` — All 4 Papers Formalized in Lean 4 + Mathlib)

| # | Result | Exact Scope | Lean 4.33.1 + Mathlib | Primary Artifact & One-Command Verifier |
|---:|:---|:---|:---:|:---|
| **1** | [**Chollet's Permanent Conjecture Through Order $n = 10$**](results/chollet-permanent-through-10/) | **Frontier Advance ($1 \le n \le 10$)** *(all complex Hermitian PSD matrices $1 \le n \le 10$, advancing Li–Zhao–Luo Aug 2026 $n \le 6$ by four orders; $n \ge 11$ remains open)* | ✅ | [`formal/Conjectures/CholletOrder10/Main.lean`](formal/Conjectures/CholletOrder10/Main.lean) *(12 modules, 22,335 LOC; 480/480 real-interval certs + full analytic bridge)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.24596018) · [Preprint PDF](preprints/01-chollet-permanent-through-10/mcbee-2026-chollet-order-10.pdf) · [`PROOF.md`](results/chollet-permanent-through-10/PROOF.md) · `python3 prove_chollet_through_10.py` (~6s) |
| **2** | [**Lieb's Permanental Dominance Conjecture in Order Five**](results/lieb-permanental-dominance-order-5/) | **Full Resolution (Order 5)** *(all 156 subgroups / 19 subgroup conjugacy classes / 78 irreducible characters across the 19 subgroup conjugacy classes of $S_5$ for complex Hermitian PSD matrices, resolving all 16 transitive proper-subgroup characters outside prior $S_n$ immanants; Lean formalization proves all 78/78 characters from scratch including Zeng's $A_4(\omega, \bar\omega)$; $n \ge 6$ remains open)* | ✅ | [`formal/Conjectures/LiebOrder5/Main.lean`](formal/Conjectures/LiebOrder5/Main.lean) *(8 modules, 13,670 LOC; all 156 subgroups & 78 irreps, zero external axioms)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.24596022) · [Preprint PDF](preprints/02-lieb-permanental-dominance-order-5/mcbee-2026-lieb-order-5.pdf) · [`PROOF.md`](results/lieb-permanental-dominance-order-5/PROOF.md) · `python3 verify_order5_lieb.py` (~58s) |
| **3** | [**Order-Complex $h$-Polynomials of Geometric Lattices**](results/matroid-order-complex-h-unimodality/) | **Disproof (Order-Complex $h$-Poly Unimodality)** *(strict non-unimodality of $h_L(t)$ for every rank $r \ge 10$ on genuine Mathlib `Matroid`s and exact global rank-10 window $q \in [27..73]$ across $\{\mathcal{G}_{r,q}, \mathcal{A}_{r,q}\}$, with smallest complete-family witness $\mathcal{A}_{10,27}$; universal chain-poly barriers $c_{\bar L}$ $r \le 6$, $c_L$ $r \le 8$; strict LC of rank-4 chain polynomials under Melchior/constant-line-size; Whittle $q$-lift zeta identity)* | ✅ | [`formal/Conjectures/GeometricLatticeHPoly/Main.lean`](formal/Conjectures/GeometricLatticeHPoly/Main.lean) *(7 modules, 12,016 LOC; Theorems A–D on Mathlib `Matroid`)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.24596028) · [Preprint PDF](preprints/03-matroid-order-complex-h-unimodality/mcbee-2026-geometric-lattice-h-poly.pdf) · [`PROOF.md`](results/matroid-order-complex-h-unimodality/PROOF.md) · `python3 -W error verify_all.py` (~20s) |
| **4** | [**Smaller, Bipartite, and Lean 4-Verified VWC Counterexamples**](results/levit-mandrescu-vwc/) | **Smaller, Bipartite & Lean 4-Verified Counterexamples** *(following **Lucas Baker's July 2026** 4,074-vertex corona disproof, provides connected bipartite VWC witnesses at $\alpha = 694$ LC / $\alpha = 704$ uni, smaller coronas at $\alpha = 1{,}721$ LC / $\alpha = 1{,}973$ uni, Baker's $\alpha = 2{,}037$, full Favaron & Universal VWC equivalences, Ferrers Lemma 4.1, unconditional strict $L$-modality $\forall L \ge 1$ + trimodal witness $\alpha = 7{,}602$, and $\alpha \le 7$ strict-LC exhaustion)* | ✅ | [`formal/Conjectures/VWC/Main.lean`](formal/Conjectures/VWC/Main.lean) *(6 modules, 8,541 LOC; all disproofs + Favaron + Universal + strict $L$-modality on Mathlib `SimpleGraph`)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.24596030) · [Preprint PDF](preprints/04-levit-mandrescu-vwc/mcbee-2026-vwc-counterexamples.pdf) · [`PROOF.md`](results/levit-mandrescu-vwc/PROOF.md) · `python3 verify_counterexamples.py` (~65s) |

### Verification Status Legend

- ✅ **Fully formalized in Lean 4.33.1 + Mathlib v4.33.1 (`formal/`):** All four papers build together under `cd formal && lake build Conjectures` (**33 track modules + root `Conjectures.lean`, 56,562 LOC, 0 errors, 0 warnings, 0 escape tokens**). Running `lake env lean audit_all_axioms.lean` verifies that all **46 / 46** headline theorems depend **strictly on `[propext, Classical.choice, Quot.sound]`**. Every track passed an independent adversarial Definition Fidelity & soundness audit against Mathlib v4.33.1 source (see [`formal/README.md`](formal/README.md) for exact scope boundaries — e.g., `theorem_A_projective_G` is on the closed-form evaluator `evalG_h`, `theorem_C_rank4_melchior` takes Melchior's inequality as explicit hypothesis, and VWC $\alpha \le 7$ exhaustive strict-LC search remains verified by exact C++20 `__int128`).
- Lightweight zero-Mathlib Lean 4.27.0 companions ([`VWCDisproof.lean`](results/levit-mandrescu-vwc/VWCDisproof.lean) and [`CholletCertificates.lean`](results/chollet-permanent-through-10/CholletCertificates.lean)) are preserved unchanged inside `results/`.

---

## Requirements & Quick Reproduction

**Toolchain requirements:**
- **Lean 4.33.1 + Mathlib v4.33.1** via `elan` for the unified formalization suite in [`formal/`](formal/) (optional `leanprover/lean4:v4.27.0` for the lightweight zero-Mathlib companions in `results/`).
- **Python 3.10+** (standard library only; 3.10+ is required for `int.bit_count()`).
- **C++20 compiler with `__int128` support** (e.g., Clang or GCC on 64-bit platforms).

### Unified Lean 4 + Mathlib Verification (All 4 Papers)

```bash
cd formal
lake exe cache get                     # download prebuilt Mathlib v4.33.1 oleans
lake build Conjectures                 # compile all 34 Lean modules across all 4 papers
lake env lean audit_all_axioms.lean    # confirm [propext, Classical.choice, Quot.sound] on 46/46 headline theorems
```

### Independent Exact Python / C++ / Zero-Mathlib Verifiers

```bash
# 1. Chollet's Permanent Conjecture Through n = 10
(cd results/chollet-permanent-through-10 && elan run leanprover/lean4:v4.27.0 lean CholletCertificates.lean)  # ~24s (zero-Mathlib v4.27.0 companion)
(cd results/chollet-permanent-through-10 && python3 prove_chollet_through_10.py)                              # ~6s  (exact Fraction)

# 2. Lieb's Permanental Dominance Conjecture in Order 5
(cd results/lieb-permanental-dominance-order-5 && python3 verify_order5_lieb.py)                              # ~58s (exact Q, Q(i), Q(sqrt5), Q(zeta5))

# 3. Non-Unimodality of Order-Complex h-Polynomials of Geometric Lattices
(cd results/matroid-order-complex-h-unimodality && python3 -W error verify_all.py)                            # ~20s (exact int/Fraction/__int128)
(cd results/matroid-order-complex-h-unimodality && python3 test_coxeter_and_realizable.py)                    # exact Q / Q(sqrt5) Sturm
(cd results/matroid-order-complex-h-unimodality && python3 test_whittle_qlift.py)                             # ~5s  (exact int up to rank 153)

# 4. Smaller, Bipartite, and Lean 4-Verified VWC Counterexamples
(cd results/levit-mandrescu-vwc && elan run leanprover/lean4:v4.27.0 lean VWCDisproof.lean)                   # ~19s (zero-Mathlib v4.27.0 companion)
(cd results/levit-mandrescu-vwc && python3 verify_counterexamples.py)                                         # ~65s (exact int)
(cd results/levit-mandrescu-vwc && c++ -O3 -std=c++20 -pthread exhaust_certify_m2_to_m7.cpp -o exhaust_m7 && ./exhaust_m7) # ~13s (exact __int128)
```

### Optional Empirical Diagnostic (Separate from Exact Proofs)

```bash
# Empirical floating-point stress test of Chollet intermediate bounds on 7,000 random/boundary PSD matrices (~2s):
(cd results/chollet-permanent-through-10 && c++ -O3 -std=c++20 audit_chollet_through_10.cpp -o audit_chollet && ./audit_chollet)
```

---

## Methodology & Verification

This collection was produced using an error-corrected, AI-assisted mathematical research workflow modeled on the verification discipline of:

> D. Loader, J. Oppenheim, and T. J. Osborne (2026), *"How to train your slop cannon: A short guide to using large language models for research in the natural sciences"*, Zenodo, DOI: [10.5281/zenodo.22670687](https://doi.org/10.5281/zenodo.22670687).

Every result included under `results/` passed five independent pre-release gates:

1. **Zero-Floating-Point Exact Certification:** Every finite case, polynomial positivity bound, Sylvester minor, Walled-Brauer SOS identity, Sturm root count, and counterexample polynomial coefficient is certified in exact arbitrary-precision integer, rational (`fractions.Fraction`), or algebraic number field ($\mathbb{Q}(i), \mathbb{Q}(\sqrt{5}), \mathbb{Q}(\zeta_5)$) arithmetic — never floating-point tolerances.
2. **Independent Zero-Code-Reuse Adversarial Refereeing:** Separate referee agents re-derived analytical steps line-by-line and independently re-implemented computational checks from scratch without reusing the author's code.
3. **Lean 4.33.1 + Mathlib Kernel & Definition Fidelity Audits:** All four papers are formalized end-to-end in [`formal/`](formal/) (33 track modules + root `Conjectures.lean`, 56,562 LOC, `lake build Conjectures` exit 0, 0 errors, 0 warnings, 0 escape tokens: `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `Lean.trustCompiler`, `Lean.ofReduceBool`), with all 46 headline theorems verified via `#print axioms` (`audit_all_axioms.lean`) to depend strictly on `[propext, Classical.choice, Quot.sound]`, and adversarially audited line-by-line against Mathlib v4.33.1 source definitions. Lightweight zero-Mathlib Lean 4.27.0 companions (`VWCDisproof.lean` and `CholletCertificates.lean`) also remain verified in `results/`.
4. **Cross-Model Blind Refereeing:** An independent cross-model blind review audited every manuscript, proof, verifier, and literature claim prior to release — catching prior-priority records (resulting in holding back an earlier split-positroid result after Luis Ferroni's November 19, 2026 full polypositroid proof `hexagon:2611.00653v1`, and explicitly crediting Lucas Baker's July 2026 VWC corona disproof) as well as tightening several technical and citation details.
5. **Verbatim Literature Provenance:** Competing 2024–November 2026 arXiv `.tex` sources, Preprints.org releases, Hexagon Math preprints, and public priority records audited during screening are logged transparently in [`sources/PROVENANCE.md`](sources/PROVENANCE.md).

Unsolved exploratory probes and superseded drafts are deliberately excluded from `results/`.

---

## Repository Layout

```text
.
├── README.md                 # Landing page, scoreboard, verification commands, methodology
├── CONTENTS.md               # Detailed catalogue, exact scope notes, and primary sources
├── LICENSE                   # MIT License (Copyright (c) 2026 Jon McBee)
├── CITATION.cff              # Machine-readable GitHub citation metadata
├── .zenodo.json              # Zenodo DOI release metadata
├── formal/                   # Unified Lean 4.33.1 + Mathlib formalizations (all 4 papers, 56,562 LOC)
│   ├── Conjectures.lean      # Root entrypoint importing all 4 tracks
│   ├── audit_all_axioms.lean # #print axioms verification for all 46 headline theorems
│   ├── Conjectures/
│   │   ├── CholletOrder10/   # 12 modules, 22,335 LOC
│   │   ├── LiebOrder5/       # 8 modules, 13,670 LOC
│   │   ├── GeometricLatticeHPoly/ # 7 modules, 12,016 LOC
│   │   └── VWC/              # 6 modules, 8,541 LOC
│   └── README.md             # Build instructions, theorem index, and honest scope notes
├── results/                  # 4 self-contained, independently verified result packages
│   ├── chollet-permanent-through-10/
│   ├── lieb-permanental-dominance-order-5/
│   ├── matroid-order-complex-h-unimodality/
│   └── levit-mandrescu-vwc/
├── preprints/                # 4 standalone publication-ready LaTeX manuscripts & PDFs
│   ├── 01-chollet-permanent-through-10/
│   ├── 02-lieb-permanental-dominance-order-5/
│   ├── 03-matroid-order-complex-h-unimodality/
│   └── 04-levit-mandrescu-vwc/
├── sources/
│   └── PROVENANCE.md         # Verbatim arXiv / Hexagon Math / priority screening manifest
├── ooooooob-version-c/       # Computational counterexample search (arXiv:2605.23213)
├── class69-involutions/      # Computational search on involution mesh patterns (arXiv:2605.19429)
└── sumfree-preperiod/        # Computational counterexample search (arXiv:2609.18522)
```

---

## Additional Computational Counterexample Searches

Earlier commits on `main` also archive three standalone computational counterexample searches (each folder contains its own `RESULT.md`, scripts, and raw outputs; C programs build with `cc -O2 -o <name> <file>.c`, Python runs with `python3 -I <script>.py`):

| Conjecture | Source | Claim | Computer-checked | Outside AI review | Lean statement |
|:---|:---|:---|:---|:---|:---:|
| [OOOOOOB Version C, Conjecture 3.1](ooooooob-version-c/RESULT.md) | `arXiv:2605.23213` | False: piles `1,1,2,2,3,3,4,4,5,5,6,6,7,7,7` (63 tokens) is N, not P | Yes, two independent programs (`search.c`, `check.py`) | Confirmed by two models | No |
| [Class 69 mesh patterns on involutions](class69-involutions/RESULT.md) | `arXiv:2605.19429`, App. B row 69 | No counterexample: the four patterns are equidistributed on involutions for $n \le 17$ | Yes (C, cross-checked with Python for $n \le 11$) | Not yet | No |
| [2-sumfree preperiod, Conjecture 9](sumfree-preperiod/RESULT.md) | `arXiv:2609.18522` | Printed Definition 8 ($h_2$) fails for every even $f \ge 8$ (e.g., $f=8, d=59$: preperiod 265, printed $645/2$); leading coefficient should be $(9f+14+2s)/4$ (a fitted repair, not proved) | Yes, two independent programs (`sumfree.c` with Theorem 15 certificate, `check_even_f.py`) | Confirmed by two models | No |

---

## How to Cite

Machine-readable citation metadata is provided in [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json):

- **Software & Lean 4 + Mathlib Archive (`v0.2.0`):** DOI [`10.5281/zenodo.24591428`](https://doi.org/10.5281/zenodo.24591428) *(supersedes `v0.1.0` DOI [`10.5281/zenodo.24575056`](https://doi.org/10.5281/zenodo.24575056))*
- **Preprint 1 (Chollet Through Order 10):** DOI [`10.5281/zenodo.24596018`](https://doi.org/10.5281/zenodo.24596018)
- **Preprint 2 (Lieb Order 5):** DOI [`10.5281/zenodo.24596022`](https://doi.org/10.5281/zenodo.24596022)
- **Preprint 3 (Geometric-Lattice $h$-Polynomials):** DOI [`10.5281/zenodo.24596028`](https://doi.org/10.5281/zenodo.24596028)
- **Preprint 4 (Levit–Mandrescu VWC Counterexamples):** DOI [`10.5281/zenodo.24596030`](https://doi.org/10.5281/zenodo.24596030)

When citing an individual theorem or counterexample, please cite both the corresponding preprint DOI / software archive and the primary publications of the original conjectures and prior-priority work listed in [`CONTENTS.md`](CONTENTS.md#primary-sources).
