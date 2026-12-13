# Permutation averages of balanced real stable forms

Jon McBee · Version 1.0 · December 12, 2026

[Zenodo DOI 10.5281/zenodo.25139435](https://doi.org/10.5281/zenodo.25139435) · [Hexagon 2612.01530v1](https://hexagonmath.org/abs/2612.01530v1) · [Manuscript](manuscript.pdf) · [Sources and reproduction](README.md) · [Licenses](LICENSES.md)

This is an unrefereed, primarily AI-generated preprint. The final page describes the role of AI and the scope of earlier results. No human verification is claimed.

## Verification scope

The [exact calculations](proofs/witnesses.py) reproduced on Python 3.12.16 and 3.14.6. The two noncommuting minima, at distances 9/10 and 6/5, give squarefree coefficients 81/200 and 18/25. The checks also cover 4,030 choices of variable count, orbit size and test family. The PDF rebuilt identically on the release machine.

The [Lean file](proofs/Pencil.lean) contains ten supporting lemmas. They compiled under Lean 4.33.1 using the pinned Mathlib dependencies. The axiom reports contain only propext, Classical.choice and Quot.sound. The three main theorems are proved in the text. The finite calculations and partial formalization do not establish those theorems on their own.

## Archived files

The [Zenodo record](https://zenodo.org/records/25139435) contains the paper and source ZIP. For the exact files below, cite the version DOI above. The [all-versions DOI](https://doi.org/10.5281/zenodo.25139434) follows the latest edition.

After publication we downloaded both files without signing in. All 11 files in the ZIP matched [the corresponding GitHub snapshot](https://github.com/coracle-us/conjectures/tree/aa6868cb64532ed56aff01d1a9d0c6c11873d9cc/preprints/permutation-averages). From a fresh extraction on the release machine we repeated the Python and Lean checks and rebuilt the six-page PDF byte for byte. The build reused the local TeX bundle and pinned Lean dependencies.

The [current manifest](SHA256SUMS) covers the GitHub files. Alongside the sources, GitHub includes the PDF, this release note and the manifest. The GitHub README also links to the archive.

| File | SHA-256 |
| --- | --- |
| mcbee-2026-permutation-averages.pdf | `1a13abeeebeededec6a98e56666ada8729b40a5f5036aaa5f4ca34422fc4cdab` |
| mcbee-2026-permutation-averages-v1.0.zip | `a44ea6c9228c5ecc18d41c325aefa3ded1480fd1e839682d171428c5525ab8fa` |

## Hexagon edition

The [six-page Hexagon PDF](https://hexagonmath.org/pdf/2612.01530v1) includes Figure 1 on page 4. Its SHA-256 is `51cbf5166ddce49ff4b9f0f92601d2911b0604369c2c1c66cbe026400184373b`. Hexagon compiled the article with pdfLaTeX and added its identifier in the margin. The Zenodo edition includes running headers and page numbers.

On 13 December 2026 the [Hexagon source manifest](https://hexagonmath.org/api/v1/works/2612.01530v1/source) listed main.tex and range.pdf. Both hashes matched the files in the [Zenodo ZIP](https://zenodo.org/records/25139435/files/mcbee-2026-permutation-averages-v1.0.zip). The public Hexagon ZIP supplied only main.tex. In a clean directory, Tectonic 0.17.0 stopped at line 132 until we added [range.pdf](paper/range.pdf) alongside main.tex. With both files it produced all six pages.
