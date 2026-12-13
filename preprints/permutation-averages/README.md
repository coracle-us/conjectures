# Permutation averages of balanced real stable forms

Jon McBee · [ORCID 0009-0000-7524-4470](https://orcid.org/0009-0000-7524-4470) · 12 December 2026 · Version 1.0 · Unrefereed preprint

[Manuscript](https://github.com/coracle-us/conjectures/blob/main/preprints/permutation-averages/manuscript.pdf) · [LaTeX source](paper/main.tex) · [Exact examples](proofs/witnesses.py) · [Supporting Lean proofs](proofs/Pencil.lean) · [Licenses](LICENSES.md)

[Version 1.0 DOI 10.5281/zenodo.25139435](https://doi.org/10.5281/zenodo.25139435) · [Hexagon 2612.01530v1](https://hexagonmath.org/abs/2612.01530v1) · [Zenodo record](https://zenodo.org/records/25139435) · [All versions](https://doi.org/10.5281/zenodo.25139434) · [Release checks](RELEASE.md)

## What survives averaging?

Take a homogeneous real stable polynomial of degree d in m variables with nonnegative coefficients, value one at the all-ones vector and all first derivatives there equal to d/m. When does averaging the polynomial over a permutation group preserve stability for every such input?

- For degrees one and two, every group works.
- In degree three the trivial group works, as do transitive groups on two or three variables. A cyclic average of a ternary cubic can succeed where averaging over a single swap fails.
- In degrees four and above, only the trivial group works.

The same calculation gives the full range of the mixed discriminant for three trace-one positive semidefinite matrices of order three summing to the identity, at each fixed Frobenius distance from the center. We use the coefficient of the product of the three variables without division by six. The third theorem gives a sharp uniform commutator bound. The last page of the paper places the results in relation to prior work.

## Exact calculations

From the root of this folder or the extracted source package, run the following with Python 3.11 or newer. It uses only the standard library and no network.

~~~sh
python3 -I -B -S proofs/witnesses.py
~~~

The two examples in Figure 1 have distances 9/10 and 6/5. Their mixed discriminants are 81/200 and 18/25. For each distance the code uses exact arithmetic in a real basis with a nonidentity Gram matrix. It checks the metric, positivity, traces, sum, distance, squarefree coefficient, all three commutators and inequality (4). In the printed output w is the larger root of w² + w + 1 = 3s, with s equal to half the squared distance.

The program also multiplies the linear factors of the counterexamples on the test line for 2 to 64 variables. Expect 2,016 quartic, 1,953 proper-orbit cubic and 61 transitive cubic parameter checks and a final PASS. These counts refer to choices of variable count and orbit size. The universal classification is proved in the text.

## Formal scope

After installing Lean through elan, use the included toolchain and pinned dependency manifest in the proofs folder.

~~~sh
cd proofs
lake exe cache get
lake env lean Pencil.lean
~~~

The first setup can require network access and a substantial Mathlib download. With the dependencies already installed and built, the last command runs locally. Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474 were used. The ten axiom reports use only propext, Classical.choice and Quot.sound.

| Manuscript | Mechanically checked statements |
| --- | --- |
| Page 2 | Two scalar discriminant signs for the cubic counterexamples |
| Pages 3–4 | Weighted determinant, Fourier product identity, existence of weights, positivity of the auxiliary polynomial and projection to the scalar interval |
| Page 5 | Signed boundary parameter, singular-value spread inequality and final scalar implication in (4) |

The stability classification, matrix representation, spectral reductions and sharpness argument rely on the written proofs.

## Rebuild the paper

[Download the complete source ZIP](https://zenodo.org/records/25139435/files/mcbee-2026-permutation-averages-v1.0.zip) for the TeX, figure and verification files. If you started with the Hexagon source download, put [range.pdf](paper/range.pdf) next to main.tex before compiling. Figure 1 uses that file.

The source includes the vector figure. A TeX engine with the packages imported in [main.tex](paper/main.tex) can typeset the body from the paper folder. For the complete PDF with running heads, page numbers and regenerated figure, run the following at the root of the source package in a Python environment with ReportLab 4.4.9, pypdf 6.21.4 and Tectonic 0.17.0 on the executable path.

~~~sh
python3 -I -B paper/build.py
~~~

The builder writes manuscript.pdf at the root of the package. Set TECTONIC_CACHED_ONLY=1 for offline compilation with a prepared Tectonic bundle. A fixed build time makes the output deterministic on the tested setup. Different TeX bundles, fonts or software versions can change the bytes.

## Research disclosure

Jon McBee directed the research. OpenAI Codex developed the arguments, drafted the manuscript and performed computational and internal checks. Earlier exploration used Gemini and Claude. The text is primarily AI-generated. No human verification, peer review or certification of priority is claimed.
