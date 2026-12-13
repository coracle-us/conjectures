# Exact reachability from PPT Bose extensions

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · December 13, 2026

[Manuscript](manuscript.pdf) · [LaTeX source](paper/main.tex) · [Exact checks](verify/)

**Unrefereed preprint.** Jon McBee directed the investigation. OpenAI Codex contributed extensively to the mathematics, proof checks and writing. The text is primarily AI-generated. No human verification or peer review is claimed.

## Which states can the parties prepare?

Fix the output dimensions and a number of copies at each site. The source has local symmetric-subspace support and is positive under partial transpose (PPT) for every subset of the individual registers. Each party receives only one register. The source may be chosen separately for each target and protocol.

Three procedures give exactly the same set of output states.

1. Product projection with positive success probability and one extra input dimension per site.
2. A separable operation with positive success probability on arbitrary finite input spaces.
3. Deterministic local operations and classical communication in a finite tree, after discarding the public transcript and auxiliary systems.

This equivalence concerns which targets are attainable. Optimal success probabilities may differ. It gives no deterministic conversion procedure for a prescribed source. For quantitative costs, see the separate [local filtering preprint](https://zenodo.org/records/25158501).

Theorem 4 gives a finite semidefinite test. Once every copy count is sufficiently large, Theorem 2 characterizes the attainable PPT targets by membership in the real affine span of the separable states in the target's minimal PPT face. The threshold depends only on the output dimensions. The paper gives no practical bound on computational cost.

## Reproduce the finite checks

Theorem 3 classifies when the attainable set is closed. Its four exclusions use exact finite rank calculations. The other results rely on written proofs. Run these commands from this directory using Python 3.9 or later with assertions enabled. No additional packages are needed.

~~~sh
cd verify
python3 -I -B -W error check.py --rows
python3 -B -W error check_minimal.py
python3 -B -W error obstruction_mod.py
python3 -B -W error check_tiles.py
~~~

[The independent check](verify/check.py) derives transposed kernels from the density matrices and also tests the listed kernels. The table gives the nonzero determinant residues modulo 101 for three versions of the rank calculation. The last column uses a smaller system obtained by restricting the support.

| Ordered dimensions | Unknowns | Derived kernels | Listed kernels | Reduced system |
|---|---:|---:|---:|---:|
| 2, 2, 2 | 78 | 63 | 38 | 31 |
| 2, 4 | 78 | 50 | 51 | 19 |
| 4, 2 | 210 | 26 | 57 | 50 |
| 3, 3 | 171 | 9 | 47 | 92 |

## Background

See [Doherty, Parrilo and Spedalieri](https://arxiv.org/abs/quant-ph/0308032) for the hierarchy and filtering, [Navascués, Owari and Plenio](https://arxiv.org/abs/0906.2731) for approximation before filtering, [Zeiss, Lemma 9](https://hexagonmath.org/pdf/2612.00375v1#page=7) for moment positivity and [Lombardi, Perrucci and Roy, Theorem 1.4.3](https://arxiv.org/pdf/1404.2338#page=8) for the uniform degree bound.
