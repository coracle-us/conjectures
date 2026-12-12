# Which separability properties of Werner states survive a change of dimension?

Jon McBee · [ORCID 0009-0000-7524-4470](https://orcid.org/0009-0000-7524-4470) · December 12, 2026 · Unrefereed preprint

[Manuscript](manuscript.pdf) · [TeX source](paper/main.tex) · [Exact four-site checks](proofs/check.py)

## Main result

Compare two multipartite Werner states in local dimensions `2 ≤ d < D` that have the same expectation for every permutation. Both states must exist. [Huber, Klep, Magron and Volčič, Corollary 5](https://arxiv.org/abs/2108.08720) established dimension independence for full separability.

Theorem 1 characterizes the fixed partitions for which **every** matched pair agrees on separability. Either at most one group has more than one site, or the smaller dimension is two and the partition has at least three groups. For a fixed bipartition this leaves exactly the cuts isolating a single site. The same criterion holds for positive partial transpose (PPT) on a fixed cut.

Theorem 2 treats mixtures over cuts. For every such dimension pair and every number of sites at least four, there are matched states with the larger state separable across one cut and the smaller state outside the convex hull of states PPT across some cut. This is an existence result. The paper gives no general decision algorithm for PPT mixtures.

## A four-site example

Theorem 3 and Section 2 give a compact example. In cycle classes `(identity, 2, 3, 22, 4)` take moments `(1, x, c, x, c)` with `c = (3x − 1)/2`. For `1/4 ≤ x ≤ 1/3` all four singleton cuts are separable. The three balanced cuts are separable exactly when `x ≥ (3a − 2)/(11a − 10)` in local dimension `a`.

At `x = 7/23`, all three balanced qubit cuts have a negative partial transpose. The qutrit match is separable across each of the seven cuts, with decompositions that can depend on the cut. Neither state is fully separable. Both are biseparable, so this example illustrates Theorem 3 and does not witness Theorem 2.

The balanced witness uses the two-pair inequality from [Vollbrecht and Werner, Example 7](https://arxiv.org/abs/quant-ph/0010095) and reproduces [McBee, Theorem 3](https://doi.org/10.5281/zenodo.25108469) up to scale. The family here matches all 24 moments with data realizable on qubits. The Bose extension argument uses the measure-and-prepare identity of [Navascués, Owari and Plenio, Theorem 2](https://arxiv.org/abs/0906.2731).

## Reproduction

From this directory, use Python 3.9 or later with assertions enabled. Only the standard library is needed.

```sh
python3 -B proofs/check.py
```

The first test checks the ensemble formulas for all 24 permutations, including balanced thresholds in dimensions 2 through 10. The second reconstructs the physical matrices from the moments and uses integer Schur complements to check all seven partial transposes at four values of x in each of three dimensions. Expect 84 cut tests and exit status zero. The checks corroborate finite instances. The general results rely on the mathematical arguments in the paper.

To rebuild the PDF with Tectonic and its required resources already cached, run the following commands in a fresh copy of this directory.

```sh
tectonic --only-cached --untrusted --outdir . paper/main.tex
mv main.pdf manuscript.pdf
```

## AI disclosure

The author used OpenAI Codex in the research, calculations, manuscript preparation and verification. The work has not undergone independent human peer review.
