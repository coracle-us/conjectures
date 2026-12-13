# PPT states that multiply every Schmidt number

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · December 12, 2026

[Manuscript](manuscript.pdf) · [TeX source](paper/main.tex) · [Lean proof guide](proofs/lean/README.md)

**Unrefereed preprint.** OpenAI Codex contributed extensively to the mathematical arguments, formalization, computation and writing. The preprint is primarily AI-generated and has not undergone human review.

## Result

For each integer \(s\ge 2\), a single state \(\tau\) with positive partial transpose (PPT) satisfies

\[
  \operatorname{SN}(X\otimes\tau^{\otimes n})
  =s^n\operatorname{SN}(X)
\]

for every finite bipartite state \(X\) and every integer \(n\ge 0\). The partial transpose of \(\tau\) has Schmidt number two. The family comes from [Ishizaka](https://arxiv.org/abs/quant-ph/0403016) and [Piani and Mora](https://arxiv.org/abs/quant-ph/0607061). The paper studies its action on arbitrary partners, the corresponding two-way block positivity test and the optimal probability of exact conversion with a maximally entangled seed.

## Reproduce the checks

From this directory, run the following command with Python 3.11 or later. It uses only the standard library.

```sh
python3 -B proofs/check_evidence.py
```

The [main calculation](proofs/verify/multiplier.py) reproduces the [exact arithmetic certificate](proofs/certs/multiplier.json). A [second calculation](proofs/verify/independent.py) reproduces the [control examples](proofs/certs/independent.log), including complex contractions and repeated conversion. These examples test conventions and finite instances.

The same command compares 64 source and configuration hashes with the saved Lean build and audit records. It checks module coverage and the recorded axiom union for 52 modules across three packages. These are checks of archived evidence. To replay the formal proofs independently, see the [formal statements and scope](proofs/lean/wb_multiplier_kernel/README.md). Use Lean 4.33.1 and a populated external package cache pinned by the supplied Lake manifests, including Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. External packages retain their own licenses and are supplied separately. In a fresh copy, set `PACKAGES` to the absolute path of that cache's `.lake/packages` directory and run

```sh
for layer in wb_rect_kernel wb_rect_kernel/schmidt wb_multiplier_kernel
do
  (
    cd "proofs/lean/$layer" &&
    mkdir -p .lake &&
    ln -s "$PACKAGES" .lake/packages &&
    python3 -B check.py &&
    python3 -B check.py --fresh-source --axioms-only
  ) || exit 1
done
```

The Lean development proves the exact multiplier, the two-way tensor test, activation thresholds and the optimal weight for exact conversion. It exhibits a one-way protocol and proves an upper bound for a larger class of maps. The general limiting criterion, approximate-target bound and asymptotic arguments rely on the written proofs.

The supplied PDF was built with Tectonic. To rebuild with pdfLaTeX, run `pdflatex -halt-on-error main.tex` twice from the `paper` directory.
