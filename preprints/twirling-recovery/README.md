# How much entanglement can collective twirling hide?

Jon McBee · Independent Researcher, Coracle · [ORCID](https://orcid.org/0009-0000-7524-4470) · December 12, 2026

[Unrefereed manuscript](manuscript.pdf) · [Standalone LaTeX source](paper/main.tex) · [Computational checks](proofs/README.md)

OpenAI Codex assisted substantially with the mathematical arguments, drafting, and computational checks.

## Result and scope

A common random unitary can erase entanglement. How well can separately measured reference particles preserve the distance to each allowed mixture of product partitions? For fixed local dimension, the manuscript derives worst-case loss of order `n²/(M+n²)` for `n` data particles and `M` fully separable reference particles. The upper bound uses one product reference and a deterministic recovery channel. The GHZ example supplies a lower bound for all fully separable references when every restricted partition is nontrivial. The results also address mixtures over specified partial-transpose tests.

For each input state, sufficiently many reference particles preserve its answers to all these membership tests simultaneously. The required number may depend on the state. The result concerns enlarged systems. The paper makes no claim to sharp constants, optimal dimension dependence, or efficient implementation.

## Guide for checking the claims

- Sections 2 and 3 give the measurement, conditioning argument, channel estimate and preservation of allowed partition classes.
- Section 4 derives the loss for the GHZ example. The product estimate precedes the averaging over separable mixtures.
- Section 5 proves the finite realization result and constructs a transferred observable. The GHZ illustration is self-contained.
- [Exact finite checks](proofs/README.md) exercise selected identities and examples. The general proofs are mathematical arguments in the paper. There is no Lean verification claim.

Bartlett, Rudolph, Spekkens and Turner developed reference-token decoding and reorientation. Skotiniotis, Dür and Sekatski identified the quadratic reference-size scale for macroscopic superpositions. The manuscript studies simultaneous distance control under arbitrary assignment of the references to blocks. Two companion drafts appear for context. Neither is needed to derive the stated bounds or run the checks.

## Build

The source uses the AMS article class and standard LaTeX packages. It has an inline bibliography. From this directory, compile with Tectonic and use the resulting `main.pdf`.

```sh
tectonic --only-cached --untrusted --outdir . paper/main.tex
```

This command assumes the required package bundle is already cached. The included PDF was built with Tectonic. The source also uses conventional pdfLaTeX syntax for submission.
