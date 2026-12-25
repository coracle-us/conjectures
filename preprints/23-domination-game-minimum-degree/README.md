# The domination game on graphs of minimum degree three and four

**Jon McBee · Preprint 23 · Version 1.0 · 25 December 2026**  
**Zenodo DOI:** [`10.5281/zenodo.25633801`](https://doi.org/10.5281/zenodo.25633801)  
**All versions:** [`10.5281/zenodo.25633800`](https://doi.org/10.5281/zenodo.25633800) · [Release receipt](RELEASE.md)  
[Article](main.pdf) · [LaTeX](main.tex) · [Checks](verify/README.md)

On a graph with n vertices, the domination game lasts

- at most n/2 moves if every vertex has degree at least 4 (at most (4n − 3)/8 if Staller starts),
- at most 7n/13 moves if every vertex has degree at least 3 (at most (7n − 3)/13 if Staller starts).

The new cases are minimum degree exactly 4 and exactly 3, where the constants were 37/72 and 34/61 (Bujtás, 2015). The first bound gives Conjecture 1.2 of Bujtás, Iršič and Klavžar for minimum degree at least 4. It does not settle the conjecture, which remains open for minimum degree 2 and 3, including cubic graphs.

The proofs are by hand and self-contained. They refine Bujtás's weight method. The scripts in `verify/` recheck the arithmetic and test the strategies.

This is an unrefereed preprint. AI systems found and wrote the proofs, ran the checks and the literature search, and drafted the text, under the author's direction. There is no Lean formalization. The article is licensed under CC BY 4.0.
