# Preprint 16: From Schur-Product Obstructions to Minimal Permutation Patterns: Complete Classifications in the Decomposable and 321-Avoiding Classes

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25063252.svg)](https://doi.org/10.5281/zenodo.25063252)

**Author:** Jon McBee (Independent Researcher, Coracle · `jon@coracle.us` · ORCID [`0009-0000-7524-4470`](https://orcid.org/0009-0000-7524-4470))  
**Zenodo Preprint DOI (`v1.0`):** [`10.5281/zenodo.25063252`](https://doi.org/10.5281/zenodo.25063252) ([Zenodo Record](https://zenodo.org/records/25063252)) · **Concept DOI:** [`10.5281/zenodo.25063251`](https://doi.org/10.5281/zenodo.25063251)  
**Hexagon Math:** [`hexagon:2612.01262`](https://hexagonmath.org/abs/2612.01262) *(submitted, pending moderation; [receipt](https://hexagonmath.org/submit/0dc2797d-3419-400e-b75f-ca7c026ae5e5))*  
**License:** CC BY 4.0

## Main Results

1. **Calibration of the $S_{12}$ witness (Proposition 3.2):** Conceptual proof (without enumeration) that $A(a,b) \oplus B(r,s,t)$ is non-multiplicity-free iff $a,b \ge 3$ and $r,s,t \ge 2$, and pattern-minimal iff $(a,b;r,s,t) = (3,3;2,2,2)$.
2. **Complete Classification of $\oplus$-Decomposable Obstructions (Theorem 4.2):** Exactly **46** pattern-minimal non-multiplicity-free $\oplus$-decomposable permutations exist in all of $S_\infty$ (maximum size **14**; $S_6$: 2, $S_7$: 4, $S_8$: 6, $S_9$: 20, $S_{10}$: 4, $S_{11}$: 0, $S_{12}$: 2, $S_{13}$: 4, $S_{14}$: 4). Restricting to dominant ($132$-avoiding) summands leaves exactly **5** ordered (**3** unordered) pairs matching Stembridge's three basic shape pairs bijectively (Corollary 4.3).
3. **Failure of Shape-Only Minimality (Section 5):** $53142 \oplus 3412 \in S_9$ (minimal) vs. $53214 \oplus 3412 \in S_9$ (non-minimal, contains $4321 \oplus 3412$) share identical block Schur shapes $((4,2,1),(2,2))$ and identical Stanley symmetric function $s_{(4,2,1)} s_{(2,2)}$, proving that minimality depends on row--column dot pairing in the Rothe diagram.
4. **Complete Classification of $321$-Avoiding Obstructions (Theorem 6.3):** Exactly **30** pattern-minimal non-multiplicity-free $321$-avoiding permutations exist in all of $S_\infty$ (17 connected, 13 disconnected; maximum size **14**; $S_6$: 1, $S_7$: 2, $S_8$: 5, $S_9$: 4, $S_{10}$: 6, $S_{11}$: 0, $S_{12}$: 2, $S_{13}$: 4, $S_{14}$: 6), yielding 8 new $\oplus$-indecomposable counterexamples in $S_{12} \cup S_{13} \cup S_{14}$, including an $\ell=15$ witness in $S_{12}$.
5. **Complete Exhaustive $S_{12}$ Basis & Exact OEIS A224287(12) (Proposition 7.1):** Exhaustive multithreaded scan of all $254{,}946{,}810$ permutations in $\mathrm{Av}_{12}(\mathcal{B}_{189})$ establishes **exactly 12** pattern-minimal non-multiplicity-free permutations in $S_{12}$ (4 Klein-4 orbits, **every single one diagram-skew**, i.e., $D(w) \simeq \lambda/\alpha$ in Hopkins's diagram sense), yielding:
   $$\mathrm{OEIS\ A224287}(12) = 254{,}946{,}810 - 12 = 254{,}946{,}798,$$
   and bringing the verified pairwise-incomparable inventory beyond $S_{11}$ to **26** minimal obstructions ($S_{12}$: 12 [complete], $S_{13}$: 8, $S_{14}$: 6).

## Directory Layout

- `main.tex`, `main.pdf` — Complete manuscript compiled with `tectonic main.tex`.
- `lean/` — Pure **Lean 4.33.1** formalization (zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`):
  - `lean/MinimalMF/Basic.lean` — Rothe deletion, vexillary row-nestedness, $321$-avoiding disjointness, Theorem 4.2 non-vexillary right-summand reduction, Phase 1 calibration diagram formulas, dominance, and monotonicity.
  - `lean/MinimalMF/Extraction.lean` — Standardized subpattern extraction and unconditional incidence-witness extraction bounds ($k \le 4, 6, 8$ for all $n \in \mathbb{N}$).
  - `lean/MinimalMF/Skew321.lean` — Connected interior row deletion (`deleteInteriorConnected`) and symbolic arithmetic/cut-interleaving cores of Lemma 6.2 ($k \le 7, 5, 4$).
  - `lean/MinimalMF/Certificates.lean` — Pure-kernel (`by decide`) two-tableau Edelman--Greene witnesses for $S_9$, all 4 $S_{12}$ orbits, and flagship $S_{13}, S_{14}$ obstructions; vexillary and single-deletion checks on the listed elements of $\mathcal{M}_{\mathrm{non\text{-}rect}}$ (3), $\mathcal{M}_{\mathrm{non\text{-}fh}}$ (13), $\mathcal{M}_{\mathrm{non\text{-}nr}}^{\mathrm{fh}}$ (5); $S_9$ shape-only split; and kernel Lascoux--Schützenberger single-deletion minimality certificates for $S_9$ and all 4 $S_{12}$ orbits.
  - `lean/audit_axioms.lean` — Automated `#print axioms` audit across all 35 main declarations (strictly subset of `[propext, Classical.choice, Quot.sound]`).
- `verify/verify_all.py` — Zero-dependency Python verifier: exhaustively generates all vexillary bases through $S_8$ and all connected basic skew diagrams in Lemma 6.2's boxes (`21 G1, 29 G2a, 29 G2b, 36 G3a, 36 G3b`), constructs explicit diagram-skew bijections for all 12 $S_{12}$ obstructions, and verifies all 46 decomposable, 30 $321$-avoiding, $S_9$ split, and 26 obstructions past $S_{11}$ (including all $S_{13}, S_{14}$ deletions).
- `verify/s12_exhaustive.cpp` & `verify/bp189.json` — Watermark-audited multithreaded C++20 exhaustive $S_{12}$ search binary source and Billey--Pawlowski's 189 pattern list.
- `email_to_authors.md` — Draft outreach correspondence to Sara Billey, Brendan Pawlowski, Yibo Gao, Christian Gutschwager, and OEIS A224287 editors (**draft only — not yet sent**).

## Reproducing All Results

```bash
# 1. Standalone Python verification (~2 s)
python3 verify/verify_all.py

# 2. Pure Lean 4.33.1 build + axiom audit (~25 s)
cd lean && lake build && lake env lean audit_axioms.lean && cd ..

# 3. Exhaustive S_12 search (~2 min on 18 threads)
cd verify
clang++ -O3 -std=c++20 -pthread s12_exhaustive.cpp -o s12_exhaustive
./s12_exhaustive 12 1 0 bp189.json
cd ..

# 4. Rebuild PDF
tectonic main.tex
```

## Pre-Submission Checklist (Hold for Review)

- [x] Independent adversarial referee audits completed on Theorems A and B (zero unresolved gaps).
- [x] Pure Lean 4.33.1 build green (`lake build`) and axiom audit strictly standard (`audit_axioms.lean`).
- [x] Watermark-audited exhaustive $S_{12}$ search verified (`overflows = 0`, matches `A224287` on $S_6\dots S_{11}$).
- [x] Standalone `verify/verify_all.py` passes all 6 verification suites.
- [x] `main.pdf` compiled cleanly with zero undefined references or page-boundary warnings.
- [x] Zenodo `v1.0` preprint published (`10.5281/zenodo.25063252`; Concept DOI `10.5281/zenodo.25063251`).
- [ ] User review before arXiv (`math.CO`) upload and sending `email_to_authors.md` / OEIS `A224287` update.
