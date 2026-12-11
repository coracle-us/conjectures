# Preprint 14: Lieb's General Subgroup Permanental Dominance Conjecture for All Subgroups of $S_7$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25070492.svg)](https://doi.org/10.5281/zenodo.25070492)

**Author:** Jon McBee (Independent Researcher, Coracle · `jon@coracle.us` · ORCID [`0009-0000-7524-4470`](https://orcid.org/0009-0000-7524-4470))  
**Zenodo Preprint DOI (`v1.0`):** [`10.5281/zenodo.25070492`](https://doi.org/10.5281/zenodo.25070492) ([Zenodo Record](https://zenodo.org/records/25070492)) · **Concept DOI:** [`10.5281/zenodo.25070491`](https://doi.org/10.5281/zenodo.25070491)  
**Hexagon Math:** [`hexagon:2612.01250`](https://hexagonmath.org/abs/2612.01250) *(submitted, pending moderation; [receipt](https://hexagonmath.org/submit/5448d3cc-31aa-49e8-bbb8-4e6ddeac04d3))*  
**License:** CC BY 4.0

Complete resolution, zero-floating-point Python 3 standard-library verifier, exact positive-rational sparse rank-1 Walled-Brauer SOS certificates, and complete **Lean 4.33.1 + Mathlib kernel-verified formalization** for Lieb's general subgroup permanental dominance conjecture in order $n=7$ (**all $96$ subgroup conjugacy classes, $11{,}300$ subgroups, and $679$ irreducible characters**).

## Main Results

1. **All 89 Intransitive Classes ($10{,}788$ subgroups, $625$ irreps):**
   - $76$ direct-product classes ($543$ irreps) close via Lieb's block inequality, Schur's product theorem, and order $\le 6$ dominance.
   - $11$ subdirect index-2 / $(3,2,2)$ classes ($73$ irreps) close via exact subgroup indicator expansions and Clifford conjugation pairings.
   - $2$ higher-quotient Goursat classes in $S_4 \times S_3$ (`#72` $A_4 \times_{C_3} C_3$ and `#76` $S_4 \times_{S_3} S_3$; $9$ irreps) close via $D_4$-coset bounds and sharp $3 \times 3$ permanent inequalities.
2. **All 7 Transitive Classes ($512$ subgroups, $54$ irreps) — Zero Non-WB Cores:**
   - Elementary proofs cover $C_7$ ($7/7$, $(2,2,2,1)$ matchings + AM--GM), $D_7$ ($5/5$ via `lin_1`, 2D irreps, and index-3 downward reduction from $\operatorname{AGL}(1,7)$), $F_{21}$ ($5/5$ via index-2 reduction from $\operatorname{AGL}(1,7)$ and quadratic-residue restriction to $C_7$), $\operatorname{AGL}(1,7)$ ($6\mathrm{D}$), and $A_7$ ($7/9$ from $S_7$ parity).
   - Ordinary $S_7$ immanants ($15$ irreps) are prior-settled by Pate (1999) and Li (`arXiv:2609.13412`).
   - All remaining non-$S_7$ transitive irreps (including $\operatorname{PSL}(2,7)$ trivial!) and all $14$ nontrivial $S_7$ immanants lie strictly inside the $5$-block degree-$7$ homogeneous Walled-Brauer SOS cone $B_{5,2} + B_{4,3}$ over $\mathbb{Q}$, $\mathbb{Q}(\omega)$ ($\omega^2+\omega+1=0$), or $\mathbb{Q}(\beta)$ ($\beta^2+\beta+2=0$).
   - `certs/*.json` (`28` standalone files, `1.7 MB` total) provide exact positive-rational sparse rank-1 vector-norm certificates (`4,153,314` strict upper pairs total; reducing via the formalized $D_7$/$F_{21}$ reductions to `24` minimal Lean masters with `1,517,269` strict upper pairs, deduplicated into `768` unique terms / `1,062,615` pairs across `30` Lean shards).
3. **Complete Lean 4.33.1 + Mathlib Formalization (`Conjectures.LiebOrder7`):**
   - Headline theorem [`Conjectures.LiebOrder7.lieb_order7_all_subgroups`](../../formal/Conjectures/LiebOrder7/Main.lean) (wrapping `LiebOrder7.lieb_order7_all_subgroups`) quantifies unconditionally over every subgroup $H \le S_7$, every finite-dimensional irreducible complex representation $\rho$, and every $7 \times 7$ complex Hermitian PSD matrix $A$ (`61` modules, `28,919` LOC).
   - `49 / 49` Track 7 theorems in [`formal/audit_all_axioms.lean`](../../formal/audit_all_axioms.lean) depend strictly on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` `bv_decide`, `0` `unsafe`/`implemented_by`/`partial`/`CSimp`).

| Layer / Modules | Files | LOC | Key Formalized Theorems |
|:---|---:|---:|:---|
| `Defs7`, `FastWBSOS7`, `OrbitsS7`, `FastOrbits7`, `Order7Base` | 5 | 4,448 | $S_7$ Perm engine, $\mathbb{Z}/\mathbb{Z}[\omega]/\mathbb{Z}[\beta]$ evaluators, WB-SOS soundness |
| `Intransitive7` | 1 | 5,754 | `order7_intransitive_dominance` (all 89 classes, 625 irreps) |
| `TransitiveClassify7`, `CharTable*` | 12 | 4,326 | `transitive_subgroup_S7_classify`, exact tables & completeness |
| `CertsS7E` | 1 | 1,289 | `dominance_canonC7_all`, `dominance_canonD7_elem`, `dominance_canonF21_ind1` |
| `CertsS7_A7T0`, `S7T0..4`, `AS1..3` | 9 | 2,410 | `dominance_A7_split`, `dominance_S7_01..14` (142 terms) |
| `CertsS7_PSLT0..9`, `PSL0..2` | 13 | 3,570 | `dominance_PSL27_triv`, `3a`, `6`, `7`, `8` (190 terms) |
| `CertsS7_AGLT0..13`, `AGL0..3` | 18 | 6,662 | `dominance_AGL17_lin0..3` (436 terms) |
| `Order7Complete`, `Main` | 2 | 460 | `dominance_canonD7_triv`, `dominance_of_downward_3_7`, `dominance_canon*_all`, `order7_all_subgroups`, `Conjectures.LiebOrder7.lieb_order7_all_subgroups` |
| **Total (`Conjectures.LiebOrder7`)** | **61** | **28,919** | **49/49 audited theorems on `[propext, Classical.choice, Quot.sound]`** |

## Files

- [`main.tex`](main.tex) — Complete `amsart` manuscript.
- [`main.pdf`](main.pdf) — Compiled PDF.
- [`verify_lieb7_all.py`](verify_lieb7_all.py) — Standalone zero-dependency, zero-floating-point Python 3 verifier across all $679/679$ irreps ($5{,}040$-permutation exact identities).
- [`verify_lieb7_intransitive.py`](verify_lieb7_intransitive.py) — Exact intransitive verifier (`89` classes, `625` irreps).
- [`certs/`](certs/) — $28$ exact positive-rational `sparse_rank1` certificates.
- [`transitive_s7_data.json`](transitive_s7_data.json), [`s7_lattice.json`](s7_lattice.json) — Group class & subgroup lattice tables checked directly by the verifiers.
- [`AUDIT_AND_LEAN_BLUEPRINT.md`](AUDIT_AND_LEAN_BLUEPRINT.md) — Lean 4.33.1 formalization architecture and benchmark plan.

## Reproducibility

```sh
# Standalone zero-FP Python 3 verification (all 96 classes, 679 irreps)
python3 verify_lieb7_all.py

# Kernel-verified Lean 4.33.1 + Mathlib formalization (61 modules, 49 audited theorems)
(cd ../../formal && lake build Conjectures.LiebOrder7.Main && lake env lean audit_all_axioms.lean)

# Rebuild PDF
/opt/homebrew/bin/tectonic main.tex
```
