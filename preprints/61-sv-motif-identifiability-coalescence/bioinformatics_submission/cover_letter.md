# Cover Letter — *Bioinformatics* (Original Paper, Genome Analysis)

**Date:** December 28, 2026  
**To:** Associate Editor, Genome Analysis, *Bioinformatics* (Oxford University Press)  
**Manuscript Title:** *Exact Combinatorial $(\delta,\varepsilon)$-Identifiability of Structural Variants and Optimal Multi-Color Motif Panel Design Under Optical Coalescence*  
**Author:** Jon McBee (Independent Researcher, Coracle; `jon@coracle.us`; ORCID `0009-0000-7524-4470`)

---

Dear Associate Editor,

Please find enclosed my Original Paper submission entitled **"Exact Combinatorial $(\delta,\varepsilon)$-Identifiability of Structural Variants and Optimal Multi-Color Motif Panel Design Under Optical Coalescence"** for consideration in the Genome Analysis section of *Bioinformatics*.

Optical genome mapping (OGM) is widely used alongside long-read sequencing to finish telomere-to-telomere human assemblies and resolve complex structural variants (SVs), yet motif-panel selection has lacked an exact SV-identifiability theory. Recently in *Bioinformatics*, Nogin *et al.* (*Bioinformatics* 39(10):btad601, 2023; `PatternCode`) formulated optimal OGM labeling design via noisy-channel mutual information for *fragment-to-reference origin localization* on a static reference genome. However, localizing molecules on a static reference does not characterize when a genuine structural variant produces an unoriented, $\delta$-coalesced multi-color barcode indistinguishable within sizing tolerance $\varepsilon$ from the wild-type reference or from a different SV class—an especially acute problem for recurrent human inversions mediated by non-allelic homologous recombination (NAHR) across flanking inverted low-copy repeats (LCRs; Porubský *et al.*, *Cell* 185(11):1986–2005, 2022).

This manuscript closes this theoretical and algorithmic gap with machine-checked Lean 4.33.1 proofs (`0 sorry`), $1.6 \times 10^6$ exact `__int128` randomized and adversarial verification trials (`0` mismatches), and a $0.00\%$-gap branch-and-bound integer linear program (ILP):

1. **Exact $(\delta,\varepsilon)$-SV aliasing, NAHR nucleotide $t$-invariance, and cross-SV confusion:** Using drift-free half-integer double-stranded motif midpoints and proving physical $180^\circ$ rotation equivariance for point-spread-function centroid superposition (versus left-anchor failure), we establish exact necessary and sufficient $(\delta,\varepsilon)$-invisibility criteria for inversions (including a dihedral $\varepsilon=0$ orbit-collapse theorem and formal counterexamples for boundary-coalescence cluster splitting and exact $\varepsilon=0$ two-color bridge hiding). For any inverted-LCR locus $G = F_L R C \operatorname{rc}(R) F_R$ undergoing NAHR at arbitrary homologous offset $t \in [0..L_R]$, we prove the exact sequence identity $\operatorname{Inv}(a(t),b(t))(G) = F_L R \operatorname{rc}(C)\operatorname{rc}(R) F_R$: all repeat labels satisfy $v_L = v_R$ identically regardless of repeat length or color count, collapsing identifiability strictly to the unique core $C$. Combining this with our cross-SV confusion theorems (inversions versus unlabeled paired indels; tandem duplications versus insertions, including sub-$\delta$ $L \le 2\varepsilon$ invisibility), we prove that $100\%$ of single-color two-site core inversions fail unique identifiability, whereas $100\%$ of heterochromatic ($c \ge 2$) two-site cores are uniquely identifiable for all spacings and all $\varepsilon \ge 0$.
2. **Certified $0.00\%$-gap multi-color motif-panel ILP across human GC/CpG isochores:** Because multi-motif SV identifiability exhibits both $0+0 \to 1$ dichromatic synergy and $1+1 \to 0$ monochromatic pooling cancellation / polychromatic bitwise-OR "white-out," linear set cover is invalid. Using a superadditive $\delta$-block coalescence lower bound and an exact active-window coverage upper bound, our C++20 solver optimizes across `REBASE-40` and all $\binom{2080}{3} \approx 1.50 \times 10^9$ canonical 6-mer triples to certified $0.00\%$ gap. Across a $9.238$\,Mbp five-isochore human GC/CpG-depletion and NAHR benchmark ($200$ SVs at $\delta=1000$\,bp, $\varepsilon=50$\,bp), we show that $49.1\%$ ($80/163$) of reference-departing `CTTAAG` (`DLE-1`) calls suffer cross-SV confusion, leaving only $41.5\%$ uniquely identifiable ($33\%$ on NAHR inversions). Optimal multi-color panels raise unique identifiability to $57.5\%$ (*HpaI*+*XhoI*) and $64.5\%$ (3-color 6-mers) with zero added coalescence ($\le 98.6$/Mbp), and to $70.5\%$ (*HpaI*+*XhoI*+*ClaI*) and $74.5\%$ globally under a two-enzyme coalescence budget ($\le 161.2$/Mbp), lifting NAHR inversion identifiability from $33\%$ to $73\%$. We also ship a zero-dependency exact `Fraction` FASTA+VCF runner for public `T2T-CHM13v2.0` / `GRCh38` references and GIAB `HG002`.

**Declarations & Public-Data Compliance.** This manuscript represents original work, has not been published previously, and is not under consideration elsewhere. All mathematical models, parameters, enzyme catalogs, and evaluation runners rely exclusively on public academic literature and public genomic resources (`T2T-CHM13v2.0`, `GRCh38`, GIAB `HG002`, and `REBASE`) with zero proprietary hardware constants or closed data. An open-access preprint and complete verification bundle (C++20 solvers/fuzzers, zero-code-reuse pure-Python `Fraction` verifiers, ILP certificates, and Lean 4.33.1 formalizations) are permanently archived under the MIT / CC BY 4.0 licenses on Zenodo (Version 1.0 DOI: `10.5281/zenodo.25732270`, <https://doi.org/10.5281/zenodo.25732270>; Concept DOI: `10.5281/zenodo.25732269`, <https://doi.org/10.5281/zenodo.25732269>) and GitHub (`https://github.com/coracle-us/conjectures`). This work received no external or corporate funding, the author declares no competing financial interests, and AI-assisted research tooling (Google Antigravity) is transparently disclosed in accordance with Oxford University Press policy.

**Suggested Reviewers:**
1. **Dr. Yoav Shechtman** — Associate Professor, Department of Biomedical Engineering, Technion – Israel Institute of Technology, Haifa, Israel.
2. **Dr. Yuval Ebenstein** — Professor, School of Chemistry, Tel Aviv University, Tel Aviv, Israel.
3. **Dr. David Porubský** — Department of Genome Sciences, University of Washington, Seattle, WA, USA.
4. **Dr. Mihai Pop** — Professor, Department of Computer Science & Center for Bioinformatics and Computational Biology, University of Maryland, College Park, MD, USA.

Thank you very much for considering this manuscript.

Sincerely,

**Jon McBee**  
Independent Researcher (Coracle)  
Email: `jon@coracle.us` | ORCID: `0009-0000-7524-4470`
