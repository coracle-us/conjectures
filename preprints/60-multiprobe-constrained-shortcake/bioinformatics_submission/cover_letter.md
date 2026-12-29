# Cover Letter — *Bioinformatics* (Original Paper, Sequence Analysis)

**Date:** December 28, 2026  
**To:** Associate Editor, Sequence Analysis, *Bioinformatics* (Oxford University Press)  
**Manuscript Title:** *Exact Bounded-Length Multi-Probe and Biochemically Constrained Double-Stranded $k$-mer Library Design*  
**Author:** Jon McBee (Independent Researcher, Coracle; `jon@coracle.us`; ORCID `0009-0000-7524-4470`)

---

Dear Associate Editor,

Please find enclosed my Original Paper submission entitled **"Exact Bounded-Length Multi-Probe and Biochemically Constrained Double-Stranded $k$-mer Library Design"** for consideration in the Sequence Analysis section of *Bioinformatics*.

Universal protein-binding microarrays (PBMs; Berger *et al.*, *Nat. Biotechnol.* 2006; Philippakis, Qureshi, Berger, and Bulyk, *J. Comput. Biol.* 2008) and synthetic cis-regulatory / MPRA oligonucleotide libraries (Smith *et al.*, *Genome Biol.* 2013) rely on compact sets of bounded-length double-stranded DNA (dsDNA) probes covering every $k$-mer binding site on either Watson–Crick strand. In *Bioinformatics* 29(13):i71–i79 (2013; corrigendum 31(8):1340, 2015), Orenstein and Shamir introduced `ShortCAKE`, which constructs a single circular reverse-complement ($\operatorname{rc}$)-complete DNA sequence and slices it into overlapping probes of length $L$. However, physical arrays and oligo pools synthesize *thousands of separate linear probes* and enforce strict biochemical exclusions against homopolymer runs and Type II / Type IIS Golden Gate restriction sites (`EcoRI`, `BsaI`, `BsmBI`). Slicing a single circular sequence unnecessarily pays the full palindrome-matching overhead at even $k$, while under biochemical motif exclusions `ShortCAKE`'s palindrome-matching formulation breaks down completely because surviving legal palindromes have *odd cardinality* and motif deletions create multi-unit vertex imbalances and odd-degree self-reverse-complement fixed vertices even at odd $k$.

This manuscript resolves both the exact bounded-length multi-probe problem and the biochemically constrained dsDNA library design problem, backed by zero-Mathlib Lean 4.33.1 formal verification (`0 sorry`), an exact LP-dual-certified C++20 constructive solver, and an independent zero-code-reuse Python verifier:

1. **Generalized $\operatorname{rc}$-Eulerian halving, closed-form palindrome imbalance $I_q(2m) = q^m - q$, and exact multi-probe endpoint absorption:** We prove a necessary-and-sufficient $\operatorname{rc}$-Eulerian halving theorem for balanced directed multigraphs with fixed vertices $V^{\operatorname{rc}} = \{w : \operatorname{rc}(w) = w\}$ ($\operatorname{out}_G(w)$ even for all $w \in V^{\operatorname{rc}}$), yielding the exact odd-$k$ probe formula $P_q(2m+1, L) = \lceil q^{2m+1}/(2(L-2m))\rceil$. For even $k = 2m$, we prove and kernel-verify in Lean 4.33.1 that $\operatorname{in}_{\mathcal{P}}(v) = \operatorname{out}_{\mathcal{P}}(v) = 1$ holds if and only if $v$ is one of the $q$ alternating $2$-periodic words $a\bar{a}a\cdots a$, establishing $I_q(2m) = q^m - q$ and zero-waste probe threshold $N_0 = (q^m - q)/2$. Paired with an $O(M)$ $\operatorname{rc}$-preserving modulo-$W$ trail splicer that eliminates end-of-trail remainder slack, our solver attains the exact lower bound with **zero optimality gap across $82 / 82$ unconstrained benchmarks**—reducing universal $10$-mer Agilent $36$-bp PBM arrays from `ShortCAKE`'s $19{,}512$ probes to the unconditional information-theoretic minimum **$19{,}438$ probes** ($-74$ probes, $-2{,}682$\,bp; $20{,}185$ vs.\ $20{,}263$ at $L = 35$) and saving $422$ probes ($14{,}758$\,bp) at $k = 12, L = 35$.
2. **Unified Edmonds Blossom reduction, new four-letter DNA parity obstructions, and biochemically constrained dsDNA libraries:** For any $\operatorname{rc}$-closed motif set $\mathcal{F} \subset \Sigma^{\le k}$, we prove the parity identity $I_{\mathcal{F}}(k) \equiv F_{\mathrm{odd}} \pmod{2}$ and reduce exact $N$-probe transition overhead $\operatorname{cost}_{\mathcal{F}}(k; N)$ across all $0 \le N \le N_0(\mathcal{F}, k) = (I_{\mathcal{F}}(k) + F_{\mathrm{odd}})/2$ to cardinality-$(N_0 - N)$ general-graph weighted Blossom matching on a unified token multiset $\mathcal{T} = S^+ \sqcup W_{\mathrm{odd}}$. Across `Homo4+GG` and `Homo5+GG` ($k = 6..10$), global LP-dual certification over up to $87.3$ million token pairs uncovers both odd-$k$ fixed-vertex parity gaps ($+7, +34, +13$\,bp) and a $k = 10$ four-letter DNA even-palindrome parity gap ($37{,}304 > 37{,}301$\,bp) where min-cost circulation fails, while multi-probe endpoint absorption constructs $40$ motif-free dsDNA libraries saving **$1{,}376$** (`Homo4+GG`) and **$554$** (`Homo5+GG`, $0$-gap) Agilent $36$-bp probes at $k = 10$.

**Declarations & Open Reproducibility.** This manuscript represents original work, has not been published previously, and is not under consideration by any other journal. An open-access preprint and full verification archive—including all C++20 solvers, independent zero-code-reuse Python verifiers, JSON LP-dual certificates, $138$ verified probe, witness, and circular sequence files, and Lean 4.33.1 formalizations—are permanently archived under the MIT / CC BY 4.0 licenses on Zenodo (Version 1.0 DOI: `10.5281/zenodo.25732253`, <https://doi.org/10.5281/zenodo.25732253>; Concept DOI: `10.5281/zenodo.25732252`, <https://doi.org/10.5281/zenodo.25732252>) and GitHub (`https://github.com/coracle-us/conjectures`). This work was conducted independently with no external or corporate funding, and the author declares no competing financial interests. AI-assisted research tooling (Google Antigravity) is transparently disclosed in the manuscript in accordance with Oxford University Press policy.

**Suggested Reviewers:**
1. **Dr. Yaron Orenstein** — Associate Professor, Dept. of Computer Science and AI & Faculty of Life Sciences, Bar-Ilan University, Ramat Gan, Israel.
2. **Dr. Martha L. Bulyk** — Professor of Medicine & Pathology, Division of Genetics, Brigham and Women's Hospital and Harvard Medical School, Boston, MA, USA.
3. **Dr. Samantha J. Riesenfeld** — Associate Professor, Pritzker School of Molecular Engineering & Dept. of Medicine, University of Chicago, Chicago, IL, USA.
4. **Dr. Rayan Chikhi** — Director of Research, Department of Computational Biology, Institut Pasteur, Paris, France.

Thank you very much for considering this manuscript.

Sincerely,

**Jon McBee**  
Independent Researcher (Coracle)  
Email: `jon@coracle.us` | ORCID: `0009-0000-7524-4470`
