# Cover Letter — *Bioinformatics* (Original Paper, Sequence Analysis)

**Date:** December 28, 2026  
**To:** Associate Editor, Sequence Analysis, *Bioinformatics* (Oxford University Press)  
**Manuscript Title:** *Canonical Minimizers Can Beat Every Forward Minimizer at Even $k$: Exact Rational Optima, Tie-Breaking Parity, and the Reverse-Complement Decycling Dichotomy*  
**Author:** Jon McBee (Independent Researcher, Coracle; `jon@coracle.us`; ORCID `0009-0000-7524-4470`)

---

Dear Associate Editor,

Please find enclosed my Original Paper submission, *"Canonical Minimizers Can Beat Every Forward Minimizer at Even $k$: Exact Rational Optima, Tie-Breaking Parity, and the Reverse-Complement Decycling Dichotomy,"* for consideration in the Sequence Analysis section of *Bioinformatics*.

Over the past two years, *Bioinformatics* has published the foundational modern theory of $k$-mer sketching and sampling density, including Marçais, Elder, and Kingsford's analysis of reverse-complement sketching in *$k$-nonical space* (*Bioinformatics* 40(11):btae629, 2024) and Kille *et al.*'s near-tight lower bound on forward sampling schemes (*Bioinformatics* 41(1):btae736, 2025), alongside Shur, Tziony, and Orenstein's exact minimum-density forward minimizer solver `OptMini` (2025–2026). All three works highlight a central open gap: real genomic tools operate on double-stranded DNA via canonical ($k$-nonical) schemes, which violate forwardness and break single-stranded rank independence, leaving exact canonical density optima and reverse-complement minimum decycling sets (`rc-MDS`) uncharacterized.

This manuscript resolves both questions in exact rational arithmetic and zero-Mathlib Lean 4.33.1 proofs (`803` LOC, `11` headline theorems, `0 sorry`), overturning two widely held expectations:

1. **Canonical minimizers strictly outperform *every* forward minimizer at even $k$ for small windows, while Mode-A forward schemes face an infinite-family Kille obstruction:** Combining an $O(n^2 2^n)$ SOS-Zeta subset dynamic program with `dsUHS`-pruned monotone-bitset branch-and-bound (`Canonical-OptMini`), we compute exact global optima on four-letter DNA ($q=4, k=2$) over all $10! = 3{,}628{,}800$ canonical orders versus all $16! \approx 2.09 \times 10^{13}$ forward orders, proving $d_{\mathrm{can}}^* = 159/256 < 81/128 = d_{\mathrm{fwd}}^*$ at $w=2$ and $467/1024 < 469/1024$ at $w=3$ (and strict wins across all $w \in [2..6]$ on binary $k=2$, plus tight attainment of $g'_2(2,k)$ at $k=2,4,6$, beating all $64! \approx 1.27 \times 10^{89}$ forward orders at $k=6$). We prove a closed-form $w=2$ homopolymer symmetry-breaking theorem, formalize the forwardness of innermost canonical tie-breaking (Groot Koerkamp and Martayan, 2025) and the $(w\text{ even}, k\text{ odd})$ palindromic-window parity obstruction, and prove an infinite-family theorem showing that *no* Mode-A strand-equivariant forward scheme can attain $g_q(2r+1, 2r+2)$ ($r \ge 1$, even $q \ge 2$)—whereas single-stranded DNA forward schemes attain $g_4(3,4) = 439/1024$ and $g_4(3,19) = 3198579280805/8796093022208$ tightly (and non-forward canonical `T2`/`T2A` attains $g_2(3,4) = 7/16$).
2. **Exact `rc-MDS` parity dichotomy and practical double-wedge DNA sketching:** Under a half-shifted cyclotomic Fourier embedding $\widetilde{Z}$, reverse complementation acts as exact reflection across the imaginary axis, yet de Bruijn phase drift places the attractor and repeller on the real axis (explaining why imaginary-axis Mykkeltveit cuts fail for all $k \ge 3$). Every tested even $k$ attains classical Mykkeltveit size $|\operatorname{rc-MDS}(q,k)| = M_q^*(k)$ (including DNA $k=2,4$: $10, 70$), whereas every odd $k \ge 3$ incurs a strict excess (DNA $k=3$: $30 > 24$; binary $k=3,5,7,9$: $+2, +4, +8, \le +14$, refuting naive $+2^m$ growth at $k=9$), proved via an antisymmetric topological potential theorem on $(k-1)$-mer palindromes. On a $2.0$\,Mbp five-isochore repeat-rich DNA benchmark ($k=2..16$), our zero-table double-wedge `RC-Mykkeltveit-T2` scheme lowers empirical density by $7.8\%$–$12.1\%$ below random canonical minimizers across $k \in [8..16]$ (dropping strictly below $2/(w+1)$ on all even $k \ge 8$), while canonical tie-breaking (`T2`/`T3`) eliminates read-strand tie discordance whenever $\ell = w + k - 1$ is odd ($0.000\%$ at $(12,8)$) and reduces discordance by up to $191\times$ relative to leftmost `T1` on even $\ell$.

**Declarations.** This manuscript represents original work and is not under consideration elsewhere. The open-access preprint and full verification archive are deposited on Zenodo (Version 2.0 DOI: `10.5281/zenodo.25738376`; Concept DOI: `10.5281/zenodo.25732235`) and GitHub (`https://github.com/coracle-us/conjectures`). This work received no external funding, the author declares no competing interests, and AI-assisted research tooling (Google Antigravity) is transparently disclosed in accordance with Oxford University Press policy.

**Suggested Reviewers.**
1. **Dr. Guillaume Marçais** — Assoc. Prof., Computational Biology Dept., Carnegie Mellon University, USA (`k`-nonical space & minimizer theory).
2. **Dr. Ragnar Groot Koerkamp** — ETH Zürich, Switzerland (co-author of Kille *et al.* forward density bounds, mod-minimizers, and innermost canonical tie-breaking).
3. **Dr. Yaron Orenstein** — Assoc. Prof., Computer Science & Life Sciences, Bar-Ilan University, Israel (`DOCKS`, decycling-set minimizers, and `OptMini`).
4. **Dr. Todd J. Treangen** — Assoc. Prof. of Computer Science, Rice University, USA (senior author of Kille *et al.*, *Bioinformatics* 2025).

Thank you for your consideration.

Sincerely,

**Jon McBee**  
Independent Researcher (Coracle)  
`jon@coracle.us` | ORCID: `0009-0000-7524-4470`
