# Cover Letter — *Journal of Computational Biology* (Original Research Article)

**Date:** December 28, 2026  
**To:** Prof. Mona Singh, Editor-in-Chief, *Journal of Computational Biology* (Department of Computer Science, Princeton University)  
**Manuscript Title:** *Shortest Double-Stranded Sequences Covering All Spaced $k$-mers: Strand-Projection Duality, Parity Obstructions, and Palindrome-Barrier Collapse*  
**Author:** Jon McBee (Independent Researcher, Coracle; `jon@coracle.us`; ORCID `0009-0000-7524-4470`)

---

Dear Professor Singh,

Please find enclosed my manuscript entitled **"Shortest Double-Stranded Sequences Covering All Spaced $k$-mers: Strand-Projection Duality, Parity Obstructions, and Palindrome-Barrier Collapse"** for consideration as an Original Research Article in the *Journal of Computational Biology*.

Since Philippakis, Qureshi, Berger, and Bulyk's landmark *Journal of Computational Biology* study on universal protein-binding microarray (uPBM) sequence design (*J. Comput. Biol.* 15(7):655–665, 2008) and Orenstein and Shamir's double-stranded ($\operatorname{rc}$-complete) de Bruijn theory (*Bioinformatics* 29(13):i71–i79, 2013; corrigendum 31(8):1340, 2015), a fundamental divide has persisted between gapped motif biology and double-stranded covering combinatorics. On the one hand, Philippakis *et al.* characterized gapped-pattern coverage for single-stranded length-$q^k$ linear-feedback shift register sequences without reverse-complement halving, matching the combinatorial theory of single-stranded $I$-cycles (Cooper and Graham, *Ann. Comb.* 2004; Alhakim, Butler, and Graham, *INTEGERS* 2014). On the other hand, double-stranded $\operatorname{rc}$-complete minimum-length theory has been restricted strictly to *contiguous* $k$-mers ($M = 1^k$), where even-$k$ reverse-complement palindromes self-collide across opposite strands and enforce a strict superstring penalty above $M_q(2m) = (q^{2m}+q^m)/2$.

This manuscript establishes the first exact combinatorial and machine-checked theory of shortest circular and linear double-stranded sequences covering all spaced $k$-mers $M \in \{0,1\}^s$, uncovering four unexpected phenomena directly relevant to uPBM design and gapped $k$-mer regulatory kernels (`gkm-SVM`):

1. **Strand-projection duality and bidirectional separation of dsDNA coverage regimes:** We prove $\pi_M(\operatorname{rc}(u)) = \operatorname{rc}(\pi_{M^{\mathrm{rev}}}(u))$ for every spaced mask $M$ and window $u$. Consequently, while physical two-strand $5'\to 3'$ binding coverage $L_q^{\mathrm{ds}}(M)$ and top-strand $\operatorname{rc}$-quotient coverage $L_q^{\mathrm{quot}}(M)$ coincide identically for palindromic homodimer masks ($M = M^{\mathrm{rev}}$), they separate strictly in *both* directions for asymmetric masks ($M \ne M^{\mathrm{rev}}$, e.g., `11101` gives $11 > 10$ whereas `1000111` gives $10 < 11$ at $q=2, k=4$), showing that fixed-mask asymmetric sequence kernels must pair $(M, x)$ with $(M^{\mathrm{rev}}, \operatorname{rc}(x))$ rather than $(M, \operatorname{rc}(x))$.
2. **Shift-$1$ palindrome decoupling and beating contiguous $L_2(6) = 42$:** We characterize shift-$1$ palindrome overlaps under any palindromic mask via an acyclic alternating-matching graph $G_{\mathrm{shift1}}(M)$ yielding $q^{c(M)}$ transitions, enabling palindromic gapped seeds at $q=2, k=6$ to cut the contiguous palindrome tax by $66.7\%$ ($L_2^{\operatorname{rc}}(\texttt{100011110001}) = 38 < 42 = L_2(6)$).
3. **Universal all-span Mod-$4$ parity and self-mirrored Farkas obstructions vs. linear escape:** We prove a modulo-$4$ cyclic shift-difference invariant forcing $L_q^{\operatorname{rc}}(M) \ge M_q(4) + 1$ across *all* spans $s \ge 4$ at weight $k=4$ whenever $q \equiv 2 \pmod 4$ ($L_2^{\operatorname{rc}}(M) \ge 11 > 10$), alongside an alphabet-universal balanced-circulation Farkas dual whenever a submask translates onto its mirror ($\rho(A) = A + \tau$), and a uniform stride-$d$ comb decimation dichotomy ($L_q^{\operatorname{rc}}(M^{(k,d)}) \ge L_q(k)$). In contrast, linear probes with open endpoints escape all three circular traps to achieve zero wasted windows across every tested $k=4$ binary and $k=2$ DNA seed ($L_4^{\operatorname{rc},\mathrm{lin}}(\texttt{100001}) = 15$, $10$ windows).
4. **Asymmetric even-weight palindrome-barrier collapse to $q^{2m}/2$:** We prove that odd-span asymmetric even-weight masks with an active center base ($M_{(s-1)/2} = 1$) satisfy $\pi_M(u) \ne \pi_M(\operatorname{rc}(u))$ on *every* window $u \in \Sigma^s$, shattering the palindrome barrier $M_2(6) = 36$ all the way down to the exact de Bruijn halving bound $L_2^{\mathrm{ds}}(M) = 32 = 2^6/2$ across four span-$9$ masks ($23.8\%$ shorter than contiguous $L_2(6) = 42$).

**Declarations.** This manuscript represents original work, has not been published previously, and is not under consideration by any other journal. An open-access preprint and complete verification bundle (`SpacedSeedRC.lean`, 712 LOC, `0 sorry` in zero-Mathlib Lean 4.33.1; `spaced_rc_search.cpp`; and `verify_spaced_rc.py`) are permanently archived on Zenodo (Version 1.0 DOI: `10.5281/zenodo.25732366`, <https://doi.org/10.5281/zenodo.25732366>; Concept DOI: `10.5281/zenodo.25732365`, <https://doi.org/10.5281/zenodo.25732365>) and GitHub (`https://github.com/coracle-us/conjectures`). This work was conducted independently with no external or corporate funding, and the author declares no competing financial interests. Consistent with Mary Ann Liebert policy, AI-assisted research tooling (Google Antigravity) is transparently disclosed in the manuscript.

**Suggested Reviewers:**
1. **Dr. Yaron Orenstein** — Associate Professor, Dept. of Computer Science and AI & Faculty of Life Sciences, Bar-Ilan University, Ramat Gan, Israel.
2. **Dr. Michael A. Beer** — Professor, Dept. of Biomedical Engineering & McKusick-Nathans Dept. of Genetic Medicine, Johns Hopkins University, Baltimore, MD, USA.
3. **Dr. Abbas Alhakim** — Professor of Mathematics, Department of Mathematics, American University of Beirut, Beirut, Lebanon.
4. **Dr. Joe Sawada** — Professor, School of Computer Science, University of Guelph, Guelph, ON, Canada.

Thank you very much for considering this manuscript.

Sincerely,

**Jon McBee**  
Independent Researcher (Coracle)  
Email: `jon@coracle.us` | ORCID: `0009-0000-7524-4470`
