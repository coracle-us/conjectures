# Cover Letter — *Journal of Computational Biology* (Research Article)

**Date:** December 28, 2026  
**To:** Editor-in-Chief, *Journal of Computational Biology*  
**Manuscript Title:** *Exact Unoriented Colored Interval Ukkonen Theory, Re-Entrant $\delta$-Coalescence Phase Oscillations, and Two-Color Homometric Sets*  
**Author:** Jon McBee (Independent Researcher, Coracle; `jon@coracle.us`; ORCID `0009-0000-7524-4470`)

---

Dear Editor-in-Chief,

Please find enclosed our original Research Article submission, *"Exact Unoriented Colored Interval Ukkonen Theory, Re-Entrant $\delta$-Coalescence Phase Oscillations, and Two-Color Homometric Sets,"* for consideration in the *Journal of Computational Biology*.

*Journal of Computational Biology* has long served as the premier venue for exact mathematical models of genome assembly and physical mapping, including Nagarajan and Pop's parametric complexity framework (*J. Comput. Biol.* 16(7):897–908, 2009) and Medvedev and Brudno's bidirected de Bruijn maximum-likelihood assembly formulation (*J. Comput. Biol.* 16(8):1101–1116, 2009). While discrete nucleotide string assembly enjoys classical read-length characterizations via Ukkonen's $q$-gram theorem (1992) and Bresler, Bresler, and Tse's repeat-bridging conditions (2013), physical genome mapping (optical restriction mapping and nanochannel fluorescent nick-labeling) operates on continuous unoriented colored interval maps subject to finite spatial resolution ($\delta$-coalescence, below which adjacent markers separated by $< \delta$ merge). Until now, no polynomial-time exact rational characterization of the minimum assembly read span $W^*(M)$ existed for unoriented colored interval maps, and the behavior of $W^*(G, \delta)$ and multicolor partial-digest homometricity across $\delta$ remained uncharacterized.

Our manuscript resolves these questions through exact discrete-geometric proofs, exhaustive C++20 and arbitrary-precision Python `fractions.Fraction` verification, and an $861$-line zero-Mathlib Lean 4.33.1 formalization (`CoalescentAssembly.lean`, `0 sorry`):

1. **Window–Sub-Barcode Duality, Exact Unoriented Colored Interval Ukkonen Theory, and Negative-Evidence Resolution:** We prove an exact Lebesgue inclusion–exclusion duality showing that continuous fixed-width sliding-window spectra carry the exact same information as circumference plus site-clipped sub-barcode multisets. We then prove that any rational colored linear interval map $M$ with $m$ sites is uniquely reconstructible (up to global reversal) from span-$W$ sub-barcodes if and only if $W \ge W^*(M) \in \mathbb{Q}_{\ge 0}$, computable in $O(m^4)$ exact rational operations via extended continuous $\kappa$-inversions (Move I) and continuous-coordinate interleaved or three-anchor transpositions (Move II), matching exhaustive branch-and-bound backtracking on `12,003 / 12,003` test maps (`0` mismatches). We also show that $W^*(M)$ need not belong to the sub-barcode spans of $M$ itself (*negative-evidence resolution*, exemplified by a minimal $4$-site witness where $\operatorname{span}^+(M) = \{1,2,3,5,6\}$ yet $W^*(M) = 4$).
2. **Severe Non-Monotonicity and Re-Entrant Phase Oscillations of $W^*(G, \delta)$:** Refuting the intuition that coarsening spatial resolution behaves monotonically, we construct an explicit $63$-site monochromatic chromosome under reversal-symmetric centroid single-linkage coalescence whose exact critical read span oscillates across four regimes (`12,805 -> 61,950 -> 13,900 -> 61,950` bp), prove that arbitrary finite phase sequences in $\{\mathrm{LOW}, \mathrm{HIGH}\}^{K+1}$ with unbounded $\Theta(N)$ jump/drop ratios are realizable, and exhibit an $11$-site all-integer *core-symmetrization* witness dropping $W^*$ directly from $\delta = 0$ (`38 -> 30` at $\delta = 5$, verified across all four coalescence operators and formalized in Lean 4.33.1).
3. **Multicolor Homometric Sets and $\delta$-Coalescent / $\delta$-Quantized Collisions:** Using Rosenblatt–Seymour polynomial factorization, we prove why `62 / 62 (100%)` of non-monochromatic two-colorings eliminate all $n = 6$ ($d \le 13$) homometric pairs whereas prime $n = 7, d = 12$ admits $8$ surviving two-color homometric collisions across the $5$ homometric families ($d \le 14$) by pairing cyclotomic factors with reciprocal non-cyclotomic virtual irreducible factors $(1 - z^2 + z^3)$ and $(1 - z + z^3)$ (and $n = 9, d = 11$ survives three-color labeling). Finally, we prove via mod-$1$ half-integer separation and second-moment descent that $7 \to 6$ centroid-coalescent collisions on $\mathbb{Z}$ are impossible at $\delta = 2$ at every diameter, contrasting with the minimal $8 \to 6$ centroid collision at $d = 22$ (formalized in Lean 4.33.1), the minimal $7 \to 6$ left-anchor collision at $d = 22$, and well-separated $\delta$-quantized collisions starting at $n = 3$ and $n = 4$ ($d = 7$).

All C++20 solvers, independent Python exact-rational verifiers, and Lean 4.33.1 proofs are openly archived under the MIT license. This manuscript is original, has not been published previously, and is not under consideration elsewhere. AI-assisted research tooling (Google Antigravity) is transparently disclosed in the manuscript.

Thank you for considering our work for publication in the *Journal of Computational Biology*.

Sincerely,

**Jon McBee**  
Independent Researcher (Coracle)  
`jon@coracle.us`  
ORCID: `0009-0000-7524-4470`
