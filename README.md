# Conjectures in Combinatorics, Matroid Theory, and Multilinear Algebra

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24633991.svg)](https://doi.org/10.5281/zenodo.24633991) [![Release](https://img.shields.io/github/v/release/coracle-us/conjectures)](https://github.com/coracle-us/conjectures/releases/tag/v0.3.0) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Mathematical proofs, explicit counterexamples, frontier advances, complete Lean 4.33.1 + Mathlib kernel-verified formalizations for all seven Mathlib-integrated tracks (146 track modules + unified root `Conjectures.lean`, 134,586 track LOC / 134,620 total LOC, 195/195 headline theorems strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide`), and zero-floating-point verification artifacts in multilinear algebra, matroid theory, combinatorics, and combinatorial game theory.

[Lean 4 + Mathlib Formalizations](formal/) · [Full Catalogue & Scope Notes](CONTENTS.md) · [Standalone Preprints](preprints/) · [Literature Provenance](sources/PROVENANCE.md) · [Citation Metadata](CITATION.cff) · [License](LICENSE)

> **Important Notice:** These are unrefereed mathematical proofs, standalone preprints, Lean 4 formalizations, and reproducible verification packages, not peer-reviewed journal publications. Every claim carries an explicit, strictly honest scope label below, in [`formal/README.md`](formal/README.md), and in [`CONTENTS.md`](CONTENTS.md). Please cite original conjecture publications and prior-priority work separately.

[**Jones' conjecture for planar graphs with at most two disjoint cycles**](preprints/24-jones-conjecture-two-disjoint-cycles/) · December 25, 2026 · The case of two disjoint cycles, proved by hand; three for maximum degree four, computer-assisted; the full conjecture remains open; no Lean formalization · [PDF](preprints/24-jones-conjecture-two-disjoint-cycles/main.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25640515)

[**The domination game on graphs of minimum degree three and four**](preprints/23-domination-game-minimum-degree/) · December 25, 2026 · Bounds $n/2$ and $7n/13$, proved by hand, no Lean formalization · [PDF](preprints/23-domination-game-minimum-degree/main.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25633801)

[**Sixteen preprints from December 13, 2026**](preprints/2026-12-13.md) · Analysis, combinatorics, algebraic geometry, representation theory, quantum information and research methodology. [Additional research results](preprints/2026-12-13-results.md)

[**Exponential fibers of hypertree cross-ratios and restricted singlet measurements**](preprints/hypertree-cross-ratios/) · December 13, 2026 · [PDF](preprints/hypertree-cross-ratios/manuscript.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25156862)

[**Twelve preprints from December 12, 2026**](preprints/2026-12-12.md) · Combinatorics, real stable polynomials, representation theory and quantum information, with proofs, supporting materials and Zenodo DOIs for all twelve papers.

---

## Verified Results Scoreboard (`Conjectures` Root — All 7 Mathlib Tracks Verified in Lean 4 + Mathlib)

| # | Result | Exact Scope | Lean 4.33.1 + Mathlib | Primary Artifact & One-Command Verifier |
|---:|:---|:---|:---:|:---|
| **1** | [**Chollet's Permanent Conjecture Through Order $n = 10$**](results/chollet-permanent-through-10/) | **Frontier Advance ($1 \le n \le 10$)** *(all complex Hermitian PSD matrices $1 \le n \le 10$, advancing Li–Zhao–Luo Aug 2026 $n \le 6$ by four orders; $n \ge 11$ remains open)* | ✅ | [`formal/Conjectures/CholletOrder10/Main.lean`](formal/Conjectures/CholletOrder10/Main.lean) *(12 modules, 22,335 LOC; 480/480 real-interval certs + full analytic bridge)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.24596018) · [Preprint PDF](preprints/01-chollet-permanent-through-10/mcbee-2026-chollet-order-10.pdf) · [`PROOF.md`](results/chollet-permanent-through-10/PROOF.md) · `python3 prove_chollet_through_10.py` (~6s) |
| **2** | [**Lieb's Permanental Dominance Conjecture in Order Five**](results/lieb-permanental-dominance-order-5/) | **Full Resolution (Order 5)** *(all 156 subgroups / 19 conjugacy classes / 78 irreducible characters of $S_5$ for complex Hermitian PSD matrices, resolving all 16 transitive proper-subgroup characters outside prior $S_n$ immanants; Lean formalization proves all 78/78 characters from scratch including Zeng's $A_4(\omega, \bar\omega)$)* | ✅ | [`formal/Conjectures/LiebOrder5/Main.lean`](formal/Conjectures/LiebOrder5/Main.lean) *(8 modules, 13,670 LOC; all 156 subgroups & 78 irreps, zero external axioms)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.24596022) · [Preprint PDF](preprints/02-lieb-permanental-dominance-order-5/mcbee-2026-lieb-order-5.pdf) · [`PROOF.md`](results/lieb-permanental-dominance-order-5/PROOF.md) · `python3 verify_order5_lieb.py` (~58s) |
| **3** | [**Order-Complex $h$-Polynomials of Geometric Lattices**](results/matroid-order-complex-h-unimodality/) | **Disproof (Order-Complex $h$-Poly Unimodality)** *(strict non-unimodality of $h_L(t)$ for every rank $r \ge 10$ on genuine Mathlib `Matroid`s and exact global rank-10 window $q \in [27..73]$ across $\{\mathcal{G}_{r,q}, \mathcal{A}_{r,q}\}$, with smallest complete-family witness $\mathcal{A}_{10,27}$; universal chain-poly barriers $c_{\bar L}$ $r \le 6$, $c_L$ $r \le 8$; strict LC of rank-4 chain polynomials under Melchior/constant-line-size; Whittle $q$-lift zeta identity)* | ✅ | [`formal/Conjectures/GeometricLatticeHPoly/Main.lean`](formal/Conjectures/GeometricLatticeHPoly/Main.lean) *(7 modules, 12,016 LOC; Theorems A–D on Mathlib `Matroid`)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.24596028) · [Preprint PDF](preprints/03-matroid-order-complex-h-unimodality/mcbee-2026-geometric-lattice-h-poly.pdf) · [`PROOF.md`](results/matroid-order-complex-h-unimodality/PROOF.md) · `python3 -W error verify_all.py` (~20s) |
| **4** | [**Smaller, Bipartite, and Lean 4-Verified VWC Counterexamples**](results/levit-mandrescu-vwc/) | **Smaller, Bipartite & Lean 4-Verified Counterexamples** *(following **Lucas Baker's July 2026** 4,074-vertex corona disproof, provides connected bipartite VWC witnesses at $\alpha = 694$ LC / $\alpha = 704$ uni, smaller coronas at $\alpha = 1{,}721$ LC / $\alpha = 1{,}973$ uni, Baker's $\alpha = 2{,}037$, full Favaron & Universal VWC equivalences, Ferrers Lemma 4.1, unconditional strict $L$-modality $\forall L \ge 1$ + trimodal witness $\alpha = 7{,}602$, and $\alpha \le 7$ strict-LC exhaustion)* | ✅ | [`formal/Conjectures/VWC/Main.lean`](formal/Conjectures/VWC/Main.lean) *(6 modules, 8,541 LOC; all disproofs + Favaron + Universal + strict $L$-modality on Mathlib `SimpleGraph`)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.24596030) · [Preprint PDF](preprints/04-levit-mandrescu-vwc/mcbee-2026-vwc-counterexamples.pdf) · [`PROOF.md`](results/levit-mandrescu-vwc/PROOF.md) · `python3 verify_counterexamples.py` (~65s) |
| **5** | [**Lieb's Permanental Dominance Conjecture in Order Six**](results/lieb-permanental-dominance-order-6/) | **Full Resolution (Order 6)** *(all 1,455 subgroups / 56 conjugacy classes / 317 irreducible characters of $S_6$ on all $6 \times 6$ complex Hermitian PSD matrices: all 40 intransitive classes incl. 11 subdirect classes, 23 deg-6 WB-SOS masters + 5 elementary masters, new elementary CORE #1 $C_3 \wr C_2(\omega,+1)$, **CORE #2 $C_2 \wr S_3(\mathbf{1})$ prior-proved by Daniel Tubbenhauer `arXiv:2611.22058`** with independent 51-term WB-Schur cert, and new 23-block Multilinear Mixed-Degree WB-Schur certs for CORES #3–#4 $\operatorname{PGL}(2,5)$; $n \ge 7$ remains open)* | ✅ | [`formal/Conjectures/LiebOrder6/Main.lean`](formal/Conjectures/LiebOrder6/Main.lean) *(36 modules, 35,344 LOC; all 1,455 subgroups & 317 irreps, 55/55 audited theorems, pure kernel `decide +kernel`)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.24633502) · [Preprint PDF](preprints/05-lieb-permanental-dominance-order-6/mcbee-2026-lieb-order-6.pdf) · [`PROOF.md`](results/lieb-permanental-dominance-order-6/PROOF.md) · `python3 verify_lieb6_hard.py` (~9s) |
| **6** | [**Gyires's Permanent Ratio Conjecture (Minc Conjecture 20): Order 4 & All-$n$**](results/gyires-conjecture-20/) | **Full Resolution at Order 4 + All-$n$ Neighborhoods & Families** *(proves stronger single-term $32\operatorname{per}(A)^2 \ge 3\operatorname{per}(AA^T)$ and Gyires Conj. 20 on **all** of $\Omega_4$ with equality iff $A = J_4$, advancing beyond Chang 1990 $n \le 3$ and Lavi 2026 $\partial\Omega_4$; plus all-$n$ structural equivalences & VdW depth barrier, all-$n$ perm-equiv PSD, all-$n$ $S_n$-symmetric Lorentzian & uniform-plus-identity incl. negative $\beta$, zero-computer $n=3$, explicit all-$n$ Frobenius $\|A-J_n\|_F \le \frac{1}{10}n^{-5/12}$ & Schatten-1 / low-rank balls, and 1D truncated-Gaussian mother inequality; unrestricted interior $n \ge 5$ remains open)* | ✅ | [`formal/Conjectures/GyiresConjecture20/Main.lean`](formal/Conjectures/GyiresConjecture20/Main.lean) *(16 modules, 13,761 LOC; 45/45 audited theorems; 829× Q20 compressed 4,726-leaf kernel tree `[propext]`)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.24633504) · [Preprint PDF](preprints/06-gyires-conjecture-20/mcbee-2026-gyires-conjecture-20.pdf) · [`PROOF.md`](results/gyires-conjecture-20/PROOF.md) · `python3 verify_alln.py && python3 verify_all_n4.py` (~15s) |
| **7** | [**Lieb's Permanental Dominance Conjecture in Order Seven**](preprints/14-lieb-permanental-dominance-order-7/) | **Full Resolution (Order 7)** *(all 11,300 subgroups / 96 conjugacy classes / 679 irreducible characters of $S_7$ on all $7 \times 7$ complex Hermitian PSD matrices: all 89 intransitive classes incl. subdirect and $(4,3)$ Goursat `#72`/`#76`, elementary $C_7$, $D_7$ (`5/5`), $F_{21}$ (`5/5`), $\operatorname{AGL}(1,7)$ 6D, $A_7$ parity (`7/9`), prior-settled $S_7$ immanants by Pate 1999 & Li `arXiv:2609.13412` + self-contained $B_{5,2}+B_{4,3}$ WB-SOS certs over $\mathbb{Q}, \mathbb{Q}(\omega), \mathbb{Q}(\beta)$ with zero non-WB cores; $n \ge 8$ remains open)* | ✅ | [`formal/Conjectures/LiebOrder7/Main.lean`](formal/Conjectures/LiebOrder7/Main.lean) *(61 modules, 28,919 LOC; all 11,300 subgroups & 679 irreps, 49/49 audited theorems, pure kernel `decide +kernel`)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.25070492) · [Hexagon `2612.01250`](https://hexagonmath.org/abs/2612.01250) · [Preprint PDF](preprints/14-lieb-permanental-dominance-order-7/main.pdf) · `python3 verify_lieb7_all.py` (<60s) |

### Standalone Preprints with Lean 4.33.1 Formalizations

| # | Result | Exact Scope | Lean 4.33.1 | Primary Artifacts & Verifiers |
|---:|:---|:---|:---:|:---|
| **7** | [**Disproof of Boulanger's Conjecture 3.6 (`arXiv:2501.14657`)**](preprints/07-boulanger-heptagon-conjecture-3-6/) | **Disproof (Heptagonal Hecke Group)** *(explicit coprime pair $x = 5 + 2\lambda + 3\lambda^2, y = -2 - 6\lambda + 4\lambda^2$ over $\mathbb{Z}[2\cos(\pi/7)]$ mapping to $[\bar{1}:\bar{0}] \pmod 2$ with 18-step hyperbolic stabilizer of trace $< -2$)* | ✅ | [`arxiv-2501.14657.lean`](preprints/07-boulanger-heptagon-conjecture-3-6/arxiv-2501.14657.lean) *(519 LOC, `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide`)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.24937938) · [Hexagon `2612.00696v1`](https://hexagonmath.org/abs/2612.00696) · [Preprint PDF](preprints/07-boulanger-heptagon-conjecture-3-6/mcbee-2026-boulanger-heptagon.pdf) · [Receipt `#11109` (merged on `upstream/main`)](https://lefttosolve.com/p/arxiv-2501.14657) |
| **8** | [**Disproof of Billey–Pawlowski Conjecture 3 (OEIS A224287)**](preprints/08-billey-pawlowski-conjecture-3/) | **Disproof (Minimal Non-Multiplicity-Free Permutations)** *(explicit $S_{12}$ involution $w = 456123 \oplus 563412$ with $[s_{\delta_6}]F_w = 2$ while all proper patterns $k \le 11$ are multiplicity-free across $119$ nontrivial reduced configurations)* | ✅ | [`oeis-a224287.lean`](preprints/08-billey-pawlowski-conjecture-3/oeis-a224287.lean) *(1,997 LOC, `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide`)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.24938156) · [Hexagon `2612.00697v1`](https://hexagonmath.org/abs/2612.00697) · [Preprint PDF](preprints/08-billey-pawlowski-conjecture-3/mcbee-2026-billey-pawlowski-conj-3.pdf) · [PR `#186861`](https://github.com/lefttosolve2/open-math-agents/pull/186861) · [Receipt `#74091`](https://lefttosolve.com/r/74091) |
| **9** | [**Proof of Colin Barker's Conjecture for OEIS A206198**](preprints/09-barker-oeis-a206198/) | **Full Proof ($a(n) = 100\,a(n-3)$ for $n > 7$)** *(proves exact rational g.f. and closed formula $2(2 \cdot 25792\, w(m-6) w(m-7) + 876\, w(m-5)^2)$ via interior rigidity certificates & $10$-way corner-arc decoupling bijection)* | ✅ | [`oeis-a206198.lean`](preprints/09-barker-oeis-a206198/oeis-a206198.lean) *(10,286 LOC, `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide`)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.24938332) · [Hexagon `2612.00699v1`](https://hexagonmath.org/abs/2612.00699) · [Preprint PDF](preprints/09-barker-oeis-a206198/mcbee-2026-barker-a206198.pdf) · [Receipt `#55739` (merged on `upstream/main`)](https://lefttosolve.com/r/55739) · `python3 verify_all_checks.py` |
| **10** | [**Disproof of Danai–Ellis–Thanatipanonda Conjecture 3.1 (`arXiv:2605.23213`, OOOOOOB Version C)**](preprints/10-danai-ellis-thanatipanonda-oooooob/) | **Disproof in Both Directions at $n = 7$ + Failure of $a_i \ge 3$ at $n = 9$** *(Lean 4.33.1 zero-Mathlib disproof of $G_1 = (2^6,3)$ [$63$ tokens, $\mathcal{N} \to H_1$ $61$ tokens $\mathcal{P}$] and $G_2 = (2^6,4)$ [$70$ tokens, $\mathcal{P}$], plus $(2,2)$ & $(2,5)$ at $n=2$; $2\times$ exact C verified $9$-point island $b \in \{3,4,6,7,9,10,12,13,15\}$, $n=8,9$ all-twos, and $n=9$ $a_i \ge 3$ failures $(3^9)$ [$135$, $\mathcal{N}$] & $(4,3^7,4)$ [$145$, $\mathcal{P}$])* | ✅ | [`lean/OOOOOOB/Main.lean`](preprints/10-danai-ellis-thanatipanonda-oooooob/lean/OOOOOOB/Main.lean) *(zero Mathlib, 42 targets, `11,680`-node cert, `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide`)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.25021322) · [Hexagon `2612.01254`](https://hexagonmath.org/abs/2612.01254) · [Preprint PDF](preprints/10-danai-ellis-thanatipanonda-oooooob/mcbee-2026-oooooob-version-c.pdf) · `python3 verify/verify_oooooob.py` |
| **11** | [**Exact Enumeration, Sharp Recurrence Threshold, and Complete Two-Variable Closed Form for OEIS A206206**](preprints/11-barker-oeis-a206206/) | **Full Resolution (Entire 2D Array $T(R,C)$, $R \ge 6$ Closed Form & Sharp $C \ge R+11$ Threshold + $R \le 5$ Obstructions)** *(proves exact 2-variable closed form $T(R,C) = 10^{\lfloor R/3 \rfloor + \lfloor C/3 \rfloor - 7} K_2[R\bmod 3, C\bmod 3]$ for all $R \ge 6, C \ge R+8$ and $0 \le C-R \le 7$, proves $T(R,C) = 10\,T(R,C-3)$ for $R \ge 6, C \ge R+11$ [$n > k+10$], refutes the empirical $n > k+5$ note via exact transient $T(R, R+10) - 10\,T(R, R+7) = 32\,w'(R-5)^2 > 0$, proves cross-row equalities & $P_6$–$P_8$ g.f.s, and proves $T(R,C)/10^{C/3} \to \infty$ for all $R \le 5$)* | ✅ | [`oeis-a206206.lean`](preprints/11-barker-oeis-a206206/oeis-a206206.lean) *(17,915 LOC, `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide`)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.25052431) · [Hexagon `2612.01070`](https://hexagonmath.org/abs/2612.01070) · [Preprint PDF](preprints/11-barker-oeis-a206206/main.pdf) · [`oeis_drafts.md`](preprints/11-barker-oeis-a206206/oeis_drafts.md) · `python3 verify_all_checks.py` |
| **12** | [**Proof of the Additive Sink–Wall Duality Conjecture (`arXiv:2601.18715v3`, `eq:conj`) & Winning Ways Formula**](preprints/12-additive-sink-wall-duality/) | **Full Resolution ($\forall m,\delta \ge 1$) + Section 3 Corrections** *(proves universal Wall & Sink nimber characterizations, unconditional Winning Ways / Flammenkamp $\mathcal{P}$-formula $\mathcal{W}_0 = \{w_n\}$ across linear & quadratic regimes, palindromicity, pure periodicity of $v_{\mathrm{wall}}$ from $0$ and $v_{\mathrm{sink}}$ from $1$, and full duality $v_{\mathrm{wall}}(x) = \sigma(v_{\mathrm{sink}}(p - ((x+s_2)\bmod p)))$; corrects Section 3 $\mathcal{W}_2$ and item 4 sign typos)* | ✅ | [`lean/AdditiveSub/Duality.lean`](preprints/12-additive-sink-wall-duality/lean/AdditiveSub/Duality.lean) *(zero Mathlib, 5 modules, 2,274 LOC, 20/20 audited theorems strictly in `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide`)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.25023543) · [Hexagon `2612.01256`](https://hexagonmath.org/abs/2612.01256) · [Preprint PDF](preprints/12-additive-sink-wall-duality/main.pdf) · `verify/verify_duality.c` (7,200 games) · `verify/verify_duality.py` |
| **13** | [**Complete Resolution of the Larsson–Manabe–Miyadera Reverse-Mex & Pass-Nim Conjectures (`arXiv:2605.14321`, Section 5)**](preprints/13-subtraction-nim-pass-reverse-mex/) | **Full Resolution (Conj. 1 Disproved + Conj. 2 Proved + Conj. 3 Proved/Disproved $\forall a,n \ge 1$)** *(refutes Conj. 1 sufficiency at $\{1,4,10\}$ [$q=16, p=11$, fails at $10$] & abstract necessity on $g_{\mathrm{cyc}7}$ [$p=7$, $\{3,4,6\}$], proves Ferguson pairing & periodic $T^+=T^-$; proves Conj. 2 globally $\forall m,\delta \ge 1$; via residue split, resolves Conj. 3 Pass-Nim families $(a)$ [$n=1$, $n\ge 3$], $(b)$ [$n\ge 2$], $(iii)$ [$n\ne 2$] and gives $\infty$-families of disproofs for $(a)$ $n=2$ [$18a$], $(b)$ $n=1$ [$6a$], $(iii)$ $n=2$ [$10a$])* | ✅ | [`lean/PassSub.lean`](preprints/13-subtraction-nim-pass-reverse-mex/lean/PassSub.lean) *(zero Mathlib, `PassSub` 5 modules 5,188 LOC + `AdditiveSub` 2,274 LOC, 19/19 audited theorems strictly in `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide`)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.25093849) · [Hexagon `2612.01257`](https://hexagonmath.org/abs/2612.01257) · [Preprint PDF](preprints/13-subtraction-nim-pass-reverse-mex/main.pdf) · `verify/verify_pass_reverse_mex.c` (69,256 games) · `verify/verify_pass_reverse_mex.py` |
| **15** | [**Universal $q$-Alphabet Generalization of Hardin's $2\times 3 / 3\times 2$ Cyclic-Ascent Arrays and Complete Resolution of OEIS A207042–A207050**](preprints/15-hardin-q-alphabet-cyclic-ascent-arrays/) | **Universal $q \ge 2$ Boundary Theory, Rigidity Phase Breakdown & Full $q = 2, 3$ (`A207042`–`A207050`) Resolution** *(proves universal $q \ge 2$ symmetries, $\Lambda(q) = \binom{q+1}{3}$, `3x6`/`T`-band forcing, and exact $q$-polynomial pure-AD belts; refutes universal $6\times 6$ rigidity & $R_{\min}=6$ via explicit counterexamples/bridges at $q=5,6,10$; completely resolves $q=2$, $q=3$ [`A207042`–`A207050`, $R_{\min}=5$, sharp $C \ge R+9$, $\mathrm{diff}_3 = 6\,w_3'(R-3)^2$, g.f.s], $q=5$ [$C \ge R+13$], and $q=6$ [$R=7, C \ge 22$])* | ✅ | [`hardin-q-arrays.lean`](preprints/15-hardin-q-alphabet-cyclic-ascent-arrays/hardin-q-arrays.lean) *(21,476 LOC, `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide`)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.25064438) · [Hexagon `2612.01105`](https://hexagonmath.org/abs/2612.01105) · [Preprint PDF](preprints/15-hardin-q-alphabet-cyclic-ascent-arrays/main.pdf) · [`oeis_drafts.md`](preprints/15-hardin-q-alphabet-cyclic-ascent-arrays/oeis_drafts.md) · `python3 verify_all_checks.py` |
| **16** | [**From Schur-Product Obstructions to Minimal Permutation Patterns: Complete Classifications in the Decomposable and 321-Avoiding Classes**](preprints/16-minimal-multiplicity-free-obstructions/) | **Complete $\oplus$-Decomposable (46) & $321$-Avoiding (30) Classifications + Exact $S_{12}$ Basis (`A224287(12) = 254,946,798`)** *(proves exact finite lists of all 46 minimal decomposable and 30 minimal $321$-avoiding non-multiplicity-free permutations in $S_\infty$ [max size 14], explains shape-only minimality failure in $S_9$, and exhaustively certifies all $254{,}946{,}810$ permutations in $\mathrm{Av}_{12}(\mathcal{B}_{189})$ to establish exact $S_{12}$ basis [12 diagram-skew patterns in 4 Klein-4 orbits] + 26 verified obstructions beyond $S_{11}$)* | ✅ | [`lean/MinimalMF/`](preprints/16-minimal-multiplicity-free-obstructions/lean/) *(zero Mathlib, 4 modules + `audit_axioms.lean`, 35/35 audited declarations in `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide`)* · [Zenodo DOI](https://doi.org/10.5281/zenodo.25063252) · [Hexagon `2612.01262`](https://hexagonmath.org/abs/2612.01262) · [Preprint PDF](preprints/16-minimal-multiplicity-free-obstructions/main.pdf) · `python3 verify/verify_all.py` |
| **21** | [**Reverse mex after adjoining a fourth subtraction**](preprints/21-reverse-mex-four-subtractions/) | All largest moves $d>4m+2$ added to $\{2,4m+1,4m+2\}$ for $m\ge1$. Common least period, reverse-mex classification, and sharp false-zero bound $12h\le p$ within the family. The unrestricted bound remains open. | ✅ | [PDF](preprints/21-reverse-mex-four-subtractions/main.pdf) · [Five Lean statements](preprints/21-reverse-mex-four-subtractions/supplement/FourMove/Statements.lean) · [Reproduce](preprints/21-reverse-mex-four-subtractions/supplement/reproduce.sh) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25106177) |

### Independent Forensic Audit (2026)

| # | Study | Exact Scope | Verification | Primary Artifacts & Reproducer |
|---:|:---|:---|:---:|:---|
| **Audit** | [**When AI Formalizes Research Mathematics: Independent Forensic Audit of `formal-papers-2026` & `PaperLib`**](formal-papers-audit/) | **Forensic Audit (2026-12-07 Snapshot)** *(Play B N=30: 30/30 formalized `[27 MAIN, 3 MINOR]`, 28/30 live `[25 MAIN, 3 MINOR, 1 SHIFT, 1 WITHDRAWN]`, 6/30 claim caveats; Play A N=15: 0 bugs, 152/159 flagged files checked; 30/30 Play B + 15/15 Play A exhaustive Lean `v4.36.0` kernel audit: 22,729 Play B + 1,051 Play A decls, 176/176 + 15/15 verified)* | ✅ | [Zenodo DOI](https://doi.org/10.5281/zenodo.24988498) · [GitHub Release](https://github.com/coracle-us/conjectures/releases/tag/formal-papers-audit-v1.1) · [Preprint PDF](formal-papers-audit/preprint/main.pdf) · [`formal-papers-audit/README.md`](formal-papers-audit/README.md) · `python3 formal-papers-audit/reproduce_all.py` |

### Verification Status Legend

- ✅ **Fully formalized in Lean 4.33.1 + Mathlib v4.33.1 (`formal/`):** All seven Mathlib-integrated tracks build together under `cd formal && lake build Conjectures` (**146 track modules + root `Conjectures.lean`, 134,586 track LOC / 134,620 total LOC, 0 errors, 0 escape tokens**). Running `lake env lean audit_all_axioms.lean` verifies that all **195 / 195** headline theorems depend **strictly on `[propext, Classical.choice, Quot.sound]`** (with `GyiresConjecture20.Order4.rootCertTree_ok` depending solely on `[propext]`). All seven tracks passed an adversarial Definition Fidelity & soundness audit against Mathlib v4.33.1 source (see [`formal/README.md`](formal/README.md) for exact scope boundaries).
- Lightweight zero-Mathlib Lean 4.27.0 companions ([`VWCDisproof.lean`](results/levit-mandrescu-vwc/VWCDisproof.lean) and [`CholletCertificates.lean`](results/chollet-permanent-through-10/CholletCertificates.lean)) are preserved unchanged inside `results/`.

---

## Requirements & Quick Reproduction

**Toolchain requirements:**
- **Lean 4.33.1 + Mathlib v4.33.1** via `elan` for the unified formalization suite in [`formal/`](formal/) (optional `leanprover/lean4:v4.27.0` for the lightweight zero-Mathlib companions in `results/`).
- **Python 3.10+** (standard library only; 3.10+ is required for `int.bit_count()`).
- **C++20 compiler with `__int128` support** (e.g., Clang or GCC on 64-bit platforms).

### Unified Lean 4 + Mathlib Verification (All 7 Tracks)

```bash
cd formal
lake exe cache get                     # download prebuilt Mathlib v4.33.1 oleans
lake build Conjectures                 # compile all 147 Lean modules across all 7 tracks
lake env lean audit_all_axioms.lean    # confirm [propext, Classical.choice, Quot.sound] on 195/195 headline theorems
```

### Independent Exact Python / C++ / Zero-Mathlib Verifiers

```bash
# 1. Chollet's Permanent Conjecture Through n = 10
(cd results/chollet-permanent-through-10 && elan run leanprover/lean4:v4.27.0 lean CholletCertificates.lean)  # ~24s (zero-Mathlib v4.27.0 companion)
(cd results/chollet-permanent-through-10 && python3 prove_chollet_through_10.py)                              # ~6s  (exact Fraction)

# 2. Lieb's Permanental Dominance Conjecture in Order 5
(cd results/lieb-permanental-dominance-order-5 && python3 verify_order5_lieb.py)                              # ~58s (exact Q, Q(i), Q(sqrt5), Q(zeta5))

# 3. Non-Unimodality of Order-Complex h-Polynomials of Geometric Lattices
(cd results/matroid-order-complex-h-unimodality && python3 -W error verify_all.py)                            # ~20s (exact int/Fraction/__int128)
(cd results/matroid-order-complex-h-unimodality && python3 test_coxeter_and_realizable.py)                    # exact Q / Q(sqrt5) Sturm
(cd results/matroid-order-complex-h-unimodality && python3 test_whittle_qlift.py)                             # ~5s  (exact int up to rank 153)

# 4. Smaller, Bipartite, and Lean 4-Verified VWC Counterexamples
(cd results/levit-mandrescu-vwc && elan run leanprover/lean4:v4.27.0 lean VWCDisproof.lean)                   # ~19s (zero-Mathlib v4.27.0 companion)
(cd results/levit-mandrescu-vwc && python3 verify_counterexamples.py)                                         # ~65s (exact int)
(cd results/levit-mandrescu-vwc && c++ -O3 -std=c++20 -pthread exhaust_certify_m2_to_m7.cpp -o exhaust_m7 && ./exhaust_m7) # ~13s (exact __int128)

# 5. Lieb's Permanental Dominance Conjecture in Order 6
(cd results/lieb-permanental-dominance-order-6 && python3 verify_lieb6_hard.py)                               # ~9s  (exact Q, Q(i,omega), Z Gershgorin PD)
(cd results/lieb-permanental-dominance-order-6 && python3 verify_core2_exact.py)                              # ~4s  (independent CORE #2 cert + Hilbert cross-check)

# 6. Gyires's Permanent Ratio Conjecture (Minc Conjecture 20: Order 4 & All-n)
(cd results/gyires-conjecture-20 && python3 verify_alln.py)                                                   # ~2s  (exact Q identities, Bernstein, constant chains)
(cd results/gyires-conjecture-20 && python3 verify_all_n4.py)                                                 # ~13s (exact Q + C++20 __int128 Q30 4D certifier)
```

### Optional Empirical Diagnostic (Separate from Exact Proofs)

```bash
# Empirical floating-point stress test of Chollet intermediate bounds on 7,000 random/boundary PSD matrices (~2s):
(cd results/chollet-permanent-through-10 && c++ -O3 -std=c++20 audit_chollet_through_10.cpp -o audit_chollet && ./audit_chollet)
```

---

## Methodology & Verification

This collection was produced using an error-corrected, AI-assisted mathematical research workflow modeled on the verification discipline of:

> D. Loader, J. Oppenheim, and T. J. Osborne (2026), *"How to train your slop cannon: A short guide to using large language models for research in the natural sciences"*, Zenodo, DOI: [10.5281/zenodo.22670687](https://doi.org/10.5281/zenodo.22670687).

Every result included under `results/` passed five independent pre-release gates:

1. **Zero-Floating-Point Exact Certification:** Every finite case, polynomial positivity bound, Sylvester minor, Walled-Brauer SOS identity, Schur-complement Gershgorin witness, outward-rounded fixed-point branch-and-bound leaf, Sturm root count, and counterexample polynomial coefficient is certified in exact arbitrary-precision integer, rational (`fractions.Fraction`), or algebraic number field ($\mathbb{Q}(i), \mathbb{Q}(\sqrt{5}), \mathbb{Q}(\omega), \mathbb{Q}(\zeta_5)$) arithmetic — never floating-point tolerances.
2. **Independent Zero-Code-Reuse Adversarial Refereeing:** Separate referee agents re-derived analytical steps line-by-line and independently re-implemented computational checks from scratch without reusing the author's code.
3. **Lean 4.33.1 + Mathlib Kernel & Definition Fidelity Audits:** All seven Mathlib-integrated tracks are formalized end-to-end in [`formal/`](formal/) (146 track modules + root `Conjectures.lean`, 134,586 track LOC / 134,620 total LOC, `lake build Conjectures` exit 0, 0 errors, 0 escape tokens: `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `Lean.trustCompiler`, `Lean.ofReduceBool`), with all 195 headline theorems verified via `#print axioms` (`audit_all_axioms.lean`) to depend strictly on `[propext, Classical.choice, Quot.sound]`, and adversarially audited line-by-line against Mathlib v4.33.1 source definitions.
4. **Priority & Scope Discipline:** Pre-release literature screening audited arXiv, Hexagon Math, Preprints.org, and public trackers — holding back an earlier split-positroid result after Luis Ferroni's full polypositroid proof (`hexagon:2611.00653v1`), crediting Lucas Baker's July 2026 VWC corona disproof, crediting Daniel Tubbenhauer (`arXiv:2611.22058`) for prior priority on Lieb Order 6 Core #2 (Marcus $m=3, k=2$), and crediting D. K. Chang (1990) and Yair Lavi (2026) on Gyires Conjecture 20.
5. **Verbatim Literature Provenance:** Audited 2024–November 2026 arXiv sources, Preprints.org releases, Hexagon Math preprints, and public priority records are logged transparently in [`sources/PROVENANCE.md`](sources/PROVENANCE.md).

Unsolved exploratory probes and superseded drafts are deliberately excluded from `results/`.

---

## Repository Layout

```text
.
├── README.md                 # Landing page, scoreboard, verification commands, methodology
├── CONTENTS.md               # Detailed catalogue, exact scope notes, and primary sources
├── LICENSE                   # MIT License (Copyright (c) 2026 Jon McBee)
├── CITATION.cff              # Machine-readable GitHub citation metadata
├── .zenodo.json              # Zenodo DOI release metadata
├── formal/                   # Unified Lean 4.33.1 + Mathlib formalizations (all 6 papers, 105,667 track LOC)
│   ├── Conjectures.lean      # Root entrypoint importing all 6 tracks
│   ├── audit_all_axioms.lean # #print axioms verification for all 146 headline theorems
│   ├── Conjectures/
│   │   ├── CholletOrder10/        # 12 modules, 22,335 LOC
│   │   ├── LiebOrder5/            # 8 modules, 13,670 LOC
│   │   ├── GeometricLatticeHPoly/ # 7 modules, 12,016 LOC
│   │   ├── VWC/                   # 6 modules, 8,541 LOC
│   │   ├── LiebOrder6/            # 36 modules, 35,344 LOC
│   │   └── GyiresConjecture20/    # 16 modules, 13,761 LOC
│   └── README.md             # Build instructions, theorem index, and honest scope notes
├── results/                  # 6 self-contained, independently verified result packages
│   ├── chollet-permanent-through-10/
│   ├── lieb-permanental-dominance-order-5/
│   ├── matroid-order-complex-h-unimodality/
│   ├── levit-mandrescu-vwc/
│   ├── lieb-permanental-dominance-order-6/
│   └── gyires-conjecture-20/
├── preprints/                # 9 standalone publication-ready LaTeX manuscripts & PDFs
│   ├── 01-chollet-permanent-through-10/
│   ├── 02-lieb-permanental-dominance-order-5/
│   ├── 03-matroid-order-complex-h-unimodality/
│   ├── 04-levit-mandrescu-vwc/
│   ├── 05-lieb-permanental-dominance-order-6/
│   ├── 06-gyires-conjecture-20/
│   ├── 07-boulanger-heptagon-conjecture-3-6/
│   ├── 08-billey-pawlowski-conjecture-3/
│   └── 09-barker-oeis-a206198/
├── formal-papers-audit/      # Independent forensic audit of formal-papers-2026 & PaperLib (DOI 10.5281/zenodo.24988498)
├── sources/
│   └── PROVENANCE.md         # Verbatim arXiv / Hexagon Math / priority screening manifest
├── ooooooob-version-c/       # Computational counterexample search (arXiv:2605.23213)
├── class69-involutions/      # Computational search on involution mesh patterns (arXiv:2605.19429)
└── sumfree-preperiod/        # Computational counterexample search (arXiv:2609.18522)
```

---

## Additional Computational Counterexample Searches

Earlier commits on `main` also archive three standalone computational counterexample searches (each folder contains its own `RESULT.md`, scripts, and raw outputs; C programs build with `cc -O2 -o <name> <file>.c`, Python runs with `python3 -I <script>.py`):

| Conjecture | Source | Claim | Computer-checked | Outside AI review | Lean statement |
|:---|:---|:---|:---|:---|:---:|
| [OOOOOOB Version C, Conjecture 3.1](ooooooob-version-c/RESULT.md) | `arXiv:2605.23213` | False: piles `1,1,2,2,3,3,4,4,5,5,6,6,7,7,7` (63 tokens) is N, not P | Yes, two independent programs (`search.c`, `check.py`) | Confirmed by two models | No |
| [Class 69 mesh patterns on involutions](class69-involutions/RESULT.md) | `arXiv:2605.19429`, App. B row 69 | No counterexample: the four patterns are equidistributed on involutions for $n \le 17$ | Yes (C, cross-checked with Python for $n \le 11$) | Not yet | No |
| [2-sumfree preperiod, Conjecture 9](sumfree-preperiod/RESULT.md) | `arXiv:2609.18522` | Printed Definition 8 ($h_2$) fails for every even $f \ge 8$ (e.g., $f=8, d=59$: preperiod 265, printed $645/2$); leading coefficient should be $(9f+14+2s)/4$ (a fitted repair, not proved) | Yes, two independent programs (`sumfree.c` with Theorem 15 certificate, `check_even_f.py`) | Confirmed by two models | No |

---

## How to Cite

Machine-readable citation metadata is provided in [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json):

- **Software & Lean 4 + Mathlib Archive (`v0.3.0`):** DOI [`10.5281/zenodo.24633991`](https://doi.org/10.5281/zenodo.24633991) *(supersedes `v0.2.0` DOI [`10.5281/zenodo.24591428`](https://doi.org/10.5281/zenodo.24591428) and `v0.1.0` DOI [`10.5281/zenodo.24575056`](https://doi.org/10.5281/zenodo.24575056))*
- **Preprint 1 (Chollet Through Order 10):** DOI [`10.5281/zenodo.24596018`](https://doi.org/10.5281/zenodo.24596018) · Hexagon [`2611.01163v1`](https://hexagonmath.org/abs/2611.01163)
- **Preprint 2 (Lieb Order 5):** DOI [`10.5281/zenodo.24596022`](https://doi.org/10.5281/zenodo.24596022) · Hexagon [`2611.01248v1`](https://hexagonmath.org/abs/2611.01248)
- **Preprint 3 (Geometric-Lattice $h$-Polynomials):** DOI [`10.5281/zenodo.24596028`](https://doi.org/10.5281/zenodo.24596028) · Hexagon [`2611.01249v1`](https://hexagonmath.org/abs/2611.01249)
- **Preprint 4 (Levit–Mandrescu VWC Counterexamples):** DOI [`10.5281/zenodo.24596030`](https://doi.org/10.5281/zenodo.24596030) · Hexagon [`2611.01250v1`](https://hexagonmath.org/abs/2611.01250)
- **Preprint 5 (Lieb Order 6):** DOI [`10.5281/zenodo.24633502`](https://doi.org/10.5281/zenodo.24633502) · Hexagon [`2611.01309v1`](https://hexagonmath.org/abs/2611.01309)
- **Preprint 6 (Gyires Conjecture 20 — Order 4 & All-$n$):** DOI [`10.5281/zenodo.24633504`](https://doi.org/10.5281/zenodo.24633504) · Hexagon [`2612.00116v1`](https://hexagonmath.org/abs/2612.00116)
- **Preprint 7 (Boulanger Conjecture 3.6 / `arXiv:2501.14657`):** DOI [`10.5281/zenodo.24937938`](https://doi.org/10.5281/zenodo.24937938) · Hexagon [`2612.00696v1`](https://hexagonmath.org/abs/2612.00696)
- **Preprint 8 (Billey–Pawlowski Conjecture 3 / OEIS A224287):** DOI [`10.5281/zenodo.24938156`](https://doi.org/10.5281/zenodo.24938156) · Hexagon [`2612.00697v1`](https://hexagonmath.org/abs/2612.00697)
- **Preprint 9 (Barker Conjecture / OEIS A206198):** DOI [`10.5281/zenodo.24938332`](https://doi.org/10.5281/zenodo.24938332) · Hexagon [`2612.00699v1`](https://hexagonmath.org/abs/2612.00699)
- **Preprint 10 (OOOOOOB Version C / `arXiv:2605.23213`):** DOI [`10.5281/zenodo.25021322`](https://doi.org/10.5281/zenodo.25021322) (Concept [`10.5281/zenodo.25021321`](https://doi.org/10.5281/zenodo.25021321)) · Hexagon [`2612.01254`](https://hexagonmath.org/abs/2612.01254) *(submitted, pending moderation)*
- **Preprint 11 (Full Resolution of OEIS A206206):** DOI [`10.5281/zenodo.25052431`](https://doi.org/10.5281/zenodo.25052431) (Concept [`10.5281/zenodo.25052430`](https://doi.org/10.5281/zenodo.25052430)) · Hexagon [`2612.01070v1`](https://hexagonmath.org/abs/2612.01070)
- **Preprint 12 (Additive Sink–Wall Duality / `arXiv:2601.18715v3`):** DOI [`10.5281/zenodo.25023543`](https://doi.org/10.5281/zenodo.25023543) (Concept [`10.5281/zenodo.25023542`](https://doi.org/10.5281/zenodo.25023542)) · Hexagon [`2612.01256`](https://hexagonmath.org/abs/2612.01256) *(submitted, pending moderation)*
- **Preprint 13 (Larsson–Manabe–Miyadera Reverse-Mex & Pass-Nim / `arXiv:2605.14321`):** DOI [`10.5281/zenodo.25093849`](https://doi.org/10.5281/zenodo.25093849) (`v2.0`; Concept [`10.5281/zenodo.25052982`](https://doi.org/10.5281/zenodo.25052982); `v1.0` [`10.5281/zenodo.25052983`](https://doi.org/10.5281/zenodo.25052983)) · Hexagon [`2612.01257`](https://hexagonmath.org/abs/2612.01257) *(submitted, pending moderation)*
- **Preprint 14 (Lieb Order 7 — All Subgroups of $S_7$):** DOI [`10.5281/zenodo.25070492`](https://doi.org/10.5281/zenodo.25070492) (Concept [`10.5281/zenodo.25070491`](https://doi.org/10.5281/zenodo.25070491)) · Hexagon [`2612.01250`](https://hexagonmath.org/abs/2612.01250) *(submitted, pending moderation)*
- **Preprint 15 (Universal $q$-Alphabet Hardin Arrays & OEIS A207042–A207050):** DOI [`10.5281/zenodo.25064438`](https://doi.org/10.5281/zenodo.25064438) (Concept [`10.5281/zenodo.25064437`](https://doi.org/10.5281/zenodo.25064437)) · Hexagon [`2612.01105v1`](https://hexagonmath.org/abs/2612.01105)
- **Preprint 16 (Minimal Multiplicity-Free Permutation Obstructions / OEIS A224287):** DOI [`10.5281/zenodo.25063252`](https://doi.org/10.5281/zenodo.25063252) (Concept [`10.5281/zenodo.25063251`](https://doi.org/10.5281/zenodo.25063251)) · Hexagon [`2612.01262`](https://hexagonmath.org/abs/2612.01262) *(submitted, pending moderation)*
- **Preprint 21 (Reverse mex after adjoining a fourth subtraction)** · [Version 1.0 DOI `10.5281/zenodo.25106177`](https://doi.org/10.5281/zenodo.25106177) · [Concept DOI `10.5281/zenodo.25106176`](https://doi.org/10.5281/zenodo.25106176)
- **Independent Forensic Audit (`formal-papers-2026` & `PaperLib`):** DOI [`10.5281/zenodo.24990455`](https://doi.org/10.5281/zenodo.24990455) (`v1.1`) · Concept DOI [`10.5281/zenodo.24988498`](https://doi.org/10.5281/zenodo.24988498) *(supersedes `v1.0` [`10.5281/zenodo.24988499`](https://doi.org/10.5281/zenodo.24988499))* · GitHub Release [`formal-papers-audit-v1.1`](https://github.com/coracle-us/conjectures/releases/tag/formal-papers-audit-v1.1)

When citing an individual theorem or counterexample, please cite both the corresponding preprint DOI / software archive and the primary publications of the original conjectures and prior-priority work listed in [`CONTENTS.md`](CONTENTS.md#primary-sources).
