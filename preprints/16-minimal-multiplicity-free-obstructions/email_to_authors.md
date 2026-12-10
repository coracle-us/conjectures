# Draft Outreach Correspondence (NOT SENT — Awaiting User Review)

---

## Draft 1: Email to Sara Billey, Brendan Pawlowski, and Yibo Gao

**To:** Sara Billey (`billey@math.washington.edu`), Brendan Pawlowski (`bpawlowski@tamu.edu`), Yibo Gao (`gaoyibo@bicmr.pku.edu.cn`)  
**Subject:** Complete classifications of decomposable & 321-avoiding minimal non-multiplicity-free permutations + exact $S_{12}$ basis and A224287(12)

Dear Professors Billey, Pawlowski, and Gao,

Following up on the $S_{12}$ counterexample $w_{12} = 456123 \oplus 563412$ to Conjecture 3 of Billey--Pawlowski (2014) (Conjecture 4.152 in your 2025 flag variety monograph), I wanted to share a new preprint that resolves what governs pattern-minimality in both the $\oplus$-decomposable and $321$-avoiding classes, and completes the exhaustive classification in $S_{12}$:

**Title:** *From Schur-Product Obstructions to Minimal Permutation Patterns: Complete Classifications in the Decomposable and $321$-Avoiding Classes*  
**Zenodo Preprint (`v1.0`):** https://doi.org/10.5281/zenodo.25063252 (Record: https://zenodo.org/records/25063252 · Concept DOI: https://doi.org/10.5281/zenodo.25063251)  
**Source & Lean 4.33.1 Formalization:** https://github.com/coracle-us/conjectures/tree/main/preprints/16-minimal-multiplicity-free-obstructions

### Summary of Results

1. **All $\oplus$-decomposable minimal non-multiplicity-free permutations (Theorem 4.2):**
   There are **exactly 46** in all of $S_\infty$, with sharp maximum size **14** ($S_6$: 2, $S_7$: 4, $S_8$: 6, $S_9$: 20, $S_{10}$: 4, $S_{11}$: 0, $S_{12}$: 2, $S_{13}$: 4, $S_{14}$: 4). Restricting to dominant ($132$-avoiding) summands leaves exactly **5** ordered (3 unordered) pairs matching Stembridge's three basic shape pairs bijectively. Beyond the $S_{12}$ orbit, this yields 8 new decomposable obstructions in $S_{13} \cup S_{14}$ (all sharing $F_w = s_{(3,3,3)} s_{(4,4,2,2)}$).
2. **All $321$-avoiding minimal non-multiplicity-free permutations (Theorem 6.3):**
   Using Gutschwager's classification of multiplicity-free skew Schur functions together with exact single-row/column deletion bounds ($k, \lambda_1 \le 4, 5, 7$ in Cases G1, G2, G3), there are **exactly 30** in all of $S_\infty$ (17 connected, 13 disconnected; sharp maximum size **14**). In particular, there are 8 new $\oplus$-indecomposable $321$-avoiding obstructions in $S_{12} \cup S_{13} \cup S_{14}$, including a pair in $S_{12}$ with only $\ell(w) = 15$ inversions and 31 distinct Schur terms:
   $$w = (3,4,7,1,2,5,8,11,12,6,9,10), \qquad F_w = s_{(6,6,4,4,2,2)/(3,3,3)}, \qquad [s_{(5,4,3,2,1)}]F_w = 2.$$
3. **Complete $S_{12}$ minimal basis and exact $\mathrm{A224287}(12)$ (Proposition 7.1):**
   An exhaustive multithreaded search over all $|\mathrm{Av}_{12}(\mathcal{B}_{189})| = 254{,}946{,}810$ permutations avoiding your 189 patterns in $S_{\le 11}$ shows that there are **exactly 12** pattern-minimal non-multiplicity-free permutations in $S_{12}$, forming **4 Klein-4 orbits** (and **every single one of the 12 is diagram-skew**, i.e., its Rothe diagram is equivalent to a skew diagram in Hopkins's sense):
   - Orbit 1 (size 2, $321$-avoiding, $\ell=15$): $(3,4,7,1,2,5,8,11,12,6,9,10)$ and rotation;
   - Orbit 2 (size 4, non-$321$-avoiding connected skew, $\ell=21$): $(3,6,7,4,1,2,10,11,12,5,8,9)$ and symmetries;
   - Orbit 3 (size 2, $\oplus$-decomposable, $\ell=21$): $(4,5,6,1,2,3,11,12,9,10,7,8)$ and swap;
   - Orbit 4 (size 4, non-$321$-avoiding perturbed skew $(7^3,5^2,2^2)/(4^3)$, $\ell=23$): $(4,5,6,1,2,11,12,3,9,10,7,8)$ and symmetries.
   
   This gives the exact enumeration for $n = 12$:
   $$\mathrm{A224287}(12) = 254{,}946{,}810 - 12 = 254{,}946{,}798,$$
   and brings the verified inventory of minimal obstructions past $S_{11}$ to **26** ($S_{12}$: 12 [complete], $S_{13}$: 8, $S_{14}$: 6).
4. **Verification and Lean 4.33.1 formalization:**
   Core structural lemmas (Rothe deletion, vexillary incidence-extraction bounds $k \le 4, 6, 8$, connected skew deletion and row-bound cores, and pure-kernel `decide` Edelman--Greene witnesses for $S_9$, all 4 $S_{12}$ orbits, and flagship $S_{13}, S_{14}$ witnesses, plus kernel Lascoux--Schützenberger single-deletion minimality for $S_9$ and all 4 $S_{12}$ orbits) are formally verified in pure Lean 4.33.1 (zero `sorry`, zero `native_decide`, standard axioms only), alongside a standalone Python verifier (including exhaustive box/vexillary enumeration and all $S_{13}, S_{14}$ deletions) and the C++20 $S_{12}$ search code ($\approx 2$ minutes on 18 threads).

These theorems confirm Conjecture 4 ($k=1$, finiteness of the forbidden-pattern basis) inside $\mathrm{Av}(321)$ with sharp size bound 14, rule out any globally minimal $\oplus$-decomposable obstruction of size $\ge 15$, and narrow any putative minimal obstruction of size $\ge 15$ to being both $\oplus$-indecomposable and containing $321$.

I would greatly welcome any comments, corrections, or pointers to related work—especially regarding whether the diagram-skew class as a whole is expected to terminate at $S_{14}$ and whether you would like to coordinate an update to OEIS A224287 and your `k.vex.html` pattern page.

Best regards,  
Jon McBee  
`jon@coracle.us`

---

## Draft 2: Short Note to Christian Gutschwager (Optional)

**To:** Christian Gutschwager (`[verify current affiliation/email before sending]`)  
**Subject:** Pattern-minimal $321$-avoiding permutations and your multiplicity-free skew Schur classification

Dear Dr. Gutschwager,

I wanted to share a recent preprint that builds directly on your classification of multiplicity-free skew Schur functions (*Ann. Combin.* 14, 2010, `arXiv:math/0608145`) to determine all pattern-minimal non-multiplicity-free $321$-avoiding permutations in $S_\infty$.

One nice combinatorial phenomenon that emerged is how your skew-row/column insertion order splits under classical permutation pattern containment: because inserting an empty skew row $(a)/(a)$ or empty skew column $(1^a)/(1^a)$ is not a permutation pattern move, your single Case (G3a) $6\times 6$ minimal skew shape $(6^2,4^2,2^2)/(3^3)$ splits into 12 pairwise-incomparable pattern-minimal $321$-avoiding obstructions across $S_{12}, S_{13}, S_{14}$ (and the complete list of all $321$-avoiding minimal obstructions in $S_\infty$ has exact size 30 with maximum length 14). We also checked all of $S_{12}$ exhaustively and found that all 12 minimal non-multiplicity-free permutations in $S_{12}$ are diagram-skew ($D(w) \simeq \lambda/\alpha$).

Preprint, Python/C++ verifiers, and Lean 4.33.1 formalization: https://doi.org/10.5281/zenodo.25063252 (https://zenodo.org/records/25063252).

Any comments or corrections would be very welcome.

Best regards,  
Jon McBee

---

## Draft 3: OEIS A224287 Update Submission Note

**Sequence:** `A224287` — *Number of permutations in $S_n$ whose Stanley symmetric function is multiplicity-free*  
**Proposed update:**
- Add / verify $a(12) = 254946798$ (note: $|\mathrm{Av}_{12}(\mathcal{B}_{189})| = 254946810$, minus the exact 12 minimal non-multiplicity-free permutations in $S_{12}$).
- Comment: The minimal forbidden pattern basis for multiplicity-free permutations contains 189 patterns in $S_6 \cup \dots \cup S_{11}$ (Billey--Pawlowski 2014), exactly 12 patterns in $S_{12}$ (all diagram-skew, in 4 Klein-4 orbits), and at least 8 patterns in $S_{13}$ and 6 patterns in $S_{14}$ (McBee 2026). Complete classifications of globally minimal $\oplus$-decomposable (46 patterns, max size 14) and $321$-avoiding (30 patterns, max size 14) obstructions are given in https://doi.org/10.5281/zenodo.25063252.
