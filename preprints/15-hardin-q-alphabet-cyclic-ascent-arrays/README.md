# Preprint 15: Universal $q$-Alphabet Generalization of Hardin's $2\times 3 / 3\times 2$ Cyclic-Ascent Arrays and Complete Resolution of OEIS A207042–A207050

**Author:** Jon McBee (Independent Researcher, Coracle · `jon@coracle.us` · ORCID [`0009-0000-7524-4470`](https://orcid.org/0009-0000-7524-4470))  
**License:** CC BY 4.0  
**Zenodo DOI:** [`10.5281/zenodo.25064438`](https://doi.org/10.5281/zenodo.25064438) (Concept DOI: [`10.5281/zenodo.25064437`](https://doi.org/10.5281/zenodo.25064437)) · **Hexagon Math:** [`2612.01105`](https://hexagonmath.org/abs/2612.01105) *(submitted)*

Complete universal-$q$ boundary theory, exact polynomial-in-$q$ belt enumerations, phase diagram of $q$-dependent interior rigidity ($q \in \{2, 3, 4, 5, 6, 10\}$), complete resolution of [OEIS A207050](https://oeis.org/A207050) (`A207042`–`A207050`, $q=3$), standalone Python verification suite, OEIS drafts, and Lean 4.33.1 + Mathlib formalization (extending Preprint 11 for $q = 4$, [OEIS A206206](https://oeis.org/A206206)).

## Main Results

Let $T_q(R, C)$ ($q \ge 2$, $R, C \ge 1$) be the number of $R \times C$ arrays over $\{0, 1, \dots, q-1\}$ in which every contiguous $2 \times 3$ and $3 \times 2$ subblock has $\mathrm{ups} = 1$ along its clockwise boundary $6$-cycle.

1. **Universal-in-$q$ Boundary Theory ($q \ge 2$):**
   - Symmetries $S_1$–$S_4$ ($T_q(R, C) = T_q(C, R)$), middle-strip $3 \times 6$ forcing (`R2`), `4x6` row-0 forcing (`B_row0`, `A_row0`), and the $6\times 6$ $T$-band corner recurrence hold unconditionally for **every** $q \ge 2$ (verified via finite order-type / total-preorder reduction), proving the universal corner-triangle count $|T_q(d, b)| = w_q'(d+1)$ where $w_q'(0)=w_q'(1)=1$, $w_q'(2)=q-1$, and $w_q'(d) = \Lambda(q)\, w_q'(d-3)$ ($d \ge 3$) with $\Lambda(q) = \binom{q+1}{3} = q(q^2-1)/6$.
   - Pure-`AD` belt weights on the $q=4$ masks `TR_B`, `TR_A` are exact polynomials in $q$: $E_B(q)$ (deg $9$), $\mathrm{Belt}_B(q)$ (deg $10$), $E_A(q)$ (deg $13$), $\mathrm{Belt}_A(q)$ (deg $15$), yielding $C_{\mathrm{diff10}}^{\mathrm{pure}}(q)$ (deg $27$, vanishing at $q=2,3$).

2. **Breakdown of Universal $6\times 6$ Rigidity and $q$-Dependent Phase Diagram:**
   - Local `L1` ($6\times 6$), `7x7` center, `L5` ($5\times 7$), and `L6x8` all fail at $q = 5$; `6x8` center fails at $q = 6$; `7x8` center fails at $q = 7$; `8x8` center fails at $q = 8$.
   - Critical widths $R_{\min}(q)$ and sharp stabilization thresholds $C_{\min}(R, q)$ depend strictly on $q$:
     - **$q = 2$ ($\Lambda=1$):** $R_{\min}(2) = 4$; $T_2(R, C) = 48$ for all $R, C \ge 4$ except $T_2(4, 4) = 46$; $R = 2, 3$ satisfy super-unit recurrences.
     - **$q = 3$ ($\Lambda=4$, OEIS `A207042`–`A207050`):** $R_{\min}(3) = 5$, sharp $C_{\min}(R, 3) = R + 9$ ($n > k + 8$), exact symmetric $K_2(3)$ closed form for $R \ge 6, C \ge R+6$ (and $R=5, C \ge 14$), exact final transient $\mathrm{diff}_3(R, R+8) = 6\, w_3'(R-3)^2$, and exact rational generating functions for `A207046`–`A207049` (plus $T_3(4, C) = 4\,T_3(4, C-3) + T_3(4, C-4)$ for $C \ge 13$).
     - **$q = 4$ ($\Lambda=10$, `A206198`–`A206206`):** $R_{\min}(4) = 6$, $C_{\min}(R, 4) = R + 11$, $\mathrm{diff}_4(R, R+10) = 32\,w_4'(R-5)^2$ (Preprint 11).
     - **$q = 5$ ($\Lambda=20$):** $R_{\min}(5) = 6$, shifted `6x8`/`7x8` interior rigidity on $[2..R-4]\times[3..C-5]$, sharp $C_{\min}(R, 5) = R + 13$ ($R = 6, 7, 8$), $\mathrm{diff}_5(R, R+12) = 40\,w_5'(R-4)^2$, and exact widened-overhang constants $E_{B,1}(5) = 12{,}884 = 20 \cdot 644 + 4$, $E_A^{\mathrm{eff}}(5) = 22{,}748 = 22{,}747 + 1$ for $R = 7, 8$ ($R = 6$ carries additional non-(`AD|MD`) boundary defects).
     - **$q = 6$ ($\Lambda=35$):** $R = 6$ **fails** via an explicit $6\times 6$ $\mathrm{AD} \to \mathrm{MD}$ bridge ($\mathrm{diff}_6(6, C)$ grows super-$35^{C/3}$), while shifted `7x8` rigidity holds for $R \ge 7$ with $T_6(7, C) = 35\,T_6(7, C-3)$ for $C \ge 22 = R + 15$ and $\mathrm{diff}_6(7, 21) = 12$.
     - **$q = 10$ ($\Lambda=165$):** Even $R = 7$ **fails** via an explicit $7\times 10$ $\mathrm{AD} \to \mathrm{MD}$ bridge ($R_{\min}(10) \ge 8$).

## Files

- [`main.tex`](main.tex) — Complete `amsart` manuscript.
- [`main.pdf`](main.pdf) — Compiled PDF.
- [`hardin-q-arrays.lean`](hardin-q-arrays.lean) — Lean 4.33.1 + Mathlib formalization (`21,476` lines, `1,195,096` bytes, namespace `HardinQArrays`; zero `sorry`, zero `native_decide`, zero `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`). Key theorems: `T_symm`, `LambdaSum_eq_choose`, `universal_3x6_forcing`, `TSet_card_q`, `T_2_stabilizes`, `T_2_small_obstruction`, `T_3_K2_mul64`, `T_3_stabilizes`, `T_3_diff8`, `T_3_small_obstruction`, `q5_L1_counterexample`, `q5_L5_counterexample`, `q6_AD_to_MD_bridge`, `q10_AD_to_MD_bridge`, and `q6_R6_AD2_surplus`.
- [`verify_all_checks.py`](verify_all_checks.py) — Standalone pure-Python verification suite.
- [`oeis_drafts.md`](oeis_drafts.md) — Ready-to-paste OEIS updates for `A207046`–`A207050` and `A207042`–`A207045`.

## Reproducibility

```sh
# 1. Standalone independent Python verification
python3 verify_all_checks.py

# 2. Rebuild PDF
/opt/homebrew/bin/tectonic main.tex

# 3. Verify Lean 4.33.1 formalization (from formal-conjectures root)
cd ../../lefttosolve/repos/formal-conjectures && lake env lean ../../../preprints/15-hardin-q-alphabet-cyclic-ascent-arrays/hardin-q-arrays.lean
```
