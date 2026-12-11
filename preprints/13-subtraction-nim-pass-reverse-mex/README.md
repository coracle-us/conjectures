# Preprint 13: Complete Resolution of the Larsson–Manabe–Miyadera Reverse-Mex and Pass-Nim Conjectures

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25100379.svg)](https://doi.org/10.5281/zenodo.25100379)

**Author:** Jon McBee (Independent Researcher, Coracle · `jon@coracle.us` · ORCID [`0009-0000-7524-4470`](https://orcid.org/0009-0000-7524-4470))  
**Zenodo Preprint DOI (`v3.0`):** [`10.5281/zenodo.25100379`](https://doi.org/10.5281/zenodo.25100379) ([Zenodo Record](https://zenodo.org/records/25100379)) · **Concept DOI:** [`10.5281/zenodo.25052982`](https://doi.org/10.5281/zenodo.25052982) · `v2.0`: [`10.5281/zenodo.25093849`](https://doi.org/10.5281/zenodo.25093849) · `v1.0`: [`10.5281/zenodo.25052983`](https://doi.org/10.5281/zenodo.25052983)  
**Hexagon Math:** [`hexagon:2612.01257`](https://hexagonmath.org/abs/2612.01257) *(submitted, pending moderation; [receipt](https://hexagonmath.org/submit/5ac876f8-e74e-4d76-8089-af9665428ad9))*  
**License:** CC BY 4.0

Complete resolution and **zero-Mathlib Lean 4.33.1** formalization of all three conjectures in Section~5 (*Conjectures*) of Urban Larsson, Hikaru Manabe, and Ryohei Miyadera, *"A Subtraction Nim with a Pass"* ([`arXiv:2605.14321`](https://arxiv.org/abs/2605.14321)).

## Summary of Main Results

1. **Resolution of Conjecture 1 + Universal Periodic Cycle Structure (`GeneralReverseMex.lean`):**
   - **Ferguson Pairing (`vWall3_eq_one_iff`):** For any $0 < s_1 \le s_2, s_3$ and all $x \ge 0$, $g_0(x) = 1 \iff s_1 \le x \wedge g_0(x - s_1) = 0$.
   - **Periodic Inclusion–Exclusion (`cycle_Tp_eq_Tm` & friends):** On any periodic forward-$\mex$ cycle of period $p$ over $\{s_1, s_2, s_3\}$, $T^+ = T^-$ pointwise on $\ZZ/p\ZZ$ and $g(x) = 0 \iff \operatorname{revMex}_3(x) = 0$. With Ferguson pairing, $g(x) = 1 \iff \operatorname{revMex}_3(x) = 1$, $g(x) = 2 \implies \operatorname{revMex}_3(x) = 2$, and every reverse-$\mex$ violation satisfies $g(x) = 3$, $\operatorname{revMex}_3(x) = 2$, and $g(x + s_1) = 0$.
   - **Universal Eventual Sufficiency (`cycle_condA_implies_revMex`, `vWall3_condA_implies_revMexFrom`):** Via a coupled top/bottom $(0, 1)$ strip-parity induction, Condition~$(a)$ unconditionally implies reverse-$\mex$ everywhere on every periodic forward-$\mex$ cycle satisfying Ferguson pairing, and therefore implies eventual reverse-$\mex$ ($x \ge q$) on every anchored three-move subtraction game $0 < s_1 < s_2 < s_3$.
   - **Exact Eventual Equivalence (`cycle_revMex_iff_condASym`, `vWall3_revMexFrom_iff_condASym`):** Pointwise symmetrizing Condition~$(a)$ across $\{s_2, s_3\}$ (Condition~$(a^{\mathrm{sym}})$, `SatisfiesCondASym`) closes the cycle-necessity gap completely, yielding an exact if-and-only-if characterization of reverse-$\mex$ on every periodic forward-$\mex$ cycle satisfying Ferguson pairing and of eventual reverse-$\mex$ ($x \ge q$) on every anchored three-move subtraction game.
   - **Global Sufficiency Disproof (`conj1_global_counterexample`):** $S = \{1, 4, 10\}$ ($q = 16, p = 11$) satisfies Condition~$(a)$ and eventual reverse-$\mex$ for $x \ge 16$, yet fails global reverse-$\mex$ at $x = 10$ ($g_0(10) = 3 \ne 0 = \operatorname{revMex}_3(10)$).
   - **Periodic-Cycle Necessity Disproof (`conj1_abstract_cycle_counterexample`):** On $p = 7, S = \{3, 4, 6\}$, the cycle $g_{\mathrm{cyc}7} = (0, 2, 0, 1, 3, 1, 2)$ satisfies forward-$\mex$, Ferguson pairing, and reverse-$\mex$ everywhere, yet fails Condition~$(a)$ at $(w, d) = (0, 4)$.

2. **Unconditional Proof of Conjecture 2 (`AdditiveReverseMex.lean`):**
   - For every additive subtraction set $S(m, \delta) = \{m, m + \delta, 2m + \delta\}$ ($m, \delta \ge 1$), building on [`AdditiveSub`](../12-additive-sink-wall-duality/) ([`10.5281/zenodo.25023543`](https://doi.org/10.5281/zenodo.25023543)), global reverse-$\mex$ holds for all $x \ge 0$ (`vWall_reverse_mex`) and Condition~$(a)$ holds unconditionally on $[0, p(m, \delta))$ (`additive_satisfies_cond_a`).

3. **Complete Classification of Conjecture 3 (`PassNim.lean`):**
   - **Dilation / Residue Split (`passNim_residue_split`):** For all $a, s_1, s_2, s_3 \ge 1$, $g_1(a s_1, a s_2, a s_3; x)$ splits on $a \mid x$ into $g_1(s_1, s_2, s_3; \lfloor x/a \rfloor)$ (if $a \mid x$) and $h_1(s_1, s_2, s_3; \lfloor x/a \rfloor)$ (if $a \nmid x$).
   - **Proved across every valid $(a, n)$ ($a \ge 1$):**
     - Family~$(a)$ $\{a, 2an, 2an+a\}$ at $n = 1$ (`famA_n1_conj3`, period $4a$) and $n \ge 3$ (`famA_conj3`, sharp threshold $a(6n+4)+1$, period $4na$).
     - Family~$(b)$ $\{a, (2n+1)a, (2n+3)a\}$ for $n \ge 2$ (`famB_conj3`, threshold $a(2n+3)+1$, period $2a$, $g_1 < 4$ everywhere).
     - Family~$(iii)$ $\{a, (2n+1)a, (2n+5)a\}$ for $n \ge 1, n \ne 2$ (`famC_conj3`, threshold $a(2n+5)+1$, period $2a$, $g_1 < 4$ everywhere).
     - Global ground-sequence reverse-$\mex$ (`vWall_reverse_mex`, `oddMoves_g0_revMex3`).
   - **Infinite counterexample families for all $a \ge 1$ at every omitted small-$n$ case:**
     - Family~$(a)$ $n = 2$ ($\{a, 4a, 5a\}$ at $x = 18a$: $g_1 = 4$, $\operatorname{fwdMex}_3 = 0$, $\operatorname{revMex}_3 = 3$; `famA_n2_counterexample`).
     - Family~$(b)$ $n = 1$ ($\{a, 3a, 5a\}$ at $x = 6a$: $g_1 = 1 \ne 0 = \operatorname{fwdMex}_3$; `famB_n1_counterexample`).
     - Family~$(iii)$ $n = 2$ ($\{a, 5a, 9a\}$ at $x = 10a$: $g_1 = 1 \ne 0 = \operatorname{fwdMex}_3$; `famC_n2_counterexample`).

## Files in This Directory

- [`main.tex`](main.tex) / [`main.pdf`](main.pdf) — Standalone `amsart` manuscript ($13$ pages).
- `lean/` — Zero-Mathlib Lean 4.33.1 package `PassSub` ($6{,}508$ LOC across `Defs.lean`, `AdditiveReverseMex.lean`, `GeneralReverseMex.lean`, `PassNim.lean`, `PassSub.lean` + $25$-line `audit_axioms.lean`, importing $2{,}270$ LOC in `AdditiveSub/` for $8{,}803$ total LOC):
  - All $23$ audited headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (`conj1_global_counterexample` and `conj1_abstract_cycle_counterexample` on `[propext, Quot.sound]`), with $0$ errors, $0$ warnings, and $0$ escape tokens.
- `verify/` — Standalone exact verifiers:
  - `verify_pass_reverse_mex.c` — Exact integer C verifier checking all $69{,}256$ primitive games ($1 \le s_1 < s_2 < s_3 \le 80$), $3{,}600$ additive pairs ($1 \le m, \delta \le 60$), and $107{,}100$ Pass-Nim residue checks ($1 \le a \le 6, 1 \le n \le 15$).
  - `verify_pass_reverse_mex.py` — AST-enforced zero-float Python~3 verifier ($3{,}472$ primitive games $s_3 \le 30$, $400$ additive pairs, $25{,}020$ Pass-Nim residue checks).
- [`email_to_authors.md`](email_to_authors.md) — Draft correspondence to Larsson, Manabe, and Miyadera.

## Reproducibility

```bash
# 1. Zero-Mathlib Lean 4.33.1 build and axiom audit
cd lean && lake build && lake env lean audit_axioms.lean

# 2. Independent exact C and zero-float Python verifiers
gcc -O3 -Wall -Wextra -Werror verify/verify_pass_reverse_mex.c -o /tmp/verify_pass_reverse_mex && /tmp/verify_pass_reverse_mex
python3 verify/verify_pass_reverse_mex.py

# 3. Rebuild preprint PDF
/opt/homebrew/bin/tectonic main.tex
```
