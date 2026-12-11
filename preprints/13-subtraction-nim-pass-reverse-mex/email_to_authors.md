To: Urban Larsson <larsson@iitb.ac.in>, Hikaru Manabe <urakihebanam@gmail.com>, Ryohei Miyadera <runnerskg@gmail.com>
Subject: Complete resolution and Lean 4 formalization of the conjectures in arXiv:2605.14321 ("A Subtraction Nim with a Pass")

Dear Prof. Larsson, Hikaru, and Ryohei,

Following our earlier note on the additive sink-wall duality conjecture in arXiv:2601.18715v3, we have now completed a full resolution and standalone zero-Mathlib Lean 4.33.1 formalization of all three conjectures in Section 5 of your preprint "A Subtraction Nim with a Pass" (arXiv:2605.14321).

Summary of results (all 23 headline theorems kernel-verified in Lean 4.33.1 with standard axioms only):

1. Conjecture 1 (Universal eventual iff + sufficiency/necessity disproofs):
   - Structure: We prove Ferguson 0-1 pairing (g_0(x) = 1 iff x >= s_1 and g_0(x - s_1) = 0) and a periodic inclusion-exclusion theorem on Z/pZ (T^+ = T^- pointwise). Consequently, on every periodic forward-mex cycle satisfying Ferguson pairing, reverse-mex holds automatically at nim-values 0, 1, and 2, and every periodic failure is forced to be (g(x), revMex_3(x)) = (3, 2) with g(x + s_1) = 0.
   - Universal eventual sufficiency & exact iff characterization: Via a coupled top/bottom (0, 1) strip-parity induction, we prove unconditionally that Condition (a) implies reverse-mex on every periodic forward-mex cycle satisfying Ferguson pairing (`cycle_condA_implies_revMex`), and therefore implies eventual reverse-mex (x >= q) for every anchored 3-move subtraction game 0 < s_1 < s_2 < s_3 (`vWall3_condA_implies_revMexFrom`). Furthermore, pointwise symmetrizing Condition (a) over {s_2, s_3} (Condition (a^{sym})) closes the cycle-necessity gap completely, yielding an exact if-and-only-if characterization (`cycle_revMex_iff_condASym`, `vWall3_revMexFrom_iff_condASym`).
   - Sufficiency fails globally: S = {1, 4, 10} (preperiod q = 16, period p = 11) satisfies Condition (a) and eventual reverse-mex for x >= 16, yet fails global reverse-mex at x = 10 (g_0(10) = 3, revMex_3(10) = 0). Across all 69,256 primitive triples with s_3 <= 80, Condition (a) agrees with *eventual* reverse-mex on all 69,256 triples (60,056 true / 9,200 false), while 23,122 of those 60,056 fail globally in the preperiod.
   - Necessity fails on abstract 3-move cycles: on p = 7 and S = {3, 4, 6}, the cycle g_{cyc7} = (0, 2, 0, 1, 3, 1, 2) satisfies forward-mex, Ferguson pairing, and reverse-mex everywhere, yet fails Condition (a) at w = 0, d = 4.

2. Conjecture 2 (Proved unconditionally for all m, delta >= 1):
   - Building on our Winning Ways / palindromic Lean library for S(m, delta) = {m, m + delta, 2m + delta}, we prove both global reverse-mex (for all x >= 0) and Condition (a) unconditionally across both the linear and quadratic regimes.

3. Conjecture 3 (Complete classification for all a, n >= 1, proofs + infinite counterexamples):
   - Via a universal dilation / residue-split theorem (x mod a = 0 tracks g_1(1, s_2/a, s_3/a; floor(x/a)) while x mod a != 0 tracks h_1 with h_1(0) = 1), we prove Conjecture 3 for all a >= 1 in:
     * Family (a) {a, 2an, 2an+a} for n = 1 (period 4a) and all n >= 3 (sharp threshold a(6n+4)+1, period 4na),
     * Family (b) {a, (2n+1)a, (2n+3)a} for all n >= 2 (threshold a(2n+3)+1, period 2a),
     * Family (iii) {a, (2n+1)a, (2n+5)a} for all n >= 1, n != 2 (threshold a(2n+5)+1, period 2a),
     together with global reverse-mex of g_0 in all cases.
   - Conversely, we establish infinite counterexample families for every a >= 1 at the three omitted small-n boundaries:
     * Family (a) at n = 2 ({a, 4a, 5a}): at x = 18a >= 16a + 1, g_1(18a) = 4, violating g_1 < 4, fwdMex_3 = 0, and revMex_3 = 3 simultaneously.
     * Family (b) at n = 1 ({a, 3a, 5a}): at x = 6a >= 5a + 1, g_1(6a) = 1 != 0 = fwdMex_3(6a).
     * Family (iii) at n = 2 ({a, 5a, 9a}): at x = 10a >= 9a + 1, g_1(10a) = 1 != 0 = fwdMex_3(10a).

Preprint PDF, Lean 4 source, and exact C/Python verifiers are available at:
  Zenodo v3.0 DOI: https://doi.org/10.5281/zenodo.25100379 (Concept DOI: https://doi.org/10.5281/zenodo.25052982)
  Zenodo Record: https://zenodo.org/records/25100379
  GitHub: https://github.com/coracle-us/conjectures/tree/main/preprints/13-subtraction-nim-pass-reverse-mex

Thank you very much for posing this rich collection of conjectures!

Best regards,
Jon McBee
Independent Researcher, Coracle
jon@coracle.us
ORCID: https://orcid.org/0009-0000-7524-4470
