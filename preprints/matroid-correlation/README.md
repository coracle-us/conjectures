# Exchange inequalities and the correlation constants of fields

Jon McBee · Independent Researcher, Coracle · [ORCID](https://orcid.org/0009-0000-7524-4470) · 12 December 2026  
Unrefereed preprint. OpenAI Codex was used extensively in mathematical discovery, proof development, Lean formalization, checking and manuscript preparation.

Read the [article](manuscript.pdf) or compile [its source](paper/main.tex) with standard LaTeX packages. Tectonic typeset this PDF. The article requires no figure downloads or PDF postprocessing.

## Question and proposed answer

For a finite matroid, give each basis weight equal to the product of positive real element weights. Mark two distinct elements that each occur in some bases and are absent from others. Let \(N_{ab}\) be the total weight of bases having those two membership bits. The correlation constant takes the supremum of \(N_{11}N_{00}/(N_{10}N_{01})\) over eligible pairs and weights, then over all finite matroids or only those representable over a fixed field.

The article gives a uniform upper bound \((3+2\sqrt{2})/4\) and proves that the binary field uniquely minimizes the field constant up to isomorphism. Over a finite field of order \(q\), the lower bound is \(4q/(3q+1)\). The binary upper bound is less than \(6/5\), which is at most the lower bound for all larger finite fields. Infinite fields have lower bound \(4/3\).

The exact universal value, the proposed binary value \(8/7\), and the existence of any finite example attaining \(4/3\) remain unresolved here. These results do not establish monotonicity across field sizes.

## Attribution and review

- [Huh, Schröter and Wang](https://doi.org/10.4171/JEMS/1119) define the constants, supply the rank-sensitive estimate in Theorem 5 and ask about field dependence after Theorem 7.
- [ICARM](https://matroid-correlation-constants.icarm.cloud/mathematics) credits Alexander Divoux and Shouda Wang with the limiting family for the universal lower bound. The article supplies an infinite-field realization. The research used resources from the NSF Institute for Computer-Aided Reasoning in Mathematics, NSF DMS 2425401.
- [Leake and Li](https://arxiv.org/abs/2611.05228) motivated the method through work on graph forests.

Review the mapping of the source question to the formal statements, the signed exchange calculation, and the finite-field counting argument independently. These materials provide no certification of publication priority.

## Replay the formal proofs

Use Lean 4.33.1 with Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. The toolchain and dependency revision are pinned in [proofs/lean](proofs/lean). With Elan, Git and a network connection for provisioning, run from the package root in a clean copy.

~~~sh
cd proofs/lean
lake update
lake exe cache get
bash check.sh --replay
~~~

For offline replay with the compiled dependencies already available, run this instead from the package root.

~~~sh
PKGROOT=/absolute/path/to/.lake/packages bash proofs/lean/check.sh --replay
~~~

The [script](proofs/lean/check.sh) builds the modules through DoublePort in a new directory, checks Kernel.lean at trust level zero, prints the relevant theorem types and axiom dependencies, and invokes leanchecker with the --fresh flag. The additional [CheckBounds.lean](proofs/lean/CheckBounds.lean) contains the earlier signature checks for the universal and infinite-field statements. To run it as well, in proofs/lean set out to the newly printed build directory and PKGROOT to the same dependency root, then run the following.

~~~sh
export LEAN_PATH="$out"
for p in "$PKGROOT"/*; do
    if [ -d "$p/.lake/build/lib/lean" ]; then
        export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"
    fi
done
lean -t0 -DwarningAsError=true CheckBounds.lean
leanchecker --fresh -v Constants
~~~

## Proof map

| Claim | Declaration | Source |
|---|---|---|
| Positive-weight bound | Corr.weighted_correlation | [Weights](proofs/lean/Weights.lean) |
| Uniform interval, infinite fields and binary versus infinite | Corr.interval, Corr.infinite_field_lower, Corr.field_dependence | [Constants](proofs/lean/Constants.lean) |
| Finite field upper estimate | Corr.finite_field_upper | [Constants](proofs/lean/Constants.lean) |
| Fixed-field lower estimate | Twin.lower | [Family](proofs/lean/Family.lean) |
| Finite field bounds and comparisons | Twin.sandwich, Twin.compare | [Ladder](proofs/lean/Ladder.lean) |

The formal development proves the bounds directly. The proof of the strict comparable-pair improvement using (4) is a written argument. The exact product formulas in Section 6 are given in prose. Lean obtains the required lower bound using a counting inequality. Some additional modules contain auxiliary results beyond the article.

The [first transcript](proofs/evidence/bounds-replay.txt) records the earlier Constants replay, with the signature file then named Kernel.lean. The [combined transcript](proofs/evidence/field-replay.txt) records the extended replay. Only the local build directory has been redacted. The checked claims in these historical logs report propext, Classical.choice and Quot.sound. No new kernel run was performed during packaging.
