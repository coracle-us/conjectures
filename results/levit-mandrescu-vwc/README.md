# Smaller, Bipartite, and Lean 4-Verified Counterexamples to the Levit–Mandrescu Conjectures for Very Well-Covered Graphs

In July 2026, Lucas Baker publicly announced a first counterexample refuting both the unimodality and log-concavity conjectures of Levit and Mandrescu (2003–2007) for very well-covered (VWC) and corona graphs: the $4{,}074$-vertex connected corona $((39 K_{11} \cup 85 K_{12}) \vee \overline{K_{588}}) \circ K_1$ ($\alpha = 2037$, strict peaks $\{1086, 1101\}$, strict dip $1095$; LinkedIn announcement [`tesuji_levit-mandrescu-counterexample`](https://www.linkedin.com/posts/tesuji_levit-mandrescu-counterexample-activity-7487528446403768320-b1pc), tracked on `aiproofwatch.com` and `vibemathed.com`).

This directory contains five complementary advances:
1. **Smaller connected bipartite VWC (Ravindra) counterexamples** nearly $3\times$ smaller ($\alpha = 694, |V| = 1388$ for log-concavity; $\alpha = 704, |V| = 1408$ for unimodality) together with **smaller connected corona counterexamples** ($\alpha = 1721, |V| = 3442$ for log-concavity; $\alpha = 1973, |V| = 3946$ for unimodality, reducing Baker's corona by $64$ in $\alpha$ and $128$ in $|V|$).
2. **First end-to-end Lean 4.27.0 kernel-verified disproof (`VWCDisproof.lean`)** directly from `SimpleGraph`, zero Mathlib, zero escape tokens, proving `¬ IsLogConcave` at $\alpha = 694$ ($k = 351$) and `¬ IsUnimodal ∧ ¬ IsLogConcave` at $\alpha = 704$ (via the strict interior dip $s_{373} > s_{374} < s_{375}$ and LC failure at $k = 372$).
3. **Universal VWC Independence Polynomial Theorem** characterizing all VWC independence polynomials via weighted independent-set expansions (connecting Favaron's characterization with commutative-algebra precedents of Kimura–Terai–Yassemi 2018 and Brennan–Morey `arXiv:2412.10335`).
4. **Arbitrary $L$-modality theorem with strict interior local maxima and minima** (via a two-chain Ferrers tie-breaking poset layer) + explicit verified strict trimodal witness ($\alpha = 7602, |V| = 15204$).
5. **Exact zero-float strict log-concavity certification up to $\alpha \le 7$ ($|V| \le 14$)**, extending the known general VWC log-concavity threshold from $\alpha \le 5$ to $\alpha \le 7$ (note: VWC unimodality was already proved for $\alpha(G) \le 9$ by Levit–Mandrescu 2004/2007, corona $H \circ K_1$ unimodality for skeleton $\alpha(H) \le 4$ by Levit–Mandrescu 2003 and $5 \le \alpha(H) \le 8$ by Chen–Wang 2010, and forest coronas $F \circ K_1$ strictly log-concave by Levit `arXiv:2610.41102`, Oct 2026).

## Headline Results

| Result | Graph Class | Explicit Construction | $\alpha(G)$ | $\|V(G)\|$ | $\|E(G)\|$ | Exact Witness |
| :--- | :--- | :--- | ---: | ---: | ---: | :--- |
| **Bipartite LC witness** | Connected Bipartite VWC | $(122 K_{4,4}) \vee_X (206 K_2)$ | **694** | **1,388** | 102,686 | $s_{351}^2 < s_{350} s_{352}$ *(Lean 4 verified)* |
| **Bipartite Unimodality witness** | Connected Bipartite VWC | $(125 K_{4,4}) \vee_X (204 K_2)$ | **704** | **1,408** | 104,204 | Dip $s_{373} > s_{374} < s_{375}$ *(Lean 4 verified)*; global peaks $\{370, 375\}$ *(Python verified)* |
| **Corona LC witness** | Connected Corona $H \circ K_1$ | $((86 K_{14}) \vee \overline{K_{517}}) \circ K_1$ | **1,721** | **3,442** | 632,015 | $s_{645}^2 < s_{644} s_{646}$ |
| **Corona Unimodality witness** | Connected Corona $H \circ K_1$ | $((126 K_{10} \cup 10 K_{11}) \vee \overline{K_{603}}) \circ K_1$ | **1,973** | **3,946** | 834,303 | Peaks $\{1061, 1069\}$, dip $s_{1065} > s_{1066} < s_{1067}$ *(improves Baker 4,074)* |
| **Baker (July 2026, prior)** | Connected Corona $H \circ K_1$ | $((39 K_{11} \cup 85 K_{12}) \vee \overline{K_{588}}) \circ K_1$ | 2,037 | 4,074 | 861,804 | Peaks $\{1086, 1101\}$, dip $s_{1094} > s_{1095} < s_{1096}$ |
| **Pure-Clique Corona Unimodality** | Connected Corona $H \circ K_1$ | $((143 K_{10}) \vee \overline{K_{632}}) \circ K_1$ | **2,062** | **4,124** | 912,257 | Peaks $\{1107, 1124\}$, dip $s_{1109} > s_{1110} < s_{1111}$ |
| **Trimodal witness ($L = 3$)** | Connected Bipartite VWC | $(900 K_{4,4}) \to (450 K_{4,4} \cup 734 K_2) \to (1468 K_2)$ | **7,602** | **15,204** | 18,150,914 | Peaks $\{3874, 3952, 4027\}$, dips $\{3906, 4005\}$ |
| **Strict-LC frontier extended** | All VWC graphs | Exhaustive $(D, H)$ over OEIS A001930 | $\le \mathbf{7}$ | $\le \mathbf{14}$ | — | $3{,}104{,}967$ canonical $(D,H)$ at $\alpha=7$: **0** strict-LC failures (`__int128` zero-float) |

## Files

- `PROOF.md` — Complete mathematical proof: Favaron's characterization, Master Formula, Universal VWC Independence Polynomial Theorem, explicit bipartite & corona counterexamples (crediting Baker July 2026), two-chain Ferrers $L$-modality proof, exact $\alpha \le 7$ strict-LC certification, and full references.
- `VWCDisproof.lean` — Self-contained, zero-Mathlib (`Init` only), `sorry`-free, `axiom`-free, `native_decide`-free pure Lean 4 formalization (`2,257` lines). **Kernel-verified under `leanprover/lean4:v4.27.0` (`exit 0`, 0 errors, 0 warnings, ~19s, 0 escape tokens)**; `#print axioms` reports only `[propext, Classical.choice, Quot.sound]` on `disproof_log_concavity_vwc`, `disproof_unimodality_vwc`, and `indepPolyBVertex_eq_formula`, `[propext, Quot.sound]` on `indepPolyFormula_eq_coeffGFast`, and **no axioms** on `lc_witness_694`, `uni_dip_witness_704`, and `uni_lc_witness_704`. *Exact Lean scope:* proves `¬ IsLogConcave` at $\alpha = 694$ ($k = 351$) and `¬ IsUnimodal ∧ ¬ IsLogConcave` at $\alpha = 704$ (via the strict interior dip $s_{373} > s_{374} < s_{375}$ and LC failure at $k = 372$) end-to-end from `SimpleGraph`; exact global peak indices $\{370, 375\}$ of $G_{\mathrm{bip,uni}}$, corona witnesses, trimodal witness, and $\alpha \le 7$ exhaustion are verified by Python/C++.
- `verify_counterexamples.py` — Standalone zero-dependency Python 3.10+ verifier (explicit adjacency construction, symmetry/connectedness/bipartiteness/corona checks, direct Favaron (P1)+(P2) check on all $m$ matched pairs, brute-force $2^n$ small-graph calibrations, and exact arbitrary-precision integer polynomial verification of all 6 counterexamples).
- `exhaust_certify_m2_to_m7.cpp` — Self-contained C++20 (`__int128`, zero floats) exhaustive certifier of **strict** log-concavity ($s_k^2 > s_{k-1} s_{k+1}$) and exact sharp minimum LC ratios for all VWC graphs with $\alpha \in \{2, \dots, 7\}$ ($|V| \le 14$), including brute-force all-graph cross-checks at $\alpha = 2, 3$.
- `counterexamples.json` — Machine-readable summary of all counterexample parameters, exact witnesses, Lean 4.27.0 axiom ledger, and exhaustive certification tables.

## Reproduction

Requires Python 3.10+, a C++20 compiler with `__int128` support, and Lean 4 (`leanprover/lean4:v4.27.0`).

```bash
# 1. Zero-trust exact arbitrary-precision verification of all 6 counterexamples (~65s):
python3 verify_counterexamples.py

# 2. Exhaustive zero-float C++20 (__int128) certification of strict LC for alpha = 2..7 (n <= 14) (~4-13s):
c++ -O3 -std=c++20 -pthread exhaust_certify_m2_to_m7.cpp -o exhaust_certify_m2_to_m7
./exhaust_certify_m2_to_m7

# 3. Kernel-check the zero-Mathlib Lean 4 formalization (~19s):
elan run leanprover/lean4:v4.27.0 lean VWCDisproof.lean
```
