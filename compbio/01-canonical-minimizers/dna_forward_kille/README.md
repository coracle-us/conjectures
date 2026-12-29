# DNA Forward Sampling Schemes & Kille et al. (2024) Lower Bound (`minimizer-density-lower-bound-dna`)

Companion package to [`compbio/01-canonical-minimizers/`](../PROBE_RESULTS.md) (Preprint #59, [`doi:10.5281/zenodo.25732236`](https://doi.org/10.5281/zenodo.25732236)) resolving the primary open DNA benchmark case $(w, k) = (3, 4)$ of [`minimizer-density-lower-bound-dna`](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/content/biology/problems/minimizer-density-lower-bound-dna.json) (Conjecture 1 of Kille, Groot Koerkamp, McAdams, Liu, and Treangen, *Bioinformatics* 41(1):btae736, 2024) and proving a Lean 4.33.1 infinite-family separation between single-stranded forward schemes and Watson–Crick strand-equivariant forward schemes.

---

## Summary of Certified Results

| Regime $(\sigma, w, k)$ | Window / Context Count | Kille Lower Bound $g_\sigma(w, k)$ | Best $k$-mer Minimizer / $S_4$-Quotient | Certified Forward Scheme $d(f)$ | Status |
|:---|:---|:---|:---|:---|:---|
| **DNA $(4, 3, 4)$** | $4^6 = 4{,}096$ / $4^7 = 16{,}384$ | **`439/1024`** (`7,024 / 16,384`) | $4$-mer min: `7,160 / 16,384` (`895/2048`)<br>$S_4$-RGS (`187` vars): `7,264 / 16,384` | **`439/1024`** (`7,024 / 16,384`, **`0` gap**) | **SOLVED (Exact Tight Witness)** |
| **DNA $(4, 3, 4)$ Canonical Mode-A** | $2{,}080$ $\operatorname{rc}$-orbits ($64$ pals $= 1$) | `439/1024` (single-stranded) | Canonical $4$-mer `T3` $>$ `7,160 / 16,384` | **`> 439/1024` proved**; best `1,773/4,096` (`7,092 / 16,384`) | **PROVED IMPOSSIBLE (`CanonicalForwardObstruction.lean`)** |
| **DNA $(4, 4, 5)$** | $4^8 = 65{,}536$ / $4^9 = 262{,}144$ | `10923/32768` (`87,384 / 262,144`) | $5$-mer min: `94,987 / 262,144` (`+8.70%`) | **`5483/16384`** (`87,728 / 262,144`, **`+0.394%`**) | **Constructive Upper Bound ($22\times$ gap reduction)** |
| **Binary $(2, 5, 6)$** | $2^{10} = 1{,}024$ / $2^{11} = 2{,}048$ | **`35/128`** (`560 / 2,048`) | — | **`35/128`** (`560 / 2,048`, **`0` gap**) | **SOLVED (Exact Tight Witness)** |
| **Binary $(2, 3, 7)$ & $(2, 3, 10)$** | $2^9 = 512$ & $2^{12} = 4{,}096$ | **`411/1024`** & **`197/512`** | $t=4$ mod-minimizer seed | **`411/1024`** & **`197/512`** (**`0` gap**) | **SOLVED (Exact Tight Witnesses)** |

---

## Direct Pairing with `01-canonical-minimizers`: Infinite-Family Strand-Equivariant Obstruction

At $(w, k) = (2r + 1, 2r + 2)$ ($r \ge 1$, so $k \equiv 1 \pmod w$, including $(3, 4)$ and $(5, 6)$), window length $\ell = 4r + 2$ is even while $w = 2r + 1$ is odd, so strict Mode-A Watson–Crick strand equivariance $f(\operatorname{rc}(W)) = 2r - f(W)$ uniquely fixes every palindromic window $P = \operatorname{rc}(P)$ to the midpoint $f(P) = r$.

In [`CanonicalForwardObstruction.lean`](CanonicalForwardObstruction.lean) (`0 sorry`, `0 native_decide`, axioms `[propext, Quot.sound]`), we prove **`canonical_forward_kille_obstruction`**:
- On the pure $(4r + 3)$-necklace $S_r = (a\bar{a})^{2r+1}\bar{a}$ (for $r=1$: `ATATATT`), both $u_0 = (a\bar{a})^{2r+1}$ (`ATATAT`) and $u_{4r+2} = (\bar{a}a)^{2r+1}$ (`TATATA`) are $\operatorname{rc}$-palindromes, forcing $f(u_0) = f(u_{4r+2}) = r$ and charging the transition $u_{4r+2} \to u_0$.
- Attaining Kille's bound $\lceil (4r+3)/(2r+1) \rceil = 3$ on $S_r$ leaves at most $2$ charged transitions across the remaining $(4r+2)$-step path from $r$ to $r$. By zero-slack potential telescoping ($(2r+1)\cdot 2 - (4r+2) = 0$), both boundary edges $u_0 \to u_1$ and $u_{4r+1} \to u_{4r+2}$ must be uncharged, uniquely forcing $f(u_1) = r - 1$ and $f(u_{4r+1}) = r + 1$.
- Yet $E_r = \bar{a}\bar{a}(a\bar{a})^{2r}\bar{a}$ (for $r=1$: `TTATATT`) is a direct de Bruijn chord $u_{4r+1} \to u_1$, requiring $r + 1 = f(u_{4r+1}) \le f(u_1) + 1 = r$, contradiction!

Hence **no** strand-equivariant forward sampling scheme over any even alphabet $\sigma \ge 2$ can attain $g_\sigma(2r+1, 2r+2)$:
- At $(\sigma, w, k) = (2, 3, 4)$, **non-forward** canonical minimizers (`T2`/`T2A`, Preprint #59) escape this obstruction via backward strand-flip jumps to attain $g_2(3, 4) = 7/16$, whereas every **forward** canonical scheme satisfies $d(f) \ge 57/128 > 7/16$.
- At $(\sigma, w, k) = (4, 3, 4)$, our **asymmetric forward** sampling scheme ([`dna_w3_k4_exact_439_1024.json`](dna_w3_k4_exact_439_1024.json)) attains $g_4(3, 4) = 439/1024$ (`7,024 / 16,384`) with zero gap, whereas every Mode-A strand-equivariant forward scheme is strictly obstructed above `439/1024` (reaching `7,092 / 16,384 = 1,773 / 4,096`, which still beats every single-stranded $4$-mer minimizer).

---

## Files & One-Command Verification

- [`dna_w3_k4_exact_439_1024.json`](dna_w3_k4_exact_439_1024.json) / [`dna_w3_k4_exact_439_1024.txt`](dna_w3_k4_exact_439_1024.txt) — Explicit `4,096`-window DNA forward sampling scheme attaining $d(f) = 7024 / 16384 = 439 / 1024 = g_4(3, 4)$.
- [`dna_w4_k5_upper_5483_16384.txt`](dna_w4_k5_upper_5483_16384.txt) — Explicit `65,536`-window DNA forward sampling scheme achieving $d(f) = 87728 / 262144 = 5483 / 16384$ (`0` forward violations, `+0.394%` above $g_4(4,5) = 10923 / 32768$).
- [`solve_dna_forward_kille.cpp`](solve_dna_forward_kille.cpp) — C++20 focused necklace-repair and distributive-lattice cycle-tabu augmenting solver.
- [`CanonicalForwardObstruction.lean`](CanonicalForwardObstruction.lean) — Zero-Mathlib Lean 4.33.1 proof of `canonical_forward_kille_obstruction`.
- [`verify_dna_forward_kille.py`](verify_dna_forward_kille.py) — Zero-code-reuse standalone Python verifier implementing the `minimizer-density-lower-bound-dna.json` checker specification.

```bash
python3 compbio/01-canonical-minimizers/dna_forward_kille/verify_dna_forward_kille.py
```
