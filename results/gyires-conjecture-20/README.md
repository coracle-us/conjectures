# Gyires's Permanent Ratio Conjecture (Minc Conjecture 20): Complete Exact Resolution at Order $n = 4$ and Quantitative All-$n$ Theorems

## Main Results

Let $\Omega_n$ denote the Birkhoff polytope of $n \times n$ doubly stochastic matrices, $J_n := \frac{1}{n}\mathbf{1}\mathbf{1}^T$, and $d_n := \frac{n!}{n^n} = \operatorname{per}(J_n)$.
**Gyires's Permanent Ratio Conjecture** (B. Gyires, 1978; H. Minc, *Permanents*, Conjecture 20 / 1983 survey) asserts that for every $A \in \Omega_n$,
$$4\,\operatorname{per}(A)^2 \;\ge\; d_n\bigl(\operatorname{per}(A A^T) + \operatorname{per}(A^T A) + 2\,\operatorname{per}(A^2)\bigr), \qquad \text{equality iff } A = J_n.$$
Its **stronger single-term strengthening** is
$$\mathcal{G}_n(A):\qquad \operatorname{per}(A)^2 \;\ge\; d_n\,\operatorname{per}(A A^T), \qquad \text{equality iff } A = J_n.$$

### Honest Scope Summary & Prior Literature Attribution

- **Prior literature:** Classical for $n \le 3$ (D. K. Chang, *Linear and Multilinear Algebra* 26(3):207–213, 1990, proved the 3-term Gyires conjecture for $n = 2, 3$ and on the entrywise ball $\min_{i,j} A_{ij} \ge \frac{n-2}{(n-1)^2}$, corresponding to Frobenius radius $O(n^{-2})$). Yair Lavi's Minc's-list tracker (`https://yair-lavi.com/mincs-list/`) reports resolving $n = 4$ on the boundary $\partial\Omega_4$ and in a neighborhood of $J_n$, leaving the full interior of the $9$-dimensional Birkhoff polytope $\Omega_4$ open.
- **Complete resolution at $n = 4$ (Theorem T1 & Corollary C1):** We prove the stronger single-term inequality $32\,\operatorname{per}(A)^2 \ge 3\,\operatorname{per}(A A^T)$ and Gyires's Conjecture 20 for **every** $A \in \Omega_4$ (full interior and boundary uniformly), with equality if and only if $A = J_4$.
  - Using Walsh–Hadamard conjugation $H A H = \operatorname{diag}(1, Y)$, the $9$-dimensional polytope $\Omega_4$ collapses rigorously to $4$ real scalars $(a, b, c, K)$.
  - In our standalone exact C++20 verifier (`certify_4d_exact.cpp`), the analytic ball $0 < \|A - J_4\|_F^2 \le \frac{9}{20}$ combines with a $3{,}923{,}214$-leaf outward-rounded Q30 `__int128` branch-and-bound certificate ($\sim 6.3\text{ s}$).
  - For our Lean 4.33.1 formalization (`emit_lean_trees.cpp` $\to$ `Order4Analytic.lean`, `Order4Outer.lean`, `Order4Tree1..4.lean`, `Order4TreeTop.lean`, `Order4Complete.lean`), an **829$\times$ tree compression** reduces the outer region $\|A - J_4\|_F^2 \ge \frac{1}{4}$ to just **4,726 Q20 leaves** (27 shards) checked completely inside Lean 4's pure kernel (`Order4.rootCertTree_ok` depends strictly on `[propext]`) alongside the analytic ball $0 < \|A - J_4\|_F^2 \le \frac{1}{4}$.
- **All-$n$ & Exact $n = 3$ Theorems:**
  1. **Structural Equivalences & Depth Barrier (Theorem A1):** For every $n \ge 1$, global $\mathcal{G}_n$ is equivalent to submultiplicativity of $\Phi(A) := \operatorname{per}(A)/d_n$ on $\Omega_n$ and to the Bargmann–Fock bound $([x_1 \cdots x_n]P_A)^2 \ge d_n \|P_A\|_{\mathrm{BF}}^2$; $\mathcal{G}_n(A) \wedge \mathcal{G}_n(A^T) \implies$ Gyires Conjecture 20; global $\mathcal{G}_n \implies$ Van der Waerden's theorem; and $\mathcal{G}_m \wedge \mathcal{G}_k \implies$ strict $\mathcal{G}_{m+k}$ on block direct sums $B \oplus C$.
  2. **All-$n$ Permutation-Equivalent PSD Matrices (Theorem A2):** $\operatorname{per}(A) \ge \operatorname{per}(A A^T)$ and $\mathcal{G}_n(A)$ (with equality iff $A = J_n$) for every $A \in \Omega_n$ permutation-equivalent to a symmetric PSD matrix.
  3. **All-$n$ $S_n$-Symmetric Lorentzian Polynomials & Uniform-Plus-Identity Matrices (Theorem A3 & Corollary A3.1):** Via Robin Hood majorization on log-concave symmetric slices, $([x_1 \cdots x_n]P)^2 \ge d_n \|P\|_{\mathrm{BF}}^2$ for every nonzero $S_n$-symmetric homogeneous degree-$n$ Lorentzian polynomial $P$, yielding $\mathcal{G}_n(A_\beta)$ for all $A_\beta = (1-\beta)J_n + \beta I_n \in \Omega_n$ including negative eigenvalues $\beta \in [-\frac{1}{n-1}, 0)$ (e.g., the derangement matrix).
  4. **Complete Zero-Computer $n = 3$ Contraction, Van der Waerden, and $\mathcal{G}_3$ (Theorem A4):** Proves $\operatorname{per}(A) \ge \operatorname{per}(A A^T)$ for all $A \in \Omega_3$ (with exact characterization of all 22 equality matrices), Van der Waerden at $n=3$, and strict $\mathcal{G}_3(A)$ for $A \ne J_3$.
  5. **All-$n$ Quantitative Neighborhood Around $J_n$ (Theorem A5):** For all $n \ge 4$ and $A = J_n + X \in \Omega_n$ with $\rho = \|X\|_F > 0$, $\mathcal{G}_n(A)$ holds strictly whenever $\rho \le \frac{1}{10} n^{-5/12}$ (improving Chang's $O(n^{-2})$ Frobenius radius by $> n^{1.58}$), and dimension-independently whenever $\rho \le \frac{1}{20}$ and $\|X\|_{S_1} \le \frac{1}{10}\rho^{2/5}$ (in particular $\rho \le \frac{1}{50} r^{-5/6}$ when $\operatorname{rank}(A) \le r + 1$).
  6. **Continuous 1D Truncated-Gaussian Mother Inequality (Theorem A6):** Self-contained proof of $\lambda''(x) > 0$ for the inverse Mills ratio and $\int_I e^{-2mx}\,dw < 1$ for every centered exponentially tilted half-line Gaussian.
  7. **All-$n$ Structural Reduction (`BAL-AVG`, Proposition P7):** Conditional reduction of all-$n$ Lorentzian Bargmann–Fock and Gyires Conjecture 20 to a 1-step capacity-balanced inductive inequality.
- **Open boundary:** Unrestricted all-$n$ Gyires Conjecture 20 and $\mathcal{G}_n(A)$ on the interior of $\Omega_n$ away from $J_n$ for general $n \ge 5$ remain **open**.

---

## Complete Lean 4.33.1 + Mathlib Formalization

All main theorems (Orders 1–4, all-$n$ structural theorems, permutation-equivalent PSD, $S_n$-symmetric Lorentzian & uniform-plus-identity, exact $n=3$, explicit all-$n$ Frobenius/Schatten-1/low-rank neighborhoods, and the 1D truncated-Gaussian mother inequality) are formally verified in [`formal/Conjectures/GyiresConjecture20/`](../../formal/Conjectures/GyiresConjecture20/) (**16 modules, 13,761 LOC, 45/45 headline theorems strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, zero custom axioms**).

---

## Files

| File | Purpose |
|:---|:---|
| [`PROOF.md`](PROOF.md) | Complete unified mathematical proof combining the full $\Omega_4$ resolution (analytic ball + 4D Q30/Q20 exact branch-and-bound certificates) and all-$n$ / $n = 3$ theorems. |
| [`verify_all_n4.py`](verify_all_n4.py) | Standalone Python 3 (stdlib-only) zero-floating-point verifier for $n = 4$: checks Lemmas L1–L4, L7, L9 symbolically over $\mathbb{Q}$, compiles & executes `certify_4d_exact.cpp` (with `-Wall -Wextra -Werror`), and stress-tests 500 exact rational matrices in $\Omega_4$ plus the extremal circulant. |
| [`certify_4d_exact.cpp`](certify_4d_exact.cpp) | Standalone zero-float C++20 `__int128` Q30 outward-rounded 4D interval certifier for $\|A - J_4\|_F^2 \ge \frac{9}{20}$ (3,923,214 certified leaves, exact binary-tree conservation). |
| [`emit_lean_trees.cpp`](emit_lean_trees.cpp) | Standalone C++20 Q20 `__int128` compressed tree generator & independent exact checker reproducing the 4,726-leaf (27-shard) certificate formalized in `Order4Tree1..4.lean` and `Order4TreeTop.lean` ($0.06\text{ s}$). |
| [`verify_alln.py`](verify_alln.py) | Standalone Python 3 (stdlib-only) zero-floating-point verifier checking all exact polynomial identities, Bernstein sextic expansions, rational constant chains in Theorem A5, inverse Mills identity, and structural counterexamples. |

---

## Reproduction

```bash
# 1. Exact zero-float verification of all-n & n=3 identities and constant chains:
python3 verify_alln.py

# 2. Exact zero-float verification of n=4 lemmas + Q30 C++20 certifier (~7 s):
python3 verify_all_n4.py

# 3. Complete machine-checked Lean 4.33.1 + Mathlib build and axiom audit (from repo root):
cd ../../formal && lake build Conjectures.GyiresConjecture20 && lake env lean audit_all_axioms.lean
```
