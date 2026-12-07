# Disproof of Boulanger's Conjecture 3.6 (`arXiv:2501.14657`)

Complete self-contained disproof and Lean 4.33.1 kernel verification of **Conjecture 3.6** from Julien Boulanger, *"Connection points on double regular polygons"* (*Journal of Modern Dynamics* **21** (2025), 693–718; [`arXiv:2501.14657`](https://arxiv.org/abs/2501.14657)).

## Summary of the Counterexample

For $\lambda = 2\cos(\pi/7)$ and $\mathcal{O} = \mathbb{Z}[\lambda]$ (minimal polynomial $t^3 - t^2 - 2t + 1$):

- **Counterexample pair:**
  $$x = 5 + 2\lambda + 3\lambda^2, \qquad y = -2 - 6\lambda + 4\lambda^2.$$
- **Coprimality certificate:** $(-7 - 5\lambda + 5\lambda^2)x + (-12 - 5\lambda + \lambda^2)y = 1$.
- **Modulo-two reduction:** $y = 2(-1 - 3\lambda + 2\lambda^2) \equiv 0 \pmod{2}$ and $x(1 + \lambda + \lambda^2) = 1 + 2(-2 + 10\lambda + 12\lambda^2) \equiv 1 \pmod{2}$, so $[\bar{x}:\bar{y}] = [\bar{1}:\bar{0}] = \Psi(\infty) \in \overline{\mathcal{H}}_7 \cdot \Psi(\infty)$.
- **18-step hyperbolic stabilizer:** With $w(k) = S T^{-k} \in G_7 = \langle S, T \rangle \le \operatorname{SL}_2(\mathcal{O})$ and
  $$\mathbf{d} = (58, 1, -1, 1, 2, 2, 1, -1, 1, -58, -1, 1, -1, -2, -2, -1, 1, -1),$$
  the word $W = w(d_{17}) \cdots w(d_0) \in G_7$ satisfies $W(x,y)^T = \alpha (x,y)^T$ with unit eigenvalue $\alpha = -2251097 + 6305992\lambda - 2806272\lambda^2 \in \mathcal{O}^\times$ and trace
  $$\operatorname{tr}(W) = 936053182 - 1349582976\lambda - 1693572160\lambda^2 < -2.$$
- **Orbit obstruction:** By the $7$-torsion normal form of $G_7$, every $M \in G_7$ satisfies $|M_{ij}| \in \{0\} \cup [1,\infty)$. Any element of $G_7$ projectively fixing a point in $G_7 \cdot [1:0]$ is $G_7$-conjugate to an upper-triangular matrix in $G_7$, forcing diagonal entries $\pm 1$ and trace in $[-2, 2]$. Thus $[x:y] \notin G_7 \cdot [1:0]$ and $x/y \notin \mathcal{H}_7 \cdot \infty$.

## Files in This Directory

- `mcbee-2026-boulanger-heptagon.tex` — LaTeX source (`amsart`, 10 pages).
- `mcbee-2026-boulanger-heptagon.pdf` — Compiled PDF preprint.
- `arxiv-2501.14657.lean` — Verified Lean 4.33.1 + Mathlib formal disproof (`519` lines, `[propext, Classical.choice, Quot.sound]`).
- `email_to_boulanger.md` — Draft correspondence to Julien Boulanger.
- `README.md` — This summary and reproducibility guide.

## Lean 4 Verification and Reproducibility

- **Formal statement:** `statements/arxiv-2501.14657.lean` (53 lines, `OMA.S_arxiv_2501_14657.main`) in [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents).
- **Formal disproof:** `proofs/arxiv-2501.14657.lean` (519 lines, `OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2501_14657.main)`).
- **Left to Solve receipt:** `#11109` (`verdict: accepted`, merged onto `lefttosolve2/open-math-agents` `main`).
- **Lean toolchain & axioms:** Lean 4.33.1 + Mathlib (`formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`); zero `sorry`, zero `native_decide`, axioms strictly `[propext, Classical.choice, Quot.sound]`.

### Rebuilding the PDF

```bash
tectonic mcbee-2026-boulanger-heptagon.tex
```

### Re-checking the Lean 4 Proof

From a clone of `lefttosolve2/open-math-agents` with `.oma/formal-conjectures` set up per `VERIFY.md`:

```bash
./tools/check.sh proofs/arxiv-2501.14657.lean verdict.json && cat verdict.json
```

Or directly inside `.oma/formal-conjectures`:

```bash
lake env lean ../../proofs/arxiv-2501.14657.lean
```
