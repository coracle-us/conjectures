# Draft Email to Julien Boulanger

**To:** Julien Boulanger (`jboulanger@cmm.uchile.cl`)  
**From:** Jon McBee (`jon@coracle.us`)  
**Subject:** Explicit counterexample to Conjecture 3.6 in *Connection points on double regular polygons* (`arXiv:2501.14657`)  
**Attachment:** `mcbee-2026-boulanger-heptagon.pdf`

---

Dear Julien,

I hope this note finds you well. I enjoyed reading your paper *"Connection points on double regular polygons"* (*Journal of Modern Dynamics* 21 (2025), 693–718; `arXiv:2501.14657`), and wanted to share an explicit counterexample we found—and formally verified in Lean 4—disproving **Conjecture 3.6** for the heptagonal Hecke group $\mathcal{H}_7$.

Let $\lambda = 2\cos(\pi/7)$ and $\mathcal{O} = \mathbb{Z}[\lambda]$. Consider the pair
$$x = 5 + 2\lambda + 3\lambda^2, \qquad y = -2 - 6\lambda + 4\lambda^2 \qquad (x, y \in \mathcal{O}).$$
1. **Coprimality:** $(-7 - 5\lambda + 5\lambda^2)x + (-12 - 5\lambda + \lambda^2)y = 1$ in $\mathcal{O}$.
2. **Modulo-two reduction:** $y = 2(-1 - 3\lambda + 2\lambda^2) \equiv 0 \pmod{2}$ and $x(1 + \lambda + \lambda^2) = 1 + 2(-2 + 10\lambda + 12\lambda^2) \equiv 1 \pmod{2}$, so $\Psi([x:y]) = [\bar{1}:\bar{0}] = \Psi(\infty) \in \overline{\mathcal{H}}_7 \cdot \Psi(\infty)$.
3. **Hyperbolic stabilizer in $G_7 = \langle S, T \rangle \le \operatorname{SL}_2(\mathcal{O})$:** Setting $w(k) = S T^{-k} = \bigl(\begin{smallmatrix} 0 & -1 \\ 1 & -k\lambda \end{smallmatrix}\bigr)$, the 18-step word
   $$W = w(d_{17}) \cdots w(d_0) \in G_7, \qquad \mathbf{d} = (58, 1, -1, 1, 2, 2, 1, -1, 1, -58, -1, 1, -1, -2, -2, -1, 1, -1),$$
   fixes $[x:y]$ projectively (in fact $W(x,y)^T = \alpha(x,y)^T$ for the unit $\alpha = -2251097 + 6305992\lambda - 2806272\lambda^2 \in \mathcal{O}^\times$, corresponding to a purely periodic nearest-$\lambda$ Rosen continued fraction of period $18$) and has trace
   $$\operatorname{tr}(W) = 936053182 - 1349582976\lambda - 1693572160\lambda^2 < -2.$$
   By the $7$-torsion normal form of $G_7$, every matrix entry in $G_7$ lies in $\{0\} \cup (-\infty,-1] \cup [1,\infty)$, which forces any element of $G_7$ fixing a cusp in $G_7 \cdot [1:0]$ to have trace in $[-2, 2]$. Hence $[x:y] \notin G_7 \cdot [1:0]$ and $x/y \notin \mathcal{H}_7 \cdot \infty$.

I have attached a short preprint (`mcbee-2026-boulanger-heptagon.pdf`, Zenodo DOI `10.5281/zenodo.24937938`: https://doi.org/10.5281/zenodo.24937938) containing the complete self-contained proof, the $9$-step anti-palindromic factorization $W = -(JV_1)^2$, and the full $18$-step trajectory. The disproof is also machine-checked end-to-end in Lean 4.33.1 + Mathlib (519 lines, standard axioms `[propext, Classical.choice, Quot.sound]`):

- Lean proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2501.14657.lean
- Statement: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/arxiv-2501.14657.lean
- Left to Solve problem page (receipt `#11109`): https://lefttosolve.com/p/arxiv-2501.14657

Of course, this leaves open whether Conjectures 3.7 and 1.3 on connection points on the double regular heptagon hold independently or also fail along non-periodic directions such as $x/y$. I would be very glad to hear your thoughts.

Best regards,

Jon McBee  
Independent Researcher, Coracle  
`jon@coracle.us` | https://orcid.org/0009-0000-7524-4470
