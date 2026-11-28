# Proof of Lieb's Permanental Dominance Conjecture in Order Six

## Main Result

**Theorem (Order-6 General Subgroup Permanental Dominance Conjecture).**
*For every subgroup $H \le S_6$ (all $1{,}455$ subgroups in $56$ conjugacy classes), every irreducible complex character $\chi \in \operatorname{Irr}(H)$ ($317$ irreducible characters summed across the $56$ subgroup conjugacy classes: $207$ intransitive and $110$ transitive), and every $6 \times 6$ complex Hermitian positive semidefinite (PSD) matrix $A \succeq 0$, the normalized generalized matrix function is real and satisfies*
$$d_\chi^H(A) \;:=\; \frac{1}{\chi(1)} \sum_{\sigma \in H} \chi(\sigma) \prod_{i=0}^{5} A_{i,\sigma(i)} \;\le\; \operatorname{per}(A) \;:=\; \sum_{\sigma \in S_6} \prod_{i=0}^{5} A_{i,\sigma(i)}.$$

This completely resolves Lieb's General Subgroup Permanental Dominance Conjecture (1966) at order $n = 6$, advancing the general-subgroup frontier beyond $n \le 3$ (R. Tabata, 2015), $n = 4$ (S. Zeng, `arXiv:2608.21749`, Aug 2026), and $n = 5$ (our Paper 2, `10.5281/zenodo.24596022` / `hexagon:2611.01248v1`, Nov 2026). Orders $n \ge 7$ remain open for general subgroups $H \le S_n$.

### Prior-Priority Attribution (Important)

- **Daniel Tubbenhauer (`arXiv:2611.22058`, Nov 2026, *Positivity in symmetric webs and block permanents*, `github.com/dtubbenhauer/permanents`):** Proved and Lean-verified Marcus's block-permanent conjecture $\operatorname{per}(A) \ge \operatorname{per}(G)$ for all $m \le 4$ blocks of arbitrary size $k \ge 1$ (plus $m = 5, k \ge 3$ and asymptotic $k \ge 2\log_2 m$). This **prior-settles CORE #2 (`#51 ch0`: $C_2 \wr S_3$ trivial, $m = 3, k = 2$)** as well as `#53 ch0` ($S_3 \wr C_2$ trivial, $m = 2, k = 3$). No novelty is claimed for CORE #2; full priority belongs to Tubbenhauer. Our `core2_exact_cert.json` and `formal/Conjectures/LiebOrder6/Core2.lean` additionally provide an independent, 100% self-contained 51-term sparse rational vector-norm certificate inside our Multilinear Mixed-Degree Walled-Brauer Schur-Complement Cone on $K_{5,5}$ so that our Lean 4 formalization depends strictly on standard axioms with zero external dependencies.
- **Ordinary $S_n$ immanants:** Established through $n \le 13$ by Pate (1999) and through $n \le 15$ by Y. Li (`arXiv:2609.13412`, Sep 2026), covering `#56` ($S_6$, 11 irreps) and 5 of 7 irreps of `#55` ($A_6$, as $S_6$-averages). All 9 non-trivial $S_6$ immanants are also independently re-proved here via compact rational degree-6 WB-SOS certificates.
- **Intransitive reductions:** Lieb's block permanent inequalities (1966; re-proved self-contained via crossing-slice positivity in Lemma 2.1) combined with Tabata (2015), Zeng (`arXiv:2608.21749`), and our order-5 theorem (`10.5281/zenodo.24596022`) settle all 29 direct-product intransitive classes (161 irreps), while Propositions 3.1–3.2 handle all 11 non-direct subdirect-product classes (46 irreps).

---

## Proof Architecture Across All 56 Conjugacy Classes (317 Irreducible Characters)

| Category | Classes | Subgroups | Irreps | Proof Mechanism & Lean 4 Formalization |
|:---|---:|---:|---:|:---|
| **Intransitive: fixed-point ($S_5 \times S_1$)** | 19 | 780 | 78 | Lieb $(1,5)$ + Order $\le 5$ (`LiebOrder5`) — `Intransitive.lean` |
| **Intransitive: direct products ($S_4 \times S_2$, $S_3 \times S_3$)** | 10 | 265 | 83 | Lieb $(2,4), (3,3)$ + Order $\le 4$ — `Intransitive.lean` |
| **Intransitive: subdirect products ($S_4 \times S_2$, $S_3 \times S_3$)** | 11 | 131 | 46 | Prop 3.1 (indicator $\frac{1}{2}(1+\epsilon\otimes\operatorname{sgn})$ on 8 $S_4\times S_2$ classes) & Prop 3.2 (indicator + $3\times 3$ Chollet on 3 $S_3\times S_3$ classes) — `Intransitive.lean` |
| **Transitive INSIDE deg-6 WB-SOS (16 classes)** | 16 (part.) | 279 | 100 | **23 exact zero-FP degree-6 WB-SOS masters** ($\mathbb{Q}, \mathbb{Q}(i), \mathbb{Q}(\sqrt{5})$) + **5 elementary analytic masters** ($C_6, D_6$) + exact character-ring induction/conjugation DAG — `CertsS6_01..18`, `CertsS6`, `CertsS6E`, `Order6Base`, `Order6Complete` |
| **Transitive OUTSIDE deg-6 WB-SOS (7 orbits, 10 irreps)** | *(4 CORES)* | — | 10 | **CORE #1 (`#45 ch2`, $C_3 \wr C_2, \omega, +1$):** New elementary $2\times 2$ Gram $Q_\omega \succeq 0$ + rational SOS + zero-elevation Bernstein (`Core1.lean`).<br>**`#45 ch3`:** 2-line drop $-|d_\omega(C)|^2 \le 0$.<br>**CORE #2 (`#51 ch0`, $C_2 \wr S_3, \mathbf{1}$) & `#48 ch2`:** Prior-settled by **Tubbenhauer (`arXiv:2611.22058`)**; also independently proved via 51-term sparse rational WB-Schur cert (`core2_exact_cert.json`, `Core2.lean`); `#48 ch2` reduces via $3\times 3$ compound $P(A) \succeq 0$.<br>**CORES #3 & #4 (`#54 ch0, ch1`, $\operatorname{PGL}(2,5)$ triv/sign) & `#52 ch0` ($\operatorname{PSL}(2,5)$ triv):** New 23-block exact rational Multilinear Mixed-Degree WB-Schur certs on $K_{5,5}$ (`core3_exact_cert.json`, `core4_exact_cert.json`, $>93\%$ integer Gershgorin PD, 1,546/1,546 exact; `Cores34.lean`). |
| **Total** | **56** | **1,455** | **317** | **100% machine-checked in Lean 4.33.1 + Mathlib (`Conjectures.LiebOrder6`, 36 modules, 35,344 LOC, 55/55 audited theorems strictly `[propext, Classical.choice, Quot.sound]`).** |

---

## Complete Lean 4.33.1 + Mathlib Formalization

The entire theorem is formalized unconditionally in [`formal/Conjectures/LiebOrder6/`](../../formal/Conjectures/LiebOrder6/) (36 modules, 35,344 LOC, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms). The headline theorem `LiebOrder6.lieb_order6_all_subgroups` quantifies directly over every `H : Subgroup (Equiv.Perm (Fin 6))`, every finite-dimensional irreducible complex representation `ρ : Representation ℂ H V`, and every `A : Matrix (Fin 6) (Fin 6) ℂ` with `A.PosSemidef`:

```lean
theorem lieb_order6_all_subgroups
    (H : Subgroup (Equiv.Perm (Fin 6)))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).im = 0 ∧ (d_chi_H H ρ.character A).re ≤ A.permanent.re
```

All 23 degree-6 WB-SOS masters are verified inside Lean 4's pure C++ kernel via `decide +kernel` using deduplicated pre-materialized `P6` orbit trees across 18 LPT-balanced shards (`CertsS6_01..18`).

---

## Files

| File | Purpose |
|:---|:---|
| [`PROOF.md`](PROOF.md) | Complete self-contained mathematical proof covering all 56 conjugacy classes and 317 irreducible characters of $S_6$, including subdirect products, elementary transitive bounds, the $S_3 \wr C_2$ wreath tower, the 28-master WB-SOS layer, and all 4 non-WB CORES. |
| [`verify_lieb6_hard.py`](verify_lieb6_hard.py) | Standalone Python 3 (stdlib-only) zero-floating-point verifier (8/8 checks): enumerates all 1,455 subgroups / 56 classes / 317 irreps of $S_6$ from scratch, verifies all 11 subdirect classes, elementary transitive classes, $S_3 \wr C_2$ tower, compound reductions, CORE #1 rational SOS + Bernstein bounds, and CORES #3–#4 integer Gershgorin PD + 1,546/1,546 exact rational matching identities. |
| [`core3_exact_cert.json`](core3_exact_cert.json) | 23-block exact rational Multilinear Mixed-Degree WB-Schur certificate for CORE #3 (`#54 ch0`: $\operatorname{PGL}(2,5)$ trivial, $D=1000$, min Gershgorin PD margin $93.17\%$). |
| [`core4_exact_cert.json`](core4_exact_cert.json) | 23-block exact rational Multilinear Mixed-Degree WB-Schur certificate for CORE #4 (`#54 ch1`: $\operatorname{PGL}(2,5)$ sign, $D=50000$, min Gershgorin PD margin $93.87\%$). |
| [`verify_core2_exact.py`](verify_core2_exact.py) | Standalone Python 3 (stdlib-only) zero-floating-point + Hilbert-space verifier (4/4 checks) for our independent self-contained 51-term sparse rational WB-Schur certificate for CORE #2 (`#51 ch0`: $C_2 \wr S_3$ trivial, prior-settled by Tubbenhauer `arXiv:2611.22058`). |
| [`core2_exact_cert.json`](core2_exact_cert.json) | 51-term sparse rank-1 exact rational WB-Schur certificate (1,046 sparse entries) for CORE #2 matching `formal/Conjectures/LiebOrder6/Core2.lean`. |

---

## Reproduction

```bash
# 1. Zero-floating-point verification of S_6 lattice, subdirect, elementary, CORE #1, and CORES #3-#4 (8/8 checks):
python3 verify_lieb6_hard.py

# 2. Zero-floating-point + Hilbert-space verification of our independent CORE #2 certificate (4/4 checks):
python3 verify_core2_exact.py

# 3. Complete machine-checked Lean 4.33.1 + Mathlib build and axiom audit (from repo root):
cd ../../formal && lake build Conjectures.LiebOrder6 && lake env lean audit_all_axioms.lean
```
