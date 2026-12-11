# Disproof of Danai–Ellis–Thanatipanonda Conjecture 3.1 (Multi-Pile OOOOOOB, Version C)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25021322.svg)](https://doi.org/10.5281/zenodo.25021322)

**Author:** Jon McBee (Independent Researcher, Coracle · `jon@coracle.us` · ORCID [`0009-0000-7524-4470`](https://orcid.org/0009-0000-7524-4470))  
**Zenodo Preprint DOI (`v1.0`):** [`10.5281/zenodo.25021322`](https://doi.org/10.5281/zenodo.25021322) ([Zenodo Record](https://zenodo.org/records/25021322)) · **Concept DOI:** [`10.5281/zenodo.25021321`](https://doi.org/10.5281/zenodo.25021321)  
**Hexagon Math:** [`hexagon:2612.01254`](https://hexagonmath.org/abs/2612.01254) *(submitted, pending moderation; [receipt](https://hexagonmath.org/submit/1ff90e46-ac9b-4fea-a5a8-44623ac61972))*

Complete zero-Mathlib Lean 4.33.1 kernel-verified disproof, independent exact C and Python verifiers, and standalone preprint refuting **Conjecture 3.1** of Alon Danai, Paul Ellis, and Thotsaporn Aek Thanatipanonda, *"Generalizing OOOOOOB"* (*Discrete Mathematics Letters* **18** (2026), 129–136; [`arXiv:2605.23213`](https://arxiv.org/abs/2605.23213)).

## Summary of Results

Writing $(a_1,\dots,a_n)$ for a position with $a_i$ piles of size $i$:

1. **Both directions of Conjecture 3.1 ($a_i \ge 2$, $n \ge 3$) fail at $n = 7$ (Lean 4.33.1 kernel-verified):**
   - **Forward failure ($G_1$):** $(2,2,2,2,2,2,3)$ has $63 \equiv 0 \pmod 3$ tokens, yet is an $\mathcal{N}$-position — removing one token from each of the two $1$-piles reaches $H_1 = (0,2,2,2,2,2,3)$ ($61 \equiv 1 \pmod 3$ tokens), which is a $\mathcal{P}$-position.
   - **Reverse failure ($G_2$):** $(2,2,2,2,2,2,4)$ has $70 \equiv 1 \pmod 3$ tokens, yet is a $\mathcal{P}$-position.
   - **Literal $n = 2$ omissions:** $(2,2)$ ($6$ tokens) and $(2,5)$ ($12$ tokens) are also verified as $\mathcal{N}$-positions in Lean 4.33.1 (`win_G0a`, `win_G0b`).
2. **Exact landscape for $n \le 9$ (2× independently cross-checked in exact C + Python):**
   - $0$ non-excluded mismatches for $n \in \{3,4,5,6\}$ in tested ranges ($A = 12,10,8,12$).
   - Finite nine-point phase-shift island along $(2,2,2,2,2,2,b)$ at $b \in \{3,4,6,7,9,10,12,13,15\}$, with modulo-$3$ recovery for $16 \le b \le 28$.
   - Symmetric all-twos failures at $n = 8$ ($(2^8)$, $72$ tokens, $\mathcal{N}$; $(2^7,4)$, $88$ tokens, $\mathcal{P}$) and $n = 9$ ($(2^9)$, $90$ tokens, $\mathcal{N}$).
3. **Refutation of the amended threshold $a_i \ge 3$ at $n = 9$ (2× independently cross-checked in exact C):**
   - $(3^9)$ has $135 \equiv 0 \pmod 3$ tokens, yet is an $\mathcal{N}$-position ($15$ $\mathcal{P}$-options of $133$ tokens, starting with $(1,3^8)$).
   - $(4,3,3,3,3,3,3,3,4)$ has $145 \equiv 1 \pmod 3$ tokens, yet is a $\mathcal{P}$-position.

## Files in This Directory

- `mcbee-2026-oooooob-version-c.tex` / `mcbee-2026-oooooob-version-c.pdf` — Standalone `amsart` preprint.
- `lean/` — Zero-Mathlib Lean 4.33.1 formalization (`42` build targets, `1,683` source LOC + `608 KB` `CertTree.lean` encoding a shared `11,680`-node certificate across `32` parallel chunks):
  - `OOOOOOB/Game.lean` (`278` lines): Version C rules (`Step`), normal-play determinacy (`Win`/`Lose`), Lemma 1.1 (`allEven_lose`), and `Conjecture3_1` / `Conjecture3_1_literal`.
  - `OOOOOOB/Bridge7.lean` (`646` lines): 35-bit radix-32 state compression, bidirectional simulation, and `cert_lose` reflection theorem.
  - `OOOOOOB/CertTree.lean`, `OOOOOOB/Cert/Chunk00.lean`..`Chunk31.lean`, `OOOOOOB/CertCheck.lean`: shared `11,680`-node winning-strategy certificate for `H1` and `G2`.
  - `OOOOOOB/CertH1.lean`, `OOOOOOB/CertG2.lean`, `OOOOOOB/Main.lean`, `audit_axioms.lean`: all `14` exported headline theorems verified strictly in `[propext, Classical.choice, Quot.sound]`.
- `verify/` — Independent exact verifiers (`verify_oooooob.c`, `verify_n9_cross.c`, zero-float `verify_oooooob.py`, `generate_lean_certs.py`, `verification_summary.json`).
- `email_to_authors.md` — Draft correspondence to Danai, Ellis, and Thanatipanonda.

## Reproducibility

```bash
# 1. Zero-Mathlib Lean 4.33.1 build and axiom audit
cd lean && lake build && lake env lean audit_axioms.lean

# 2. Exact C (two independent implementations) and zero-float Python verifiers
cc -O3 verify/verify_oooooob.c -o /tmp/verify_oooooob && /tmp/verify_oooooob
cc -O3 verify/verify_n9_cross.c -o /tmp/verify_n9_cross && /tmp/verify_n9_cross
python3 verify/verify_oooooob.py

# 3. Rebuild preprint PDF
tectonic mcbee-2026-oooooob-version-c.tex
```
