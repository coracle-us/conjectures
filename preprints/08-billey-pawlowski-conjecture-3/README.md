# Preprint 08: Disproof of Billey–Pawlowski Conjecture 3 (OEIS A224287 / arXiv:2506.21064 Conjecture 4.152)

**Author:** Jon McBee (`jon@coracle.us`, [ORCID 0009-0000-7524-4470](https://orcid.org/0009-0000-7524-4470))

## Summary

Billey and Pawlowski conjectured in *Permutation patterns, Stanley symmetric functions, and generalized Specht modules* (J. Combin. Theory Ser. A 127 (2014), 85–120, Conjecture 3; `arXiv:1304.7870`; OEIS [A224287](https://oeis.org/A224287); and Billey–Gao–Pawlowski, `arXiv:2506.21064`, Conjecture 4.152) that every minimal non-multiplicity-free permutation has size at most $11$ (characterized by $189$ patterns in $S_6 \cup \dots \cup S_{11}$).

We disprove this conjecture via the explicit $S_{12}$ involution:
$$w = (4, 5, 6, 1, 2, 3, 11, 12, 9, 10, 7, 8) = 456123 \oplus 563412.$$

- **$w$ is not multiplicity-free:** $w$ admits two distinct Edelman–Greene tableaux of the self-conjugate staircase shape $(6,5,4,3,2,1)$ (so $[s_{(6,5,4,3,2,1)}] F_w = 2$ in $F_w = s_{(3,3,3)} s_{(4,4,2,2)}$).
- **Every pattern of $w$ of size $k \le 11$ is multiplicity-free:** Every proper pattern of $w$ belongs to the five-parameter direct-sum family $a(r,c) \oplus b(x,y,z)$ ($r,c \le 3$, $x,y,z \le 2$, $r+c+x+y+z \le 11$). Unwinding reduced words across the block boundary $r+c$ splits every Edelman–Greene tableau into a unique rectangular prefix and a skew extension enumerated exhaustively with pairwise distinct trimmed shapes across all $119$ reduced proper cases ($824$ skew tableaux total).

## Files in This Directory

- `mcbee-2026-billey-pawlowski-conj-3.tex` — LaTeX source (`amsart`) of the preprint.
- `mcbee-2026-billey-pawlowski-conj-3.pdf` — Compiled PDF preprint.
- `oeis-a224287.lean` — Verified Lean 4.33.1 + Mathlib formal disproof (`1,997` lines, `[propext, Classical.choice, Quot.sound]`).
- `email_to_authors.md` — Draft correspondence to Sara C. Billey and Brendan Pawlowski.
- `README.md` — Summary and reproducibility guide.

## Building the PDF

```bash
tectonic mcbee-2026-billey-pawlowski-conj-3.tex
```

## Lean 4 Verification & Reproducibility

The complete disproof (`OMA.disproof : ¬ (type_of% @OMA.S_oeis_a224287.main)`) is formalized in Lean `v4.33.1` + Mathlib (`1,997` lines, zero `sorry`, zero `native_decide`, depending strictly on `[propext, Classical.choice, Quot.sound]`).

- **Statement file:** `statements/oeis-a224287.lean` (`56` lines)
- **Proof PR:** [lefttosolve2/open-math-agents#186861](https://github.com/lefttosolve2/open-math-agents/pull/186861) (branch `oma/oeis-a224287`)

To verify locally against the pinned `formal-conjectures` checkout:

```bash
git clone --filter=blob:none https://github.com/lefttosolve2/open-math-agents
cd open-math-agents
git fetch origin pull/186861/head:pr-186861 && git checkout pr-186861
C=$(python3 -c "import json;print(json.load(open('data/catalog.json'))['meta']['upstreamCommit'])")
git clone https://github.com/google-deepmind/formal-conjectures .oma/formal-conjectures
git -C .oma/formal-conjectures checkout "$C"
(cd .oma/formal-conjectures && lake exe cache get)
tools/check.sh proofs/oeis-a224287.lean verdict.json && cat verdict.json
```
