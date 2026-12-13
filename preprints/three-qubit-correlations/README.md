# Two correlation matrices decide separability in a three-qubit family

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · December 13, 2026

[Manuscript](manuscript.pdf) · [TeX](paper/main.tex) · [Rational calculator](proofs/verify/klein.py) · [Independent checks](proofs/independent/check.py)

**Unrefereed preprint.** OpenAI Codex contributed extensively to the mathematical arguments, computations and writing. This preprint is primarily AI-generated and has not undergone human review.

## A separability test

In the Pauli frames of the paper, let $P=(XXI,ZIX,IZZ,ZXZ,XZX)$ and $x=(A,B,C,U,V)$. The state $(I+x\cdot P)/8$ is physical for $\|x\|\le 1$. It is fully separable precisely when

$$\|x\|^2+2|UV-ABC|\le 1.$$

The test is equivalent to positivity of the two three-by-three correlation matrices in Theorem 1. For every separable state in this family, its minimum number of pure product terms equals its rank. The size-six lower bound concerns a single Hermitian pencil in the five original variables without auxiliary variables.

The local noise result treats the three independent depolarizing channels on states associated with three-qubit unextendible product bases. With local retentions $(3/4,1,1)$ the Shifts state scores $61/64$ and becomes fully separable. Another member scores $45/44$ and remains entangled. The cutoff is one.

[Qian and Zhang, section 4](https://arxiv.org/abs/2611.24473v1) give the orbit image and global white-noise threshold for these states. Their section 6, item 2 asks about local depolarization. The paper addresses the individual and optimized thresholds within this class. The global robustness statement is restricted to the five-dimensional ball.

## Reproduce the checks

From this folder use Python 3.11 or later without optimization. Only the standard library is needed.

```sh
set -e
python3 -B -W error proofs/verify/klein.py > observed.json
diff -u proofs/certs/klein.json observed.json
python3 -B -W error proofs/verify/klein.py --state 1/8 1/4 -1/5 1/6 1/9 > chord.json
diff -u proofs/certs/klein_chord.json chord.json
python3 -B -W error proofs/verify/klein.py --retention 3/4 1 1 --sines 1/2 2/11 2/11 > profile.json
diff -u proofs/certs/klein_profile.json profile.json
python3 -B -W error proofs/independent/check.py > independent.txt
diff -u proofs/certs/independent.txt independent.txt
```

The state command returns the determinants, physical status, rank where applicable, and an orbit recipe when separable. In the chord data a pair $[a,b]$ represents $a+b\sqrt D$ for the given radicand. The two roots in the indicated direction give the endpoints used in Lemma 3.1. The option `--sines` takes **squared** sines of the three angles.

The primary tests use 16,807 lattice points and 21,952 noise and angle combinations. The separate checker evaluates Pauli and polynomial identities, 19,932 scaled lattice cases, a 252-column rank certificate and 64,000 channel comparisons. The independent program was developed against an earlier version. Its input hash now identifies this release, and its mathematical tests are unchanged. The universal conclusions rest on the written proofs. There is no Lean formalization.

The supplied PDF was built with Tectonic. To compile the manuscript separately, run `pdflatex -no-shell-escape -halt-on-error main.tex` twice from the `paper` directory.
