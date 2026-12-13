# The probability of local filtering from PPT Bose extensions

[Preprint](manuscript.pdf) · [LaTeX](paper/main.tex) · [Primary checks](verify/filtering.py) · [Additional checks](verify/check.py)

## The problem

A test for separability uses a state on the tensor product of local symmetric powers. It requires positivity under partial transposition on every subset of individual registers. Each site keeps one register. How often can a product of local success operations prepare a prescribed target exactly? What does deterministic preparation cost in classical communication?

For a fixed entangled bipartite target with both the state and its partial transpose positive definite, only Bob has repeated registers. With $k$ copies, the supremum of success probabilities is of order $k^{-2}$. Exact deterministic preparation requires $2\log_2 k+O(1)$ bits from Bob even with unlimited feedback from Alice. The cost is measured on the worst path in a finite public communication tree. The target dimensions are fixed while the input dimensions can vary.

The manuscript gives multipartite upper and lower bounds and tracks approach to certain excluded faces along a white-noise path. The multipartite bounds can differ on boundaries. The illustrated invariant family assumes the reflection theorem in an unpublished companion note. The five main theorems are independent of that example.

## Context and checks

See [Zeiss, Section VI](https://hexagonmath.org/2612.00375v1) for the question about explicit constructions and the earlier fixed-dimensional distance rates. See [Doherty, Parrilo and Spedalieri](https://arxiv.org/abs/quant-ph/0308032) for stochastic filtering.

Run the following from the package directory using Python 3 with its standard library.

~~~sh
python3 -I -B -W error verify/filtering.py
python3 -I -B -W error verify/check.py
~~~

The first script checks recurrences, matrix blocks, polynomial coefficients and finite examples. The second reconstructs four examples in local dimension four. It checks 36 partial transposes and 324 local splits up to 24 copies. The general statements rely on written proofs. The calculations are finite tests. No proof assistant verification is claimed.

To rebuild the paper, run the following from the package directory.

~~~sh
cd paper
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error main.tex
done
~~~

Jon McBee directed the work. OpenAI Codex contributed extensively to the mathematical research, verification and writing. This unrefereed preprint is primarily AI-generated. No human verification or peer review is claimed.
