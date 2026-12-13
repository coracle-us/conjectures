# Prescribing the unit-circle zeros of a unimodular polynomial

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · December 13, 2026

[Manuscript](manuscript.pdf) · [LaTeX source](paper/main.tex) · [Exact arithmetic checks](verify/check.py)

**Unrefereed preprint.** Jon McBee directed the investigation. OpenAI Codex contributed extensively to the mathematical research, proof checks and writing. The manuscript is primarily AI-generated and has not undergone human verification or peer review.

## Which zeros can be prescribed?

Choose $m\ge 1$ points on the unit circle, allowing repetitions. Theorem 1 shows that for every integer $n\ge 2^{30}m^2$ there is a polynomial of degree $n-1$ whose $n$ coefficients all have modulus one and whose zeros on the circle are exactly those points with their prescribed multiplicities. There is no minimum spacing requirement. The quadratic order in $m$ is necessary in the worst case even if the points are distinct and additional zeros are allowed.

The proof first obtains a regular solution of the divisibility equations. On each regular patch, solutions with no additional unit-circle zeros form a relatively open dense set of full relative measure. Singular solutions can occur elsewhere. Theorem 2 gives sufficient conditions for the kernel of an orthogonal projector to meet the unit torus regularly. The paper also gives a lower bound for the size of an inclusion-maximal family of orthogonal unimodular rows.

The length bound is sufficient. The argument gives neither an optimal constant nor a running time for finding the coefficients. The row estimate shared with the companion manuscript *Sharp leverage bounds for sparse Fourier sums* is proved here. The comparison with [Newman and Giroux](https://doi.org/10.1007/978-94-009-0665-5_7) is limited to the chapter abstract.

## Check the constants

From this directory, run the following command with Python 3.9 or later. The script uses the standard library and takes no input files.

~~~sh
python3 -I -B -W error verify/check.py
~~~

The script checks the rational bounds in the phase, concentration and row estimates. At the stated length the resulting upper bound on the failure probability is

$$
\frac{447543437424609375}{504403158265495552}<1.
$$

The final line should read PASS. These checks cover the numerical comparisons. The existence, regularity, zero-avoidance and lower-bound arguments are written proofs.
