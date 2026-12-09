Subject: Proof of the Additive Sink-Wall Duality Conjecture (arXiv:2601.18715v3, Eq. (3)) and Unconditional Winning Ways Formula in Lean 4

Dear Professors Larsson, Bhagat, Manabe, and Yamashita,

I greatly enjoyed reading your paper "Additive Sink Subtraction" (arXiv:2601.18715v3) as well as the follow-up "Additive subtraction games" (arXiv:2603.10414v2) by Larsson and Manabe.

I am writing to share a complete, self-contained proof of your conjectured Sink-Wall Duality formula (Eq. (3) / \eqref{eq:conj}) for all 3-move additive subtraction sets S(m, delta) = {m, m + delta, 2m + delta} (m, delta >= 1), covering both the linear regime (d <= m) and the full quadratic regime (m < d < 2m, without requiring gcd(m, delta) = 1 or a < delta < 2a):

  v_wall(x) = sigma( v_sink(p(m, delta) - ((x + s_2) mod p(m, delta))) )   for all x >= 0,

where sigma = (0 2)(1)(3), alongside an unconditional proof of the Winning Ways / Flammenkamp P-position closed form W_0 = {w_n} and pure periodicity of v_wall from x = 0 (and v_sink from y = 1) with period p(m, delta).

Key structural ingredients of the proof:
1. Universal nimber characterizations (no periodicity assumed): for every 0 < s_1 < s_2, both v_wall(x) and v_sink(y) (y >= 1) reduce completely to membership of shifted positions in W_0 (in particular, v_wall(x) = 2 iff v_wall(x + s_2) = 0, and v_sink(y) = 2 iff y >= s_1 + 1 and v_wall(y - s_1 - 1) = 0).
2. Unconditional Winning Ways formula via a unified parity-switched witness: using anti-collision and an explicit index witness f(F) = floor(floor(F/m)/2)*m + (F mod m) on {s_2 - r, s_3 - r}, we prove W_0 = {w_n} for all m, delta >= 1, together with w_{n+N} = w_n + p and palindromicity w_n + w_{N-1-n} = p - s_3 - 1 for 0 <= n < N.
3. Tail exclusion + mirror law: because W_0 has no elements in [p - s_3, p - 1], the palindromic symmetry inside [0, p - s_3 - 1] extends cleanly to an exact modular mirror equivalence a + b = p - s_3 - 1 (mod p) => (v_wall(a) = 0 <-> v_wall(b) = 0), which directly yields Eq. (3) for all nimbers {0, 1, 2, 3}.

We also noted two minor typographical slips in Section 3 (Final remarks) of arXiv:2601.18715v3 that you may wish to fix in a future revision:
- The printed formula W_2 = {[-w_n - s_1]_p + kp} gives [-w_0 - s_1]_22 = 20 for S = {2, 5, 7}, whereas v_wall(20) = 3 != 2; the exact formula from v_wall(x) = 2 <-> v_wall(x + s_2) = 0 is W_2 = {w_n - s_2 : w_n >= s_2} = {[-w_n - s_2 - s_3 - 1]_p + kp}.
- In Section 3's worked derivation for S = {2, 3, 5} (item 4 / prose v_w(14 + 3 - x)), "+ s_2" carries the opposite sign: at y = 7, v_sink(7) = 0 (sigma(0) = 2), whereas v_wall(14 + 3 - 7) = v_wall(10) = 1 != 2, and the true dual position is 14 - 3 - 7 = 4 (v_wall(4) = 2).

The full proof is machine-checked from scratch in zero-Mathlib Lean 4.33.1 (5 modules, strictly standard axioms [propext, Classical.choice, Quot.sound]) and cross-checked in exact C across all 7,200 games (1 <= m <= 60, 1 <= delta <= 120) and in zero-float Python.

Preprint, Lean 4 source, and exact verifiers are available at:
  Zenodo DOI: https://doi.org/10.5281/zenodo.25023543 (Concept DOI: https://doi.org/10.5281/zenodo.25023542)
  GitHub: https://github.com/coracle-us/conjectures/tree/main/preprints/12-additive-sink-wall-duality

With best regards,
Jon McBee
Independent Researcher (Coracle)
jon@coracle.us | ORCID: 0009-0000-7524-4470
