import Conjectures.LiebOrder5.Main
import Conjectures.CholletOrder10.Main
import Conjectures.VWC.Main
import Conjectures.GeometricLatticeHPoly.Main
import Conjectures.LiebOrder6.Main
import Conjectures.GyiresConjecture20.Main
import Conjectures.LiebOrder7.Main
import Conjectures.MincProblem8.Main
import Conjectures.MincProblem14.Main
import Conjectures.MincProblem14.BirkhoffSublevels

/-!
# Unified Lean 4 + Mathlib Entrypoint — Conjecture Papers

Imports the complete, zero-`sorry`, zero-`native_decide`, adversarially audited Lean 4.33.1 +
Mathlib formalizations in `coracle-us/conjectures`:

1. `Conjectures.LiebOrder5.Main` — Lieb's General Subgroup Permanental Dominance Conjecture
   for all 156 subgroups (19 conjugacy classes, 78 irreducible characters) of `S_5`.
2. `Conjectures.CholletOrder10.Main` — Chollet's Permanent Conjecture through order `n = 10`
   (real and complex Hermitian PSD, 480/480 real-interval Bernstein certificates + analytic bridge).
3. `Conjectures.VWC.Main` — Levit–Mandrescu VWC independence polynomial disproofs (`α = 694, 704,
   1721, 1973, 2037, 7602`), full Favaron & Universal VWC equivalences, Ferrers Lemma 4.1, and
   unconditional strict `L`-modality for all `L ≥ 1`.
4. `Conjectures.GeometricLatticeHPoly.Main` — Disproof of geometric-lattice order-complex
   `h`-polynomial unimodality for every rank `r ≥ 10`, exact rank-10 prime-power window
   `{27, ..., 73}`, low-rank barriers (`r ≤ 6` / `r ≤ 8`), rank-4 strict log-concavity, and
   Whittle `q`-lift multiplicativity.
5. `Conjectures.LiebOrder6.Main` — Lieb's General Subgroup Permanental Dominance Conjecture
   for all 1,455 subgroups (56 conjugacy classes, 317 irreducible characters) of `S_6`.
6. `Conjectures.GyiresConjecture20.Main` — Gyires's Permanent Ratio Conjecture (Minc Conjecture 20)
   and stronger single-term inequality for `n ≤ 4` (complete on `Ω_4` with equality iff `A = J_4`),
   all-`n` explicit Frobenius / Schatten-1 / low-rank neighborhoods, uniform-plus-identity family,
   and truncated Gaussian mother inequality.
7. `Conjectures.LiebOrder7.Main` — Lieb's General Subgroup Permanental Dominance Conjecture
   for all 11,300 subgroups (96 conjugacy classes, 679 irreducible characters) of `S_7`.
8. `Conjectures.MincProblem8.Main` — Minc's Problem 8 (strict monotonicity of
   `per((1 - θ) J_4 + θ A)` for `A ∈ Ω_4 \ {J_4}` and exact `72`-pair 4-cycle right-endpoint
   equality locus), verified via Bernstein–Walsh–Hadamard reduction and a 96-shard Q20 outer tree.
9. `Conjectures.MincProblem14.Main` & `BirkhoffSublevels` — Minc's Problem 14 on Brualdi's
   cohesive matrix family `C_n = J_n - I_n + E_{11}` for all `n ≥ 4`: exact `S_{n-1}` stationary
   point `X*(n)`, all-`n` London KKT and 5-irrep Hessian spectral gap, `C_6`/`C_7` symmetric
   certificates, single-sphere reduction, and connected permanent sublevels.
-/
