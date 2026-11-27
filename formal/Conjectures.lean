import Conjectures.LiebOrder5.Main
import Conjectures.CholletOrder10.Main
import Conjectures.VWC.Main
import Conjectures.GeometricLatticeHPoly.Main

/-!
# Unified Lean 4 + Mathlib Entrypoint — All Four Conjecture Papers

Imports the complete, zero-`sorry`, zero-`native_decide`, adversarially audited Lean 4.33.1 +
Mathlib formalizations of all four papers in `coracle-us/conjectures`:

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
-/
