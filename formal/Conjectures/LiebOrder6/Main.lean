import Conjectures.LiebOrder6.Order6Complete

/-!
# Lieb's Permanental Dominance Conjecture — Complete Order-6 Subgroup Resolution

**Main Theorem (`lieb_order6_all_subgroups`):**
For EVERY subgroup `H : Subgroup (Equiv.Perm (Fin 6))` (all 56 conjugacy classes, 1,455 subgroups,
317 irreducible characters), EVERY finite-dimensional irreducible complex representation
`ρ : Representation ℂ H V`, and EVERY `6 × 6` Hermitian positive semidefinite complex matrix
`A : Matrix (Fin 6) (Fin 6) ℂ`:
1. The normalized immanant `d_chi_H H ρ.character A` is real (`im = 0`), and
2. `(d_chi_H H ρ.character A).re ≤ A.permanent.re`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators Classical
open Matrix Equiv LiebOrder5

namespace LiebOrder6

/-- **Lieb's Permanental Dominance Conjecture for All Subgroups of `S_6` (Unconditional):**
For every subgroup `H ≤ S_6`, every finite-dimensional irreducible complex representation `ρ`
of `H`, and every `6 × 6` complex Hermitian positive semidefinite matrix `A`, the normalized
generalized matrix function `d_chi_H H ρ.character A` is real and bounded above by `A.permanent`. -/
theorem lieb_order6_all_subgroups
    (H : Subgroup (Equiv.Perm (Fin 6)))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).im = 0 ∧ (d_chi_H H ρ.character A).re ≤ A.permanent.re :=
  ⟨d_chi_H_im_eq_zero ρ hA.isHermitian, order6_all_subgroups H ρ hA⟩

#print axioms lieb_order6_all_subgroups

end LiebOrder6
