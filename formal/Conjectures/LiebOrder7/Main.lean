import Conjectures.LiebOrder7.Order7Complete

/-!
# Lieb's Permanental Dominance Conjecture — Complete Order-7 Subgroup Resolution

**Main Theorem (`lieb_order7_all_subgroups`):**
For EVERY subgroup `H : Subgroup (Equiv.Perm (Fin 7))` (all 96 conjugacy classes, 11,300 subgroups,
679 irreducible characters), EVERY finite-dimensional irreducible complex representation
`ρ : Representation ℂ H V`, and EVERY `7 × 7` Hermitian positive semidefinite complex matrix
`A : Matrix (Fin 7) (Fin 7) ℂ`:
1. The normalized immanant `d_chi_H H ρ.character A` is real (`im = 0`), and
2. `(d_chi_H H ρ.character A).re ≤ A.permanent.re`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators Classical
open Matrix Equiv LiebOrder5

namespace LiebOrder7

/-- **Lieb's Permanental Dominance Conjecture for All Subgroups of `S_7` (Unconditional):**
For every subgroup `H ≤ S_7`, every finite-dimensional irreducible complex representation `ρ`
of `H`, and every `7 × 7` complex Hermitian positive semidefinite matrix `A`, the normalized
generalized matrix function `d_chi_H H ρ.character A` is real and bounded above by `A.permanent`. -/
theorem lieb_order7_all_subgroups
    (H : Subgroup (Equiv.Perm (Fin 7)))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).im = 0 ∧ (d_chi_H H ρ.character A).re ≤ A.permanent.re :=
  ⟨d_chi_H_im_eq_zero ρ hA.isHermitian, order7_all_subgroups H ρ hA⟩

#print axioms lieb_order7_all_subgroups

end LiebOrder7

namespace Conjectures.LiebOrder7

/-- Alias under `Conjectures.LiebOrder7.lieb_order7_all_subgroups` matching the
module path `Conjectures.LiebOrder7.Main`. -/
theorem lieb_order7_all_subgroups
    (H : Subgroup (Equiv.Perm (Fin 7)))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).im = 0 ∧ (d_chi_H H ρ.character A).re ≤ A.permanent.re :=
  _root_.LiebOrder7.lieb_order7_all_subgroups H ρ hA

#print axioms lieb_order7_all_subgroups

end Conjectures.LiebOrder7
