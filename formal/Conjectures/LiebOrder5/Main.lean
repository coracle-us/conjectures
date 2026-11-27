import Conjectures.LiebOrder5.Order5Complete

/-!
# Lieb's Permanental Dominance Conjecture — Complete Order-5 Subgroup Resolution

**Main Theorem (`lieb_order5_all_subgroups`):**
For EVERY subgroup `H : Subgroup (Equiv.Perm (Fin 5))`, EVERY finite-dimensional irreducible
complex representation `ρ : Representation ℂ H V`, and EVERY `5 × 5` Hermitian positive
semidefinite complex matrix `A : Matrix (Fin 5) (Fin 5) ℂ`:
1. The normalized immanant `d_chi_H H ρ.character A` is real (`im = 0`), and
2. `(d_chi_H H ρ.character A).re ≤ A.permanent.re`.

Zero `sorry`, zero `native_decide`, zero external axioms.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators Classical
open Matrix Equiv

namespace LiebOrder5

/-- **Lieb's Permanental Dominance Conjecture for All Subgroups of `S_5` (Unconditional):**
For every subgroup `H ≤ S_5`, every finite-dimensional irreducible complex representation `ρ`
of `H`, and every `5 × 5` complex Hermitian positive semidefinite matrix `A`, the normalized
generalized matrix function `d_chi_H H ρ.character A` is real and bounded above by `A.permanent`. -/
theorem lieb_order5_all_subgroups
    (H : Subgroup (Equiv.Perm (Fin 5)))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).im = 0 ∧ (d_chi_H H ρ.character A).re ≤ A.permanent.re :=
  ⟨d_chi_H_im_eq_zero ρ hA.isHermitian, order5_all_subgroups H ρ hA⟩

#print axioms lieb_order5_all_subgroups

end LiebOrder5
