import BellCoefficients
import BellAbsolute

/-! # Primal and dual certificates for every pair of arc lengths -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

/-- The singleton coefficients have squared mass and absolute mass equal to
the exact support count. The same tensor is a contraction on unit directions. -/
theorem singleton_certificates (n : ℕ) :
    (∀ w : Word n, (s w:ℂ) = (pauliProduct w).trace / (2*eta n)) ∧
    (∑ w : Word n, (s w)^2) = (N n:ℝ) ∧
    (∑ w : Word n, |s w|) = (N n:ℝ) ∧
    (∀ v : Fin n → Vec, (∀ i, ∑ a, (v i a)^2 = 1) →
      |∑ w : Word n, (∏ i, v i (w i)) * s w| ≤ 1) :=
  ⟨s_trace,s_sum_sq n,s_sum_abs n,s_bound⟩

/-- The candidate matrices and dual arrays in the ordinary Pauli phase
convention. The equalities hold for arbitrary arc lengths, including zero. -/
theorem pair_certificates (g h : ℕ) {z x y : ℝ} (hz : 0 < z) (hxy : x^2 + 3*y^2 = 1) :
    let e := epsilon (g+h)
    let T := fun w : Labels g h => arcBlock e (w ∘ Sum.inl) (w ∘ Sum.inr)
    let L := fun w : Labels g h => arcCandidate e z (w ∘ Sum.inl) (w ∘ Sum.inr)
    let Yw := fun w : Labels g h => arcWitness e x y (w ∘ Sum.inl) (w ∘ Sum.inr)
    let G := R x y ^ 2
    (∀ w, (L w + T w).PosSemidef ∧ (L w - T w).PosSemidef) ∧
    (∑ w, L w) = R (arcA g h + 2*arcC g h*z) (arcD g h + 2*arcC g h/(3*z)) ∧
    G.PosSemidef ∧ G.trace = 1 ∧
    (∀ v : Arcs g h → Vec, (∀ i, ∑ a, (v i a)^2 = 1) →
      (G + ∑ w, (∏ i, v i (w i)) • Yw w).PosSemidef ∧
      (G - ∑ w, (∏ i, v i (w i)) • Yw w).PosSemidef) ∧
    (∑ w, (T w * Yw w).trace) =
      ((arcA g h*x^2 + 4*arcC g h*x*y + 3*arcD g h*y^2:ℝ):ℂ) := by
  have he := epsilon_sign (g+h)
  exact ⟨fun _ => arc_positive he hz _ _,primal_sum g h he hz,
    R_sq_positive x y,R_sq_trace hxy,Y_bound he x y,dual_sum g h he x y⟩

end Bell

#print axioms Bell.singleton_certificates
#print axioms Bell.pair_certificates
