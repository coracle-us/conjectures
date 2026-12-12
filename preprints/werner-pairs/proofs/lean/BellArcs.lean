import BellEvaluation

/-! # Spectator words indexed by the disjoint union of the two arcs -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

abbrev Arcs (g h : ℕ) := Fin g ⊕ Fin h
abbrev Labels (g h : ℕ) := Arcs g h → Fin 3

variable {g h : ℕ}

theorem join_sum {E : Type} [AddCommMonoid E] (f : Word g → Word h → E) :
    (∑ w : Labels g h, f (w ∘ Sum.inl) (w ∘ Sum.inr)) = ∑ a, ∑ b, f a b := by
  let e := Equiv.sumArrowEquivProdArrow (Fin g) (Fin h) (Fin 3)
  rw [← e.symm.sum_comp (fun w => f (w ∘ Sum.inl) (w ∘ Sum.inr)), Fintype.sum_prod_type]
  rfl

theorem join_weighted {E : Type} [AddCommMonoid E] [Module ℝ E]
    (f : Word g → Word h → E) (v : Arcs g h → Vec) :
    (∑ w : Labels g h, (∏ i, v i (w i)) • f (w ∘ Sum.inl) (w ∘ Sum.inr)) =
      ∑ a, ∑ b, (monomial (v ∘ Sum.inl) a * monomial (v ∘ Sum.inr) b) • f a b := by
  simp only [Fintype.prod_sum_type]
  exact join_sum (fun a b =>
    (monomial (v ∘ Sum.inl) a * monomial (v ∘ Sum.inr) b) • f a b)

theorem B_eval (ε : ℝ) (v : Arcs g h → Vec) :
    (∑ w : Labels g h, (∏ i, v i (w i)) • arcBlock ε (w ∘ Sum.inl) (w ∘ Sum.inr)) =
      ε • B (arcCoord (v ∘ Sum.inl)) (arcCoord (v ∘ Sum.inr)) := by
  rw [join_weighted (arcBlock ε),← B_eval_pair]
  simp only [arcBlock,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [smul_comm]

theorem Y_eval (ε x y : ℝ) (v : Arcs g h → Vec) :
    (∑ w : Labels g h, (∏ i, v i (w i)) • arcWitness ε x y (w ∘ Sum.inl) (w ∘ Sum.inr)) =
      R x y * (ε • C (arcCoord (v ∘ Sum.inl)) (arcCoord (v ∘ Sum.inr))) * R x y := by
  rw [join_weighted (arcWitness ε x y),← C_eval_pair]
  simp only [arcWitness,arcTest,Finset.smul_sum,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [smul_comm]

theorem primal_sum (g h : ℕ) {ε z : ℝ} (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) :
    (∑ w : Labels g h, arcCandidate ε z (w ∘ Sum.inl) (w ∘ Sum.inr)) =
      R (arcA g h + 2*arcC g h*z) (arcD g h + 2*arcC g h/(3*z)) := by
  rw [join_sum (arcCandidate ε z),arc_total g h hε hz]

theorem dual_sum (g h : ℕ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (x y : ℝ) :
    (∑ w : Labels g h, (arcBlock ε (w ∘ Sum.inl) (w ∘ Sum.inr) *
        arcWitness ε x y (w ∘ Sum.inl) (w ∘ Sum.inr)).trace) =
      ((arcA g h*x^2 + 4*arcC g h*x*y + 3*arcD g h*y^2:ℝ):ℂ) := by
  rw [join_sum (fun (a : Word g) (b : Word h) => (arcBlock ε a b *
    arcWitness ε x y a b).trace),arc_total_dual g h hε]

end Bell

#print axioms Bell.join_sum
#print axioms Bell.join_weighted
#print axioms Bell.B_eval
#print axioms Bell.Y_eval
#print axioms Bell.primal_sum
#print axioms Bell.dual_sum
