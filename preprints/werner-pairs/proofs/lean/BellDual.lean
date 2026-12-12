import BellArcs

/-! # Feasibility of the dual gauge for all lists of unit directions -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

theorem P_positive : P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [P_adj,P_sq] at h

theorem Q_positive : Q.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self Q
  rwa [Q_adj,Q_sq] at h

theorem R_positive {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : (R x y).PosSemidef :=
  (P_positive.smul hx).add (Q_positive.smul hy)

theorem R_adj (x y : ℝ) : (R x y)ᴴ = R x y := by
  simp only [R,conjTranspose_add,conjTranspose_smul,star_trivial,P_adj,Q_adj]

theorem R_trace_formula (x y : ℝ) : (R x y).trace = ((x+3*y:ℝ):ℂ) := by
  rw [R,trace_add,trace_smul,trace_smul,P_trace,Q_trace,Complex.real_smul,Complex.real_smul]
  push_cast
  ring

theorem R_sq_positive (x y : ℝ) : (R x y ^ 2).PosSemidef := by
  rw [pow_two,R_sq]
  exact R_positive (sq_nonneg _) (sq_nonneg _)

theorem R_sq_trace {x y : ℝ} (h : x^2 + 3*y^2 = 1) : (R x y ^ 2).trace = 1 := by
  rw [pow_two,R_sq,R_trace_formula,h,Complex.ofReal_one]

theorem R_bound {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (x y : ℝ)
    {s t : Coord} (hs : UnitCoord s) (ht : UnitCoord t) :
    (R x y ^ 2 + R x y * (ε • C s t) * R x y).PosSemidef ∧
    (R x y ^ 2 - R x y * (ε • C s t) * R x y).PosSemidef := by
  have he : (1 + ε • C s t).PosSemidef ∧ (1 - ε • C s t).PosSemidef := by
    rcases hε with rfl|rfl
    · rw [one_smul]
      exact core hs ht
    · rw [neg_one_smul,sub_neg_eq_add,← sub_eq_add_neg]
      exact (core hs ht).symm
  have hp := he.1.conjTranspose_mul_mul_same (R x y)
  have hm := he.2.conjTranspose_mul_mul_same (R x y)
  rw [R_adj,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul] at hp
  rw [R_adj,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul] at hm
  rw [pow_two]
  exact ⟨hp,hm⟩

variable {g h : ℕ}

theorem arcBlock_adj (ε : ℝ) (v : Word g) (w : Word h) : (arcBlock ε v w)ᴴ = arcBlock ε v w := by
  rw [arcBlock,conjTranspose_smul,star_trivial,B_adj]

theorem arcWitness_adj (ε x y : ℝ) (v : Word g) (w : Word h) :
    (arcWitness ε x y v w)ᴴ = arcWitness ε x y v w := by
  rw [arcWitness,arcTest,conjTranspose_mul,conjTranspose_mul,R_adj,conjTranspose_smul,
    star_trivial,C_adj,Matrix.mul_assoc]

theorem Y_bound {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (x y : ℝ) (v : Arcs g h → Vec)
    (hv : ∀ i, ∑ a, (v i a)^2 = 1) :
    let Yv := ∑ w : Labels g h, (∏ i, v i (w i)) • arcWitness ε x y (w ∘ Sum.inl) (w ∘ Sum.inr)
    (R x y ^ 2 + Yv).PosSemidef ∧ (R x y ^ 2 - Yv).PosSemidef := by
  dsimp only
  rw [Y_eval]
  exact R_bound hε x y (arcCoord_unit (fun i => hv (Sum.inl i)))
    (arcCoord_unit (fun i => hv (Sum.inr i)))

end Bell

#print axioms Bell.P_positive
#print axioms Bell.Q_positive
#print axioms Bell.R_positive
#print axioms Bell.R_adj
#print axioms Bell.R_trace_formula
#print axioms Bell.R_sq_positive
#print axioms Bell.R_sq_trace
#print axioms Bell.R_bound
#print axioms Bell.arcBlock_adj
#print axioms Bell.arcWitness_adj
#print axioms Bell.Y_bound
