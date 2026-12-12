import PhysicalCones

/-! # Matrix representatives for all signed moments and circuit forms -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations
open scoped ComplexConjugate ComplexOrder
namespace WBBoundary.Physical

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {r : ℕ} {C : ℝ}

def moment (β : Type*) [DecidableEq β] (i j : α) : Operator α β :=
  ∑ σ ∈ fiber i j, sgn σ • P β σ

def squareOp (β : Type*) [DecidableEq β] (U : Finset α) (v : α → ℂ) : Operator α β :=
  ∑ i ∈ U, ∑ j ∈ U, (conj (v i) * v j) • moment β i j

def Rop (α β : Type*) [Fintype α] [DecidableEq α] [DecidableEq β] : Operator α β :=
  ∑ i, moment β i i

def Kop (β : Type*) [DecidableEq β] (c : Circuits α r C) : Operator α β :=
  squareOp β univ (fun _ => 1) +
    ∑ U ∈ powersetCard (r+1) (univ : Finset α), squareOp β U (c.coeff U)

def Wop (β : Type*) [DecidableEq β] (c : Circuits α r C) (b s : ℝ) : Operator α β :=
  b • Kop β c - (2*s) • Rop α β + (s^2) • (1:Operator α β)

theorem moment_read (X : Operator α β) (i j : α) :
    trace (X * moment β i j) = Y X i j := by
  simp only [moment,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,
    sum_fiber]
  rfl

theorem square_read (X : Operator α β) (U : Finset α) (v : α → ℂ) :
    trace (X * squareOp β U v) = sumForm U v (Y X) := by
  simp only [squareOp,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,
    moment_read,mul_assoc]
  rfl

theorem Rop_read (X : Operator α β) : trace (X * Rop α β) = (Y X).trace := by
  rw [Rop,Matrix.mul_sum,trace_sum]
  exact sum_congr rfl (fun _ _ => moment_read _ _ _)

theorem Kop_read (X : Operator α β) (c : Circuits α r C) :
    trace (X * Kop β c) = residual c (Y X) := by
  simp only [Kop,mul_add,Matrix.mul_sum,trace_add,trace_sum,square_read,
    residual,LinearMap.sum_apply,LinearMap.add_apply]

theorem Wop_read (X : Operator α β) (c : Circuits α r C) (b s : ℝ) :
    (trace (X * Wop β c b s)).re = (observables β c).W b s X := by
  simp only [Wop,mul_add,mul_sub,Matrix.mul_smul,trace_add,trace_sub,trace_smul,mul_one,
    Rop_read,Kop_read,Complex.add_re,Complex.sub_re,Complex.smul_re,smul_eq_mul,
    Readings.W_apply,mass_apply,R_apply,K_apply]

omit [Fintype β] in
theorem moment_star (i j : α) : (moment β i j)ᴴ = moment β j i := by
  rw [moment,moment,Matrix.conjTranspose_sum]
  refine Finset.sum_bij' (fun σ _ => σ⁻¹) (fun σ _ => σ⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [mem_fiber,← mem_fiber.mp hσ]; simp
  · intro σ hσ
    rw [mem_fiber,← mem_fiber.mp hσ]; simp
  · intro σ _; simp
  · intro σ _; simp
  intro σ _
  rw [Matrix.conjTranspose_smul,Complex.star_def,sgn_conj,P_star,sgn_inv]

omit [Fintype β] in
theorem square_star (U : Finset α) (v : α → ℂ) : (squareOp β U v)ᴴ = squareOp β U v := by
  simp only [squareOp,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Complex.star_def,map_mul,starRingEnd_self_apply,moment_star]
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [mul_comm]))

omit [Fintype β] in
theorem Wop_hermitian (c : Circuits α r C) (b s : ℝ) : (Wop β c b s).IsHermitian := by
  change (Wop β c b s)ᴴ = _
  simp only [Wop,Rop,Kop,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,star_trivial,square_star,
    moment_star,Matrix.conjTranspose_one]

theorem moment_commute (U : Mat β) (i j : α) :
    Commute (collective α U) (moment β i j) := by
  unfold moment
  exact Commute.sum_right _ _ _ (fun σ _ => (collective_commute U σ).smul_right _)

theorem square_commute (U : Mat β) (S : Finset α) (v : α → ℂ) :
    Commute (collective α U) (squareOp β S v) := by
  unfold squareOp
  exact Commute.sum_right _ _ _ (fun i _ => Commute.sum_right _ _ _
    (fun j _ => (moment_commute U i j).smul_right _))

theorem Wop_werner (c : Circuits α r C) (b s : ℝ) : Werner (Wop β c b s) := by
  apply werner_of_commute
  intro U
  have hr : Commute (collective α U) (Rop α β) :=
    Commute.sum_right _ _ _ (fun i _ => moment_commute U i i)
  have hk : Commute (collective α U) (Kop β c) :=
    (square_commute U _ _).add_right
      (Commute.sum_right _ _ _ (fun S _ => square_commute U S (c.coeff S)))
  exact ((hk.smul_right b).sub_right (hr.smul_right (2*s))).add_right
    ((Commute.one_right _).smul_right (s^2))

end WBBoundary.Physical
