import PartialTrace

/-! # Collective unitaries and partial trace -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit WBBoundary.Attainment
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Marginals
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {S : Finset ι}
  {A : Matrix β α ℂ} {X : Operator ι β}


omit [Fintype β] [DecidableEq β] [Nonempty β] in
theorem glue_tensor (U : Mat β) (u v : Word ↥S β) (z t : Word (Outside S) β) :
    collective ι U (glue S u z) (glue S v t) =
      collective ↥S U u v * collective (Outside S) U z t := by
  simp only [collective,Matrix.of_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [glue_left,glue_right]
  congr!

omit [DecidableEq β] [Nonempty β] in
theorem conjugate_entry (C X : Operator ι β) (u v : Word ι β) :
    (C * X * Cᴴ) u v = ∑ i, ∑ j, C u j * X j i * star (C v i) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]

omit [DecidableEq β] [Nonempty β] in
theorem glue_entry (U : Mat β) (X : Operator ι β) (u v : Word ↥S β) (b : Word (Outside S) β) :
    (collective ι U * X * (collective ι U)ᴴ) (glue S u b) (glue S v b) =
    ∑ i, ∑ z, ∑ j, ∑ t,
      (collective ↥S U u j * collective (Outside S) U b t) *
        X (glue S j t) (glue S i z) *
        star (collective ↥S U v i * collective (Outside S) U b z) := by
  rw [conjugate_entry,sum_split S]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro z _
  rw [sum_split S]
  simp only [glue_tensor]

omit [Nonempty β] in
theorem orthogonal_contraction (U : Mat β) (hu : U * Uᴴ = 1)
    (z t : Word ι β) (x y a : ℂ) :
    (∑ b, x * collective ι U b t * a * star (y * collective ι U b z)) =
      if t = z then x * a * star y else 0 := by
  have H : (collective ι U)ᴴ * collective ι U = 1 := by
    rw [collective_star,collective_mul,mul_eq_one_comm.mp hu,collective_one]
  calc
    _ = (x * a * star y) * ((collective ι U)ᴴ * collective ι U) z t := by
      rw [Matrix.mul_apply,Finset.mul_sum]
      apply sum_congr rfl
      intro b _
      rw [Matrix.conjTranspose_apply,star_mul]
      ring
    _ = _ := by simp [H, Matrix.one_apply,mul_ite,eq_comm]

omit [Nonempty β] in
theorem marginal_rotate (S : Finset ι) (U : Mat β) (hu : U * Uᴴ = 1) (X : Operator ι β) :
    marginal S (collective ι U * X * (collective ι U)ᴴ) =
      collective ↥S U * marginal S X * (collective ↥S U)ᴴ := by
  ext u v
  rw [marginal_entry,conjugate_entry]
  simp only [glue_entry]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [marginal_entry, Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp only [orthogonal_contraction U hu,Finset.sum_ite_eq',mem_univ,if_true]

omit [Nonempty β] in
theorem marginal_werner (S : Finset ι) (hx : Werner X) : Werner (marginal S X) := by
  intro U hu
  rw [← marginal_rotate S U hu,hx U hu]

theorem marginal_base (S : Finset ι) (ha : Aᴴ * A = 1) :
    marginal S (base ι A) = base ↥S A := by
  apply invariant_eq (marginal_werner S (base_werner A)) (base_werner A)
  funext σ
  rw [marginal_read,base,base,lift_read ha,lift_read ha,← marginal_read,marginal_white]

end WBBoundary.Marginals
