import RationalScalars

/-! # The single separating observable is rational as well -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit WBBoundary.Attainment WBBoundary.Marginals
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Rational
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {S : Finset ι}
  {A : Matrix β α ℂ} {X : Operator ι β}

variable {r : ℕ} {s : ℝ}

omit [Fintype β] [Nonempty β] in
theorem moment_rational (i j : ι) : Entries (moment β i j) := by
  exact Entries.sum (fun σ _ => Entries.cmul (Q.int _) (Entries.permutation σ))

omit [Fintype β] [Nonempty β] in
theorem square_rational (S : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ S, Q (f i)) :
    Entries (squareOp β S f) := by
  exact Entries.sum (fun i hi => Entries.sum (fun j hj =>
    Entries.cmul ((h i hi).conjugate.mul (h j hj)) (moment_rational i j)))

omit [Fintype β] [Nonempty β] in
theorem residual_rational (D : Data ι r) : Entries (Kop β D.circuits) := by
  apply Entries.add (square_rational univ _ (fun _ _ => Q.one))
  apply Entries.sum
  intro U hU
  exact square_rational U _ (fun i hi =>
    Q.integral (D.integer_circuits U (mem_powersetCard.mp hU).2 i hi))

omit [Fintype β] [Nonempty β] in
theorem witness_rational (D : Data ι r) (hs : Q s) : Entries (witness β D.circuits s) := by
  rw [witness,Wop]
  refine Entries.add (Entries.sub
    (Entries.smul (quadratic_rational _ _ (maximum_rational D)) (residual_rational D))
    (Entries.smul ?_ (Entries.sum (fun i _ => moment_rational i i))))
    (Entries.smul ?_ (Entries.one _))
  · push_cast
    exact Q.two.mul hs
  push_cast
  exact hs.pow 2

end WBBoundary.Rational
