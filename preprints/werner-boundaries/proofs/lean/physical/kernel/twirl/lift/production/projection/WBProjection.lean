import UpperMass

/-! # Bounded-cost orthogonal correction of an exact realization -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Projection
variable {ι β J : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] [Nonempty β] {q i j : ι}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [FiniteDimensional ℂ J]
  {S : Finset ι} {π : Setoid ι} {f : ι → ι} {w : ι → J} {R : ℝ}

omit [Nonempty β] in
theorem pzero (π : Setoid ι) (hn : 2 ≤ Fintype.card ι)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) : Makes β {π} (Pzero ι) := by
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  let z : ι → ℂ := fun _ => 0
  have hi : IndependentOn z ∅ := by
    apply Fintype.linearIndependent_iff.mpr
    intro _ _ i
    exact False.elim (notMem_empty _ i.property)
  have hz : ∑ i, z i = 0 := by simp [z]
  obtain ⟨_,h⟩ := discrete_upper π hn hd hz (empty_subset (without q)) hi
  obtain ⟨X,hx,hy,_⟩ := h 1 ⟨zero_lt_one,le_rfl⟩
  have he : gramOf z = 0 := by ext i j; simp [gramOf,z]
  exact ⟨X,hx,by simpa [he] using hy⟩

omit [Nonempty β] in
theorem from_exact (hn : 2 ≤ Fintype.card ι) (hd : Fintype.card ι - 1 ≤ Fintype.card β)
    {G : Mat ι} (hg : Makes β {π} G) : ∃ M, Produces β {π} G (Pzero ι) 0 M := by
  obtain ⟨X,hX,hx⟩ := hg
  obtain ⟨Z,hZ,hz⟩ := pzero π hn hd
  refine ⟨X.trace.re + Z.trace.re,fun ε he => ?_⟩
  refine ⟨_,(tested β {π}).add_mem hX (PointedCone.smul_mem _ he.1.le hZ),?_,?_⟩
  · rw [Y_add,Y_real,hx,hz]
  rw [pow_zero,one_mul,trace_add,trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (nonnegative hZ) he.2)

end WBBoundary.Projection
#print axioms WBBoundary.Projection.partition_exact
#print axioms WBBoundary.Projection.partition_upper
#print axioms WBBoundary.Projection.discrete_upper
#print axioms WBBoundary.Projection.from_exact
#print axioms WBBoundary.Projection.sample_power
#print axioms WBBoundary.Projection.volume_bound
#print axioms WBBoundary.Projection.mixed_upper
