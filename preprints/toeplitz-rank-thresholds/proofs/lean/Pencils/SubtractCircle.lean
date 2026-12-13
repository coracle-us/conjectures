import Pencils.SubtractRange

/-! A single phase vector in the range suffices when the one-rank-lower
Toeplitz theorem is available. -/
noncomputable section
namespace Pencils
open Matrix Finset
open scoped ComplexOrder ComplexConjugate

variable {ι : Type} [Fintype ι] {m : ι → ℕ}
  {T : Matrix (Grid m) (Grid m) ℂ} {n : ℕ}

def CircleInRange [DecidableEq ι] (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℂ) : Prop :=
  ∃ ζ : ι → ℂ, (∀ i, ‖ζ i‖ = 1) ∧ evalPhase m ζ ∈ M.mulVecLin.range

theorem evalPhase_ne (m : ι → ℕ) (ζ : ι → ℂ) : evalPhase m ζ ≠ 0 := by
  intro h
  have he := congrFun h (fun _ ↦ 0)
  simp [evalPhase] at he

theorem CircleTerms.prepend {ζ : ι → ℂ} {c : ℝ} (hz : ∀ i, ‖ζ i‖ = 1) (hc : 0 < c)
    (h : CircleTerms m (T - (c : ℂ) • Cayley.outer (evalPhase m ζ)) n) :
    CircleTerms m T (n+1) := by
  obtain ⟨a,η,ha,hη,he⟩ := h
  refine ⟨Fin.cons (α := fun _ ↦ ℝ) c a,Fin.cons (α := fun _ ↦ ι → ℂ) ζ η,?_,?_,?_⟩
  · simpa only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] using And.intro hc ha
  · simpa only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] using And.intro hz hη
  · intro x y
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← he,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Cayley.outer_apply]
    ring

variable [DecidableEq ι]

theorem CircleSum.in_range (h : CircleSum m T) (hr : T.rank ≠ 0) : CircleInRange m T := by
  obtain ⟨_,a,ζ,ha,hz,he⟩ := h
  obtain ⟨t,_,ht⟩ := Reduction.exists_in_range (f := fun t ↦ evalPhase m (ζ t)) ha he hr
  exact ⟨ζ t,hz t,ht⟩

theorem circle_atoms_of_zero (hr : T.rank = 0) : CircleAtoms m T := by
  change CircleTerms m T T.rank
  rw [hr,Reduction.zero_of_rank_zero hr]
  exact ⟨Fin.elim0,Fin.elim0,fun t ↦ t.elim0,fun t ↦ t.elim0,fun x y ↦ by simp⟩

theorem circle_atoms_of_range
    (hsmall : ∀ N : Matrix (Grid m) (Grid m) ℂ,
      N.PosSemidef → MatrixToeplitz m N → N.rank + 1 = T.rank → CircleAtoms m N)
    (hp : T.PosSemidef) (ht : MatrixToeplitz m T) (h : CircleInRange m T) : CircleAtoms m T := by
  obtain ⟨ζ,hz,hr⟩ := h
  obtain ⟨c,hc,hp',hr'⟩ := Reduction.subtract_rank hp (evalPhase_ne m ζ) hr
  let N := T - (c : ℂ) • Cayley.outer (evalPhase m ζ)
  change N.PosSemidef at hp'
  change N.rank + 1 = T.rank at hr'
  have ht' : MatrixToeplitz m N := by
    intro x y z w hs
    simp only [N,Matrix.sub_apply,Matrix.smul_apply,
      ht x y z w hs,Cayley.phase_toeplitz m hz x y z w hs]
  change CircleTerms m T T.rank
  rw [← hr']
  exact CircleTerms.prepend hz hc (hsmall N hp' ht' hr')

theorem circle_sum_iff_atoms
    (hsmall : ∀ N : Matrix (Grid m) (Grid m) ℂ,
      N.PosSemidef → MatrixToeplitz m N → N.rank + 1 = T.rank → CircleAtoms m N)
    (hp : T.PosSemidef) (ht : MatrixToeplitz m T) : CircleSum m T ↔ CircleAtoms m T := by
  refine ⟨fun h ↦ ?_,fun h ↦ ⟨T.rank,h⟩⟩
  by_cases hr : T.rank = 0
  · exact circle_atoms_of_zero hr
  exact circle_atoms_of_range hsmall hp ht (h.in_range hr)

end Pencils
