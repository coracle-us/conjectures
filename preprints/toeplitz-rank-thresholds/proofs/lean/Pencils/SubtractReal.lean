import Pencils.SubtractRange

/-! A single evaluation vector in the range suffices when every positive
Hankel matrix one rank below already has a rank-length decomposition. -/
noncomputable section
namespace Pencils
open Matrix Finset

variable {ι : Type} [Fintype ι] {m : ι → ℕ}
  {R : Matrix (Grid m) (Grid m) ℝ} {n : ℕ}

def RealInRange [DecidableEq ι] (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℝ) : Prop :=
  ∃ u v : ι → ℝ, (∀ i, u i ≠ 0 ∨ v i ≠ 0) ∧ evalReal m u v ∈ M.mulVecLin.range

theorem evalReal_ne (m : ι → ℕ) {u v : ι → ℝ} (huv : ∀ i, u i ≠ 0 ∨ v i ≠ 0) :
    evalReal m u v ≠ 0 := by
  classical
  let x : Grid m := fun i ↦ if u i = 0 then ⟨m i,Nat.lt_succ_self _⟩ else 0
  have hx : evalReal m u v x ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i _ ↦ ?_
    by_cases h : u i = 0
    · have hv := (huv i).resolve_left (not_not.mpr h)
      simpa [x,h] using pow_ne_zero (m i) hv
    · simp [x,h]
  exact fun he ↦ hx (congrFun he x)

theorem RealTerms.prepend {u v : ι → ℝ} {c : ℝ}
    (huv : ∀ i, u i ≠ 0 ∨ v i ≠ 0) (hc : 0 < c)
    (h : RealTerms m (R - c • vecMulVec (evalReal m u v) (evalReal m u v)) n) :
    RealTerms m R (n+1) := by
  obtain ⟨b,w,z,hb,hwz,he⟩ := h
  refine ⟨Fin.cons (α := fun _ ↦ ℝ) c b,Fin.cons (α := fun _ ↦ ι → ℝ) u w,
    Fin.cons (α := fun _ ↦ ι → ℝ) v z,?_,?_,?_⟩
  · simpa only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] using And.intro hc hb
  · simpa only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] using And.intro huv hwz
  · intro x y
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← he,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
    ring

variable [DecidableEq ι]

theorem RealSum.in_range (h : RealSum m R) (hr : R.rank ≠ 0) : RealInRange m R := by
  obtain ⟨_,a,u,v,ha,huv,he⟩ := h
  obtain ⟨t,_,ht⟩ := Reduction.exists_in_range (f := fun t ↦ evalReal m (u t) (v t)) ha he hr
  exact ⟨u t,v t,huv t,ht⟩

theorem real_atoms_of_zero (hr : R.rank = 0) : RealAtoms m R := by
  change RealTerms m R R.rank
  rw [hr,Reduction.zero_of_rank_zero hr]
  exact ⟨Fin.elim0,Fin.elim0,Fin.elim0,fun t ↦ t.elim0,fun t ↦ t.elim0,fun x y ↦ by simp⟩

theorem real_atoms_of_range
    (hsmall : ∀ N : Matrix (Grid m) (Grid m) ℝ,
      N.PosSemidef → MatrixHankel m N → N.rank + 1 = R.rank → RealAtoms m N)
    (hp : R.PosSemidef) (hh : MatrixHankel m R) (h : RealInRange m R) : RealAtoms m R := by
  obtain ⟨u,v,huv,hr⟩ := h
  obtain ⟨c,hc,hp',hr'⟩ := Reduction.subtract_rank hp (evalReal_ne m huv) hr
  let N := R - c • vecMulVec (evalReal m u v) (evalReal m u v)
  change N.PosSemidef at hp'
  change N.rank + 1 = R.rank at hr'
  have hh' : MatrixHankel m N := by
    intro x y z w hs
    simp only [N,Matrix.sub_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
      hh x y z w hs,Cayley.real_products u v hs]
  change RealTerms m R R.rank
  rw [← hr']
  exact RealTerms.prepend huv hc (hsmall N hp' hh' hr')

theorem real_sum_iff_atoms
    (hsmall : ∀ N : Matrix (Grid m) (Grid m) ℝ,
      N.PosSemidef → MatrixHankel m N → N.rank + 1 = R.rank → RealAtoms m N)
    (hp : R.PosSemidef) (hh : MatrixHankel m R) : RealSum m R ↔ RealAtoms m R := by
  refine ⟨fun h ↦ ?_,fun h ↦ ⟨R.rank,h⟩⟩
  by_cases hr : R.rank = 0
  · exact real_atoms_of_zero hr
  exact real_atoms_of_range hsmall hp hh (h.in_range hr)

end Pencils
