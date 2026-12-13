import CutFour.DisksGlue

/-! # Delete the first row of the paired lift

The five remaining indices are ordered 12,34,13,24,14. The three shared
rows with the original correlation are 12,13,14.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open CutFour (Out J Big pick project cut feasible paired_exact project_mem)
open CutShort (Paired)
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

def keep : Fin 5 → J := ![(false,1),(true,2),(false,2),(true,1),(true,0)]

theorem delete_paired {T : Big} (hp : T.PosSemidef) (ht : Paired T) :
    Completes (project T) (T.submatrix keep keep) := by
  refine ⟨hp.submatrix _,fun i ↦ ht.1 _,rfl,ht.2.2 1 0,rfl,?_,(ht.2.1 2 1).symm,
    (ht.2.1 2 0).symm,rfl,(ht.2.1 1 0).symm⟩
  change T (true,2) (false,2) = T (true,0) (false,0)
  rw [← hp.isHermitian.apply (true,2), ← hp.isHermitian.apply (true,0), ht.2.2 2 0]

theorem reverse_entry {C : Out} {D : Five} (hp : C.IsHermitian) (hd : D.IsHermitian)
    {i j : Fin 5} {k l : Fin 4} (he : D i j = C k l) : D j i = C l k := by
  rw [← hd.apply,he,hp.apply]

private theorem overlap {C : Out} {D : Five} (hp : C.IsHermitian) (hc : ∀ i, C i i = 1)
    (hd : Completes C D) (i j : Fin 3) :
    C (![1,2,3] i) (![1,2,3] j) = D (![0,2,4] i) (![0,2,4] j) := by
  have he := @reverse_entry C D hp hd.psd.isHermitian
  fin_cases i <;> fin_cases j
  · exact (hc 1).trans (hd.diag 0).symm
  · exact hd.e02.symm
  · exact hd.e04.symm
  · exact (he hd.e02).symm
  · exact (hc 2).trans (hd.diag 2).symm
  · exact hd.e24.symm
  · exact (he hd.e04).symm
  · exact (he hd.e24).symm
  · exact (hc 3).trans (hd.diag 4).symm

private theorem recover {C : Out} {D : Five} {T : Big}
    (hp : C.IsHermitian) (hc : ∀ i, C i i = 1) (hd : Completes C D)
    (ha : T.submatrix pick pick = C) (hb : T.submatrix keep keep = D) : Paired T := by
  have ht (i j) : T (pick i) (pick j) = C i j :=
    congrArg (fun M : Out ↦ M i j) ha
  have hk (i j) : T (keep i) (keep j) = D i j :=
    congrArg (fun M : Five ↦ M i j) hb
  have he := @reverse_entry C D hp hd.psd.isHermitian
  have top (i j : Fin 3) : T (false,i) (false,j) = C i.castSucc j.castSucc := by
    rw [show (false,i) = pick i.castSucc by fin_cases i <;> rfl,
        show (false,j) = pick j.castSucc by fin_cases j <;> rfl]
    exact ht _ _
  have bot (i j : Fin 3) : T (true,i) (true,j) = C i.castSucc j.castSucc := by
    fin_cases i <;> fin_cases j
    · exact (hk 4 4).trans ((hd.diag 4).trans (hc 0).symm)
    · exact (hk 4 3).trans (he hd.e34)
    · exact (hk 4 1).trans (he hd.e14)
    · exact (hk 3 4).trans hd.e34
    · exact (hk 3 3).trans ((hd.diag 3).trans (hc 1).symm)
    · exact (hk 3 1).trans (he hd.e13)
    · exact (hk 1 4).trans hd.e14
    · exact (hk 1 3).trans hd.e13
    · exact (hk 1 1).trans ((hd.diag 1).trans (hc 2).symm)
  have cross (i : Fin 3) : T (false,i) (true,i) = C 0 3 := by
    fin_cases i
    · exact ht 0 3
    · exact (hk 0 3).trans hd.e03
    · exact (hk 2 1).trans (he hd.e12)
  refine ⟨?_,fun i j ↦ (top i j).trans (bot i j).symm,fun i j ↦ (cross i).trans (cross j).symm⟩
  rintro ⟨a,i⟩
  cases a
  · exact (top i i).trans (hc _)
  · exact (bot i i).trans (hc _)

theorem cut_iff (C : Out) :
    C ∈ cut ↔ C.PosSemidef ∧ (∀ i, C i i = 1) ∧ ∃ D, Completes C D := by
  constructor
  · intro h
    rw [← paired_exact] at h
    obtain ⟨T,⟨hp,ht⟩,rfl⟩ := h
    exact ⟨hp.submatrix pick,fun i ↦ ht.1 _,_,delete_paired hp ht⟩
  · rintro ⟨hp,hc,D,hd⟩
    have ha : Function.Injective pick := by unfold Function.Injective; decide
    have hb : Function.Injective keep := by unfold Function.Injective; decide
    obtain ⟨T,ht,he,hf⟩ := glue_on ha hb (![1,2,3] : Fin 3 → Fin 4)
      (![0,2,4] : Fin 3 → Fin 5) (by decide) hp hd.psd (overlap hp.isHermitian hc hd)
    have h := project_mem ht (recover hp.isHermitian hc hd he hf)
    exact (show project T = C from he) ▸ h

end
end CutDisks
