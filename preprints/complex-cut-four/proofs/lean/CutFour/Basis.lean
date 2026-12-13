import CutFour.Frequencies

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
namespace CutFour

abbrev Six := Matrix (Fin 6) (Fin 6) ℂ

/-- The ordered basis of equation (38): 1,x,y,z,y/x,z/x. -/
def B₁ : Fin 6 → Freq := ![0,e 0,e 1,e 2,e 1-e 0,e 2-e 0]

def front (i : Fin 4) : Fin 6 := i.castLE (by decide)

def lifting : Set Out :=
  {X | ∃ Y : Six, Y.PosSemidef ∧ Moment B₁ Y ∧ X = Y.submatrix front front}

def reorder : Fin 6 ≃ J where
  toFun := ![(true,0),(false,0),(false,1),(false,2),(true,1),(true,2)]
  invFun := fun p => if p.1 then ![0,4,5] p.2 else ![1,2,3] p.2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by rintro ⟨b,i⟩; cases b <;> fin_cases i <;> rfl

def firstFour : Fin 4 ≃ Fin 4 where
  toFun := ![3,0,1,2]
  invFun := ![1,2,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem reorder_basis (i : Fin 6) : B₁ i = exponent (reorder i) := by
  fin_cases i <;> simp [B₁,reorder,exponent,bit]

theorem reorder_front (i : Fin 4) : reorder (front i) = pick (firstFour i) := by
  fin_cases i <;> rfl

theorem reindex_cut (X : Out) (hx : X ∈ cut) (e : Fin 4 → Fin 4) :
    X.submatrix e e ∈ cut := by
  let P : Out →ₗ[ℝ] Out :=
    { toFun := fun A => A.submatrix e e
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have ha : P '' ordinaryAtoms 4 ⊆ ordinaryAtoms 4 := by
    rintro M ⟨Y,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u ∘ e,fun _ => hu _,rfl⟩
  have he : P '' cut ⊆ cut := by
    unfold cut
    rw [P.image_convexHull]
    exact convexHull_mono ha
  exact he ⟨X,hx,rfl⟩

theorem moment_permute {α β : Type} {a : α → Freq} {b : β → Freq}
    (P : α → β) (h : ∀ i, a i = b (P i)) {T : Matrix β β ℂ}
    (ht : Moment b T) : Moment a (T.submatrix P P) := by
  refine ⟨fun _ => ht.1 _, ?_⟩
  intro i j k l h'
  apply ht.2
  simpa only [h] using h'

/-- The second lifting in the original order is exact. -/
theorem conjecture_one : lifting = cut := by
  ext X
  constructor
  · rintro ⟨Y,hp,hm,rfl⟩
    have ht := paired_of_moment _
      (moment_permute (a := exponent) reorder.symm
        (fun i => by rw [reorder_basis, Equiv.apply_symm_apply]) hm)
    have hu := reindex_cut _ (project_mem (hp.submatrix _) ht) firstFour
    convert hu using 1
    ext i j
    change Y (front i) (front j) =
      Y (reorder.symm (pick (firstFour i))) (reorder.symm (pick (firstFour j)))
    rw [← reorder_front,← reorder_front,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  · intro hx
    obtain ⟨T,⟨hp,ht⟩,he⟩ := show X.submatrix firstFour.symm firstFour.symm ∈
        project '' feasible by rw [paired_exact]; exact reindex_cut _ hx _
    refine ⟨T.submatrix reorder reorder,hp.submatrix _,
      moment_permute reorder reorder_basis (moment_of_paired _ hp.isHermitian ht), ?_⟩
    ext i j
    change X i j = T (reorder (front i)) (reorder (front j))
    rw [reorder_front,reorder_front]
    change X i j = project T (firstFour i) (firstFour j)
    rw [he,Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

end CutFour

