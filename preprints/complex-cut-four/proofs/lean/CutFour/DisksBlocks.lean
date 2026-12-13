import CutFour.DisksFrame

/-! # Singular four-row blocks and their common positive definite clique

Each free edge gives two principal four-row blocks by deleting one endpoint.
If both are positive definite, strict gluing gives a positive definite completion.
Choosing one singular block for each edge leaves a common three-row block.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open CutFour (Out)
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

variable {C : Out} {D : Five}

def slab (axis t : Bool) : Fin 4 → Fin 5 :=
  if axis then ![0,1,if t then 3 else 2,4] else ![if t then 1 else 0,2,3,4]

def core (a b : Bool) : Fin 3 → Fin 5 := ![if a then 1 else 0,if b then 3 else 2,4]

private theorem slab_injective : ∀ axis t, Function.Injective (slab axis t) := by
  unfold Function.Injective
  decide

private theorem fixed_covered :
    ∀ (axis : Bool) (i j : Fin 5), (i = j ∨
      (i < j ∧ (i,j) ≠ (0,1) ∧ (i,j) ≠ (2,3))) →
      ∃ (t : Bool) (u v : Fin 4), slab axis t u = i ∧ slab axis t v = j := by
  decide

theorem singular_slab (hd : Completes C D) (hn : ¬ ∃ M, Completes C M ∧ M.PosDef)
    (axis : Bool) : ∃ t, ¬ (D.submatrix (slab axis t) (slab axis t)).PosDef := by
  by_contra! h
  obtain ⟨W,hw,h₁,h₂⟩ := glue_pd (slab_injective axis false) (slab_injective axis true)
    (h false) (h true) (by
      intro i j k l hi hj
      rw [Matrix.submatrix_apply,Matrix.submatrix_apply,hi,hj])
  have he (i j : Fin 5) (hij : i = j ∨ (i < j ∧ (i,j) ≠ (0,1) ∧ (i,j) ≠ (2,3))) :
      W i j = D i j := by
    obtain ⟨t,u,v,rfl,rfl⟩ := fixed_covered axis i j hij
    cases t
    · exact congrArg (fun M : Out ↦ M u v) h₁
    · exact congrArg (fun M : Out ↦ M u v) h₂
  apply hn
  exact ⟨W,⟨hw.posSemidef,fun i ↦ (he i i (Or.inl rfl)).trans (hd.diag i),
    (he 0 2 (by decide)).trans hd.e02,(he 0 3 (by decide)).trans hd.e03,
    (he 0 4 (by decide)).trans hd.e04,(he 1 2 (by decide)).trans hd.e12,
    (he 1 3 (by decide)).trans hd.e13,(he 1 4 (by decide)).trans hd.e14,
    (he 2 4 (by decide)).trans hd.e24,(he 3 4 (by decide)).trans hd.e34⟩,hw⟩

set_option maxHeartbeats 500000 in
theorem core_pd (hp : C.PosDef) (hc : ∀ i, C i i = 1) (hd : Completes C D) (a b : Bool) :
    (D.submatrix (core a b) (core a b)).PosDef := by
  rw [raw_unique hp.isHermitian hd]
  have hh (i j) : conj (C i j) = C j i := hp.isHermitian.apply j i
  cases a <;> cases b
  · convert hp.submatrix (e := ![1,2,3]) (by unfold Function.Injective; decide) using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [core,raw,Matrix.cons_val,hc,hh]
  · convert! (hp.submatrix (e := ![3,0,1]) (by unfold Function.Injective; decide)).transpose using 1
    ext i j
    rw [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [core,raw,Matrix.cons_val,hc,hh]
  · convert! (hp.submatrix (e := ![0,3,2]) (by unfold Function.Injective; decide)).transpose using 1
    ext i j
    rw [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [core,raw,Matrix.cons_val,hc,hh]
  · convert hp.submatrix (e := ![2,1,0]) (by unfold Function.Injective; decide) using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [core,raw,Matrix.cons_val,hc,hh]

end
end CutDisks
