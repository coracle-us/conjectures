import Multiplier.Operations

/-! One-way protocols admit scaling, composition and idle spectator systems. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix Finset
open scoped Kronecker ComplexOrder

variable {A B C D K L : Type}
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype K] [Fintype L]
variable [DecidableEq A] [DecidableEq D]
variable {X : Op A B} {Y : Op C D} {Z : Op K L}

omit [Fintype D] in
theorem OneWay.single (U : Ket C A) (V : Ket D B)
    (hu : Uᴴ * U = 1) (hv : V * Vᴴ = 1) (he : act (U ⊗ₖ V) X = Y) : OneWay X Y :=
  ⟨Unit,inferInstance,fun _ => U,fun _ => V,by simp [hu],fun _ => hv,
    by simpa [family_apply] using he⟩

omit [Fintype D] in
theorem OneWay.scale (h : OneWay X Y) (c : ℝ) : OneWay (c • X) (c • Y) := by
  obtain ⟨I,_,U,V,hu,hv,rfl⟩ := h
  exact ⟨I,inferInstance,U,V,hu,hv,map_smul _ _ _⟩

omit [Fintype L] in
theorem OneWay.trans [DecidableEq C] [DecidableEq L]
    (h : OneWay X Y) (g : OneWay Y Z) : OneWay X Z := by
  obtain ⟨I,_,U,V,hu,hv,rfl⟩ := h
  obtain ⟨J,_,P,Q,hp,hq,rfl⟩ := g
  refine ⟨J × I,inferInstance,fun t => P t.1 * U t.2,fun t => Q t.1 * V t.2,?_,?_,?_⟩
  · rw [Fintype.sum_prod_type,sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hu
    simp only [conjTranspose_mul,Matrix.mul_assoc]
    simp_rw [←Matrix.mul_assoc (P _)ᴴ,←Matrix.mul_sum,←Matrix.sum_mul,hp,Matrix.one_mul]
  · rintro ⟨j,i⟩
    rw [conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (V i),hv,Matrix.one_mul,hq]
  · rw [family_apply,family_apply,family_apply,Fintype.sum_prod_type]
    simp_rw [mul_kronecker_mul,act_comp,map_sum]

omit [Fintype D] in
theorem OneWay.left [DecidableEq K] [DecidableEq L]
    (h : OneWay X Y) (Z : Op K L) : OneWay (par Z X) (par Z Y) := by
  obtain ⟨I,_,U,V,hu,hv,rfl⟩ := h
  refine ⟨I,inferInstance,fun i => (1 : Ket K K) ⊗ₖ U i,
    fun i => (1 : Ket L L) ⊗ₖ V i,?_,?_,?_⟩
  · simp_rw [conjTranspose_kronecker,conjTranspose_one,←mul_kronecker_mul,one_mul]
    calc
      _ = (1 : Ket K K) ⊗ₖ (∑ i, (U i)ᴴ * U i) := by
        ext ⟨i,j⟩ ⟨k,l⟩
        simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum]
      _ = _ := by rw [hu,one_kronecker_one]
  · intro i
    rw [conjTranspose_kronecker,conjTranspose_one,←mul_kronecker_mul,one_mul,hv,one_kronecker_one]
  · rw [family_apply,family_apply]
    simp_rw [←par_local,one_kronecker_one,act_par]
    exact (map_sum (prependMap Z) _ _).symm

omit [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq D] in
theorem act_par_both (F : Joint A B C D) {M N : Type} (G : Joint K L M N)
    (X : Op A B) (Z : Op K L) :
    act (par F G) (par X Z) = par (act F X) (act G Z) := by
  rw [act_apply,par_adjoint,par_mul,par_mul,act_apply,act_apply]

omit [Fintype D] in
theorem OneWay.right [DecidableEq K] [DecidableEq L]
    (h : OneWay X Y) (Z : Op K L) : OneWay (par X Z) (par Y Z) := by
  obtain ⟨I,_,U,V,hu,hv,rfl⟩ := h
  refine ⟨I,inferInstance,fun i => U i ⊗ₖ (1 : Ket K K),
    fun i => V i ⊗ₖ (1 : Ket L L),?_,?_,?_⟩
  · simp_rw [conjTranspose_kronecker,conjTranspose_one,←mul_kronecker_mul,one_mul]
    calc
      _ = (∑ i, (U i)ᴴ * U i) ⊗ₖ (1 : Ket K K) := by
        ext ⟨i,j⟩ ⟨k,l⟩
        simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul]
      _ = _ := by rw [hu,one_kronecker_one]
  · intro i
    rw [conjTranspose_kronecker,conjTranspose_one,←mul_kronecker_mul,one_mul,hv,one_kronecker_one]
  · rw [family_apply,family_apply]
    simp_rw [←par_local,one_kronecker_one]
    simp_rw [act_par_both]
    have h1 : act (1 : Op K L) Z = Z := by rw [act_apply,conjTranspose_one,one_mul,mul_one]
    simp_rw [h1]
    exact (map_sum (appendMap Z) _ _).symm

omit [DecidableEq D] in
theorem OneWay.refl [DecidableEq B] (X : Op A B) : OneWay X X := by
  refine .single 1 1 (by simp) (by simp) ?_
  rw [one_kronecker_one,act_apply,conjTranspose_one,one_mul,mul_one]

end Multiplier
