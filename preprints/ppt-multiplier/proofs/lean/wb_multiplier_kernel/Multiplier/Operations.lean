import Multiplier.Upper

/-! Successful separable operations and one-way local protocols.
Alice measures a complete family of Kraus operators and sends the outcome.
Bob's success Kraus operator is a coisometry, with its complementary projection
as the failure branch. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix Finset
open scoped Kronecker ComplexOrder

variable {A B C D K L I : Type}
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype I]

def family (U : I → Ket C A) (V : I → Ket D B) : Op A B →ₗ[ℝ] Op C D :=
  ∑ i, act (U i ⊗ₖ V i)

omit [Fintype C] [Fintype D] in
theorem family_apply (U : I → Ket C A) (V : I → Ket D B) (X : Op A B) :
    family U V X = ∑ i, act (U i ⊗ₖ V i) X := by simp [family]

def Separable (E : Op A B →ₗ[ℝ] Op C D) : Prop := TraceBound E ∧
  ∃ (I : Type) (_ : Fintype I) (U : I → Ket C A) (V : I → Ket D B), E = family U V

omit [Fintype C] in
theorem family_gain (U : I → Ket C A) (V : I → Ket D B) : Gain 1 (family U V) := by
  intro r X hx
  rw [family_apply,Nat.mul_comm r 1]
  exact Bound.sum _ _ fun _ _ => hx.act (.localMap _ _)

theorem Separable.gain {E : Op A B →ₗ[ℝ] Op C D} (h : Separable E) : Gain 1 E := by
  obtain ⟨_,I,_,U,V,rfl⟩ := h
  exact family_gain U V

theorem act_trace (F : Joint A B C D) (X : Op A B) :
    (act F X).trace = (Fᴴ * F * X).trace := trace_mul_cycle _ _ _

variable [DecidableEq A] [DecidableEq B] [DecidableEq D]

def OneWay (X : Op A B) (Y : Op C D) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (U : I → Ket C A) (V : I → Ket D B),
    (∑ i, (U i)ᴴ * U i = 1) ∧ (∀ i, V i * (V i)ᴴ = 1) ∧ family U V X = Y

omit [Fintype A] [Fintype C] [DecidableEq A] in
theorem bob_complement (V : Ket D B) (hv : V * Vᴴ = 1) :
    Vᴴ * V + (1 - Vᴴ * V)ᴴ * (1 - Vᴴ * V) = 1 := by
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_assoc Vᴴ V,←Matrix.mul_assoc V,hv,Matrix.one_mul,sub_self,sub_zero,
    add_sub_cancel]

omit [DecidableEq A] in
theorem branch_trace (U : Ket C A) (V : Ket D B) (hv : V * Vᴴ = 1)
    {X : Op A B} (hx : X.PosSemidef) :
    (act (U ⊗ₖ V) X).trace.re ≤ (((Uᴴ * U) ⊗ₖ (1 : Ket B B)) * X).trace.re := by
  let W := (1 : Ket B B) - Vᴴ * V
  have hw : 0 ≤ (act (U ⊗ₖ W) X).trace.re :=
    (Complex.nonneg_iff.mp (hx.mul_mul_conjTranspose_same _).trace_nonneg).1
  have hh : Vᴴ * V + Wᴴ * W = 1 := bob_complement V hv
  rw [act_trace,conjTranspose_kronecker,←mul_kronecker_mul] at hw
  rw [act_trace,conjTranspose_kronecker,←mul_kronecker_mul,←hh,kronecker_add,
    Matrix.add_mul,trace_add,Complex.add_re]
  exact le_add_of_nonneg_right hw

theorem family_trace (U : I → Ket C A) (V : I → Ket D B)
    (hu : ∑ i, (U i)ᴴ * U i = 1) (hv : ∀ i, V i * (V i)ᴴ = 1) :
    TraceBound (family U V) := by
  intro X hx
  rw [family_apply,trace_sum,Complex.re_sum]
  let W := fun i => ((U i)ᴴ * U i) ⊗ₖ (1 : Ket B B)
  have he : ∑ i, W i = 1 := by
    calc
      _ = (∑ i, (U i)ᴴ * U i) ⊗ₖ (1 : Ket B B) := by
        ext ⟨i,j⟩ ⟨k,l⟩
        simp only [W,Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul]
      _ = _ := by rw [hu,one_kronecker_one]
  calc
    _ ≤ ∑ i, (W i * X).trace.re := sum_le_sum fun i _ => branch_trace _ _ (hv i) hx
    _ = _ := by rw [←Complex.re_sum,←trace_sum,←Matrix.sum_mul,he,one_mul]

omit [DecidableEq B] in
theorem OneWay.separable {X : Op A B} {Y : Op C D} (h : OneWay X Y) :
    ∃ E, Separable E ∧ E X = Y := by
  classical
  obtain ⟨I,_,U,V,hu,hv,he⟩ := h
  exact ⟨family U V,⟨family_trace U V hu hv,⟨I,inferInstance,U,V,rfl⟩⟩,he⟩

end Multiplier
