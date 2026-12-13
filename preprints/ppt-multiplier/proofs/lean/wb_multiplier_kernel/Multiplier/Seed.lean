import Multiplier.Action
import Multiplier.Bell

/-! Product linear maps with a maximally entangled seed are exactly sums of
a bounded number of local product maps on the unseeded resource. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix Finset
open scoped Kronecker ComplexOrder

variable {A B C D E G : Type} {a b : ℕ}
variable [Fintype A] [Fintype B]

theorem act_comp [Fintype C] [Fintype D] (J : Joint C D E G) (F : Joint A B C D)
    (X : Op A B) : act (J * F) X = act J (act F X) := by
  rw [act_apply,act_apply,act_apply,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

section Seed
variable [DecidableEq A] [DecidableEq B]

def insertBell (a : ℕ) : Joint A B (Fin a × A) (Fin a × B) :=
  Matrix.of fun u v => (1 : Ket (Fin a) (Fin a)) u.1.1 u.2.1 *
    (if u.1.2 = v.1 then 1 else 0) * (if u.2.2 = v.2 then 1 else 0)

theorem insertBell_act (a : ℕ) (X : Op A B) :
    act (insertBell a) X = par (bell a) X := by
  ext ⟨⟨i,x⟩,⟨j,y⟩⟩ ⟨⟨k,z⟩,⟨l,w⟩⟩
  simp [act_apply,insertBell,Matrix.mul_apply,Fintype.sum_prod_type,par_apply,bell,
    pure_apply,apply_ite]
  ring

theorem inserted (U : Ket C (Fin a × A)) (V : Ket D (Fin a × B)) :
    (U ⊗ₖ V) * insertBell a = ∑ i : Fin a,
      (Matrix.of fun x y => U x (i,y)) ⊗ₖ (Matrix.of fun z w => V z (i,w)) := by
  ext ⟨x,z⟩ ⟨y,w⟩
  simp [Matrix.mul_apply,Fintype.sum_prod_type,insertBell,Matrix.one_apply,
    Matrix.sum_apply,kroneckerMap_apply]

theorem width_iff_seed {F : Joint A B C D} :
    Width a F ↔ ∃ U : Ket C (Fin a × A), ∃ V : Ket D (Fin a × B),
      F = (U ⊗ₖ V) * insertBell a := by
  constructor
  · rintro ⟨C',D',rfl⟩
    refine ⟨Matrix.of fun i j => C' j.1 i j.2,Matrix.of fun k l => D' l.1 k l.2,?_⟩
    rw [inserted]
    rfl
  · rintro ⟨U,V,rfl⟩
    exact ⟨fun i => Matrix.of fun x y => U x (i,y),
      fun i => Matrix.of fun z w => V z (i,w),inserted U V⟩

end Seed

/-- An exact pure output under one nonzero product filter. Local filters
are unnormalized, so the positive scalar is not constrained by one. -/
def Converts (a b : ℕ) (X : Op A B) : Prop :=
  ∃ U : Ket (Fin b) (Fin a × A), ∃ V : Ket (Fin b) (Fin a × B),
    ∃ q : ℝ, 0 < q ∧ act (U ⊗ₖ V) (par (P a) X) = q • P b

theorem converts_iff {X : Op A B} (ha : 0 < a) (hb : 0 < b) :
    Converts a b X ↔ ∃ F : Joint A B (Fin b) (Fin b), Width a F ∧
      ∃ q : ℝ, 0 < q ∧ act F X = q • bell b := by
  classical
  constructor
  · rintro ⟨U,V,q,hq,he⟩
    refine ⟨(U ⊗ₖ V) * insertBell a,width_iff_seed.mpr ⟨U,V,rfl⟩,
      (a:ℝ) * (q * (b:ℝ)⁻¹),by positivity,?_⟩
    rw [act_comp,insertBell_act]
    rw [P,P,par_scale_left,map_smul,smul_smul] at he
    rw [←smul_smul,←he,smul_inv_smul₀ (by positivity)]
  · rintro ⟨F,hf,q,hq,he⟩
    obtain ⟨U,V,rfl⟩ := width_iff_seed.mp hf
    refine ⟨U,V,(a:ℝ)⁻¹ * q * b,by positivity,?_⟩
    rw [act_comp,insertBell_act] at he
    rw [P,P,par_scale_left,map_smul,he,←smul_smul (_ * _) (b:ℝ),
      smul_inv_smul₀ (by positivity),smul_smul]

end Multiplier
