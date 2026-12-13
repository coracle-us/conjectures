import Multiplier.Tensor

/-! Linear filtering and operator Schmidt rank. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix Finset
open scoped Kronecker ComplexOrder

variable {A B C D K L : Type} {a r : ℕ}

/-- Operator Schmidt rank at most a. The summands can have zero weight. -/
def Width (a : ℕ) (F : Joint A B C D) : Prop :=
  ∃ U : Fin a → Ket C A, ∃ V : Fin a → Ket D B, F = ∑ i, U i ⊗ₖ V i

theorem Width.localMap (U : Ket C A) (V : Ket D B) : Width 1 (U ⊗ₖ V) :=
  ⟨fun _ => U,fun _ => V,by simp⟩

theorem Width.adjoint {F : Joint A B C D} (hf : Width a F) : Width a Fᴴ := by
  obtain ⟨U,V,rfl⟩ := hf
  exact ⟨fun i => (U i)ᴴ,fun i => (V i)ᴴ,by simp_rw [conjTranspose_sum,conjTranspose_kronecker]⟩

theorem Width.left [DecidableEq K] [DecidableEq L] {F : Joint A B C D} (hf : Width a F) :
    Width a (par (1 : Op K L) F) := by
  obtain ⟨U,V,rfl⟩ := hf
  refine ⟨fun i => (1 : Ket K K) ⊗ₖ U i,fun i => (1 : Ket L L) ⊗ₖ V i,?_⟩
  simp_rw [←par_local,one_kronecker_one]
  ext ⟨⟨i,k⟩,⟨j,l⟩⟩ ⟨⟨x,z⟩,⟨y,w⟩⟩
  simp only [par_apply,Matrix.sum_apply,Finset.mul_sum]

variable [Fintype A] [Fintype B]

def act (F : Joint A B C D) : Op A B →ₗ[ℝ] Op C D where
  toFun X := F * X * Fᴴ
  map_add' _ _ := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

def send (F : Joint A B C D) (M : Ket A B) : Ket C D :=
  Matrix.of fun i j => (F *ᵥ vector M) (i,j)

theorem act_apply (F : Joint A B C D) (X : Op A B) : act F X = F * X * Fᴴ := rfl

theorem act_pure (F : Joint A B C D) (M : Ket A B) :
    act F (pureOp M) = pureOp (send F M) := by
  rw [act_apply,pureOp,mul_vecMulVec,vecMulVec_mul,←star_mulVec]
  rfl

theorem send_local (U : Ket C A) (V : Ket D B) (M : Ket A B) :
    send (U ⊗ₖ V) M = U * M * Vᵀ := by
  ext i j
  rw [send,of_apply,vector,kronecker_mulVec_vec]
  change (V * Mᵀ * Uᵀ) j i = (U * M * Vᵀ)ᵀ j i
  rw [transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem send_sum {α : Type} [Fintype α] (F : α → Joint A B C D) (M : Ket A B) :
    send (∑ i, F i) M = ∑ i, send (F i) M := by
  ext i j
  simp only [send,of_apply,Matrix.sum_apply,Matrix.sum_mulVec,Finset.sum_apply]

variable [Fintype C] [Fintype D]

omit [Fintype C] in theorem Width.rank {F : Joint A B C D} (hf : Width a F) (M : Ket A B) :
    (send F M).rank ≤ a * M.rank := by
  obtain ⟨U,V,rfl⟩ := hf
  obtain ⟨X,Y,_,hM,_,_⟩ := split M
  let P : Ket C (Fin a × Fin M.rank) := Matrix.of fun i j => (U j.1 * X) i j.2
  let Q : Ket (Fin a × Fin M.rank) D := Matrix.of fun j k => (Y * (V j.1)ᵀ) j.2 k
  have he : send (∑ i, U i ⊗ₖ V i) M = P * Q := by
    rw [send_sum]
    simp_rw [send_local]
    ext i j
    rw [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ = ((U k * X) * (Y * (V k)ᵀ)) i j
    rw [←Matrix.mul_assoc,Matrix.mul_assoc (U k) X,hM]
  rw [he]
  simpa using rank_through P Q

variable {F : Joint A B C D}

omit [Fintype C] in theorem Bound.act {X : Op A B} (hx : Bound r X) (hf : Width a F) :
    Bound (a*r) (act F X) := by
  induction hx with
  | ket M hr => rw [act_pure]; exact .ket _ ((hf.rank M).trans (Nat.mul_le_mul_left _ hr))
  | add _ _ u v => rw [map_add]; exact .add u v
  | scale hc _ u => rw [map_smul]; exact .scale hc u

theorem act_dual (F : Joint A B C D) (X : Op A B) (Y : Op C D) :
    (act F X * Y).trace = (X * act Fᴴ Y).trace := by
  rw [act_apply,act_apply,conjTranspose_conjTranspose,Matrix.mul_assoc (F * X),
    Matrix.mul_assoc F,trace_mul_comm,Matrix.mul_assoc]

omit [Fintype C] [Fintype D] in
theorem act_par [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
    (F : Joint A B C D) (X : Op K L) (Y : Op A B) :
    act (par (1 : Op K L) F) (par X Y) = par X (act F Y) := by
  rw [act_apply,par_adjoint,par_mul,par_mul,conjTranspose_one,one_mul,mul_one,act_apply]

end Multiplier
