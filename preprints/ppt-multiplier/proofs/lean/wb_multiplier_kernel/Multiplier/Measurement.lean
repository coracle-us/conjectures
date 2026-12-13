import Multiplier.Signs

/-! The complete Alice measurement and the conditional Bob coisometries. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix Finset
open scoped Kronecker ComplexOrder

variable {a b : ℕ}

def raw (b : ℕ) (t : Outcome a) : Ket (Fin b) (Fin a × Fin a × Fin b) :=
  Matrix.of fun x y => if x = y.2.2 then shift t y.1 y.2.1 else 0

theorem raw_bob [NeZero a] (t : Outcome a) :
    raw b t * (raw b t)ᴴ = (a:ℝ) • (1 : Ket (Fin b) (Fin b)) := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_comm]
    simp only [Fintype.sum_prod_type,raw,of_apply,conjTranspose_apply]
    simp [apply_ite,shift_orthogonal,Matrix.smul_apply,Complex.real_smul]
  · simp [Matrix.mul_apply,Fintype.sum_prod_type,raw,apply_ite,h]

theorem raw_alice [NeZero a] (b : ℕ) :
    ∑ t : Outcome a, (raw b t)ᴴ * raw b t =
      (Fintype.card (Signs a) : ℝ) • (1 : Ket (Fin a × Fin a × Fin b) (Fin a × Fin a × Fin b)) := by
  ext ⟨i,u,x⟩ ⟨j,v,y⟩
  by_cases h : x = y
  · subst y
    simp [Matrix.sum_apply,Matrix.mul_apply,raw,apply_ite,shift_frame,Matrix.smul_apply,
      Complex.real_smul,Matrix.one_apply]
    split <;> grind
  · simp [Matrix.sum_apply,Matrix.mul_apply,raw,apply_ite,h,Ne.symm h]

theorem raw_contract [NeZero a] (t : Outcome a) :
    (raw b t ⊗ₖ raw b t) * insertBell a =
      (insertBell (A:=Fin b) (B:=Fin b) a)ᴴ := by
  rw [inserted]
  ext ⟨x,y⟩ ⟨⟨i,u⟩,⟨j,v⟩⟩
  by_cases hx : x = u <;> by_cases hy : y = v <;>
    simp [Matrix.sum_apply,kroneckerMap_apply,raw,hx,hy,insertBell,
      Matrix.one_apply,apply_ite,shift_orthogonal,eq_comm]

def alice (b : ℕ) (t : Outcome a) :=
  Real.sqrt (Fintype.card (Signs a) : ℝ)⁻¹ • raw b t

def bob (b : ℕ) (t : Outcome a) := Real.sqrt (a:ℝ)⁻¹ • raw b t

theorem alice_complete [NeZero a] (b : ℕ) :
    ∑ t : Outcome a, (alice b t)ᴴ * alice b t = 1 := by
  simp only [alice,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Real.mul_self_sqrt (show 0 ≤ (Fintype.card (Signs a):ℝ)⁻¹ by positivity)]
  rw [←Finset.smul_sum,raw_alice,inv_smul_smul₀ (by positivity)]

theorem bob_complete [NeZero a] (b : ℕ) (t : Outcome a) : bob b t * (bob b t)ᴴ = 1 := by
  have ha := t.1.isLt
  have ha' : 0 < a := by omega
  simp only [bob,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Real.mul_self_sqrt (show 0 ≤ (a:ℝ)⁻¹ by positivity)]
  rw [raw_bob,inv_smul_smul₀ (by positivity)]

end Multiplier
