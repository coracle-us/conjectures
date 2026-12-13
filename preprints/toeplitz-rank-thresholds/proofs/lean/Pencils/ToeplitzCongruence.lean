import Pencils.ToeplitzReal
import Pencils.ToeplitzTransform

/-! Congruence carries the real evaluation projectors to rescaled phase projectors. -/
noncomputable section
namespace Pencils.Cayley
open Matrix Finset
open scoped ComplexOrder ComplexConjugate

variable {J : Type} [Fintype J]

def push (P : Matrix J J ℂ) : Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ where
  toFun M := P * M * Pᴴ
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem push_apply (P M : Matrix J J ℂ) : push P M = P * M * Pᴴ := rfl

theorem push_outer (P : Matrix J J ℂ) (x : J → ℂ) :
    push P (outer x) = outer (P *ᵥ x) := by
  rw [push_apply,outer,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    Matrix.vecMul_conjTranspose,star_star,outer]

omit [Fintype J] in
theorem outer_scale (z : ℂ) (x : J → ℂ) :
    outer (z • x) = (Complex.normSq z : ℂ) • outer x := by
  ext i j
  rw [outer_apply,Matrix.smul_apply,outer_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,map_mul,← Complex.mul_conj]
  ring

variable {ι : Type} [Fintype ι] {m : ι → ℕ}

theorem real_products (u v : ι → ℝ) {x y z w : Grid m}
    (h : ∀ i, (x i).val + (y i).val = (z i).val + (w i).val) :
    evalReal m u v x * evalReal m u v y = evalReal m u v z * evalReal m u v w := by
  simp only [evalReal,← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  have he : m i - (x i).val + (m i - (y i).val) =
      m i - (z i).val + (m i - (w i).val) := by
    have hi := h i
    omega
  rw [mul_mul_mul_comm,mul_mul_mul_comm (u i ^ (m i - (z i).val)),← pow_add,← pow_add,
    ← pow_add,← pow_add,he,h i]

theorem real_atom_hankel (m : ι → ℕ) (u v : ι → ℝ) :
    ComplexHankel m (outer (vector m u v)) := by
  intro x y z w h
  simp only [outer_apply,vector,Complex.conj_ofReal,← Complex.ofReal_mul,real_products u v h]

variable [DecidableEq ι]

theorem push_real_atom (m : ι → ℕ) {u v : ι → ℝ} (h : ∀ i, u i ≠ 0 ∨ v i ≠ 0) :
    push (change m) (outer (vector m u v)) =
      (Complex.normSq (weight m u v) : ℂ) • outer (evalPhase m (fun i ↦ ratio (u i) (v i))) := by
  rw [push_outer,projective m h,outer_scale]

theorem phase_preimage (m : ι → ℕ) (ζ : Torus ι) :
    ∃ M, ComplexHankel m M ∧ push (change m) M = phase m ζ := by
  choose u v huv hs using fun i ↦ lift_unit (ζ.property i)
  let c := (Complex.normSq (weight m u v) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (weight_ne m huv)).ne'
  refine ⟨c⁻¹ • outer (vector m u v),?_,?_⟩
  · intro x y z w h
    rw [Matrix.smul_apply,Matrix.smul_apply,real_atom_hankel m u v x y z w h]
  · rw [map_smul,push_real_atom m huv,show (fun i ↦ ratio (u i) (v i)) = ζ.val from funext hs,
      inv_smul_smul₀ hc]
    rfl

theorem preimage {T : Mat m} (h : MatrixToeplitz m T) :
    ∃ M, ComplexHankel m M ∧ push (change m) M = T := by
  have ht := toeplitz_span h
  clear h
  induction ht using Submodule.span_induction with
  | mem T h =>
    obtain ⟨ζ,rfl⟩ := h
    exact phase_preimage m ζ
  | zero => exact ⟨0,fun _ _ _ _ _ ↦ rfl,map_zero _⟩
  | add T U _ _ ih ik =>
    obtain ⟨X,hx,rfl⟩ := ih
    obtain ⟨Y,hy,rfl⟩ := ik
    exact ⟨X+Y,fun x y z w h ↦ by rw [Matrix.add_apply,Matrix.add_apply,hx x y z w h,hy x y z w h],
      map_add _ _ _⟩
  | smul t T _ ih =>
    obtain ⟨X,hx,rfl⟩ := ih
    exact ⟨t • X,fun x y z w h ↦ by rw [Matrix.smul_apply,Matrix.smul_apply,hx x y z w h],
      map_smul _ _ _⟩

end Pencils.Cayley
