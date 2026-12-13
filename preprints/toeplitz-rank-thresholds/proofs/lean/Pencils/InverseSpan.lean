import Pencils.ToeplitzDistinct

/-! Affine real evaluation projectors span the complex Hankel space. -/
noncomputable section
namespace Pencils.Cayley
open Matrix Finset
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] {m : ι → ℕ}

def affine (m : ι → ℕ) (v : ι → ℝ) := outer (vector m 1 v)

def realTable (m : ι → ℕ) (v : ι → ℝ) (p : Grid m × Grid m) : ℂ := affine m v p.1 p.2

def realTables (m : ι → ℕ) : Submodule ℂ (Grid m × Grid m → ℂ) :=
  Submodule.span ℂ (Set.range (realTable m))

theorem realTable_apply (v : ι → ℝ) (x y : Grid m) :
    realTable m v (x,y) = ((∏ i, v i ^ ((x i).val + (y i).val) : ℝ) : ℂ) := by
  simp only [realTable,affine,outer_apply,vector,evalReal,Pi.one_apply,one_pow,one_mul,
    Complex.conj_ofReal,← Complex.ofReal_mul,← prod_mul_distrib,pow_add]

theorem realTable_product (u v : ι → ℝ) : ∃ w, realTable m w = realTable m u * realTable m v := by
  refine ⟨u * v,?_⟩
  ext ⟨x,y⟩
  simp only [Pi.mul_apply,realTable_apply,mul_pow,prod_mul_distrib,Complex.ofReal_mul]

theorem realTable_one : 1 ∈ realTables m := by
  apply Submodule.subset_span
  refine ⟨1,?_⟩
  funext p
  rcases p with ⟨x,y⟩
  simp [realTable_apply]

variable [DecidableEq ι]

theorem same_sum {x y z w : Grid m}
    (h : ∀ v, realTable m v (x,y) = realTable m v (z,w)) (i : ι) :
    (x i).val + (y i).val = (z i).val + (w i).val := by
  let v := fun j : ι ↦ if j = i then (2:ℝ) else 1
  have probe (u t : Grid m) : realTable m v (u,t) = ((2 ^ ((u i).val + (t i).val) : ℝ) : ℂ) := by
    rw [realTable_apply,prod_eq_single i]
    · simp [v]
    · intro j _ hj
      simp [v,hj]
    · simp
  have he := h v
  rw [probe,probe] at he
  exact (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective (Complex.ofReal_injective he)

theorem hankel_span {M : Mat m} (h : ComplexHankel m M) :
    M ∈ Submodule.span ℂ (Set.range (affine m)) := by
  have hf : (fun p : Grid m × Grid m ↦ M p.1 p.2) ∈ realTables m := by
    apply finite_interpolation _ realTable_one (span_pointwise_closed _ realTable_product)
    rintro ⟨x,y⟩ ⟨z,w⟩ he
    exact h x y z w (same_sum fun v ↦ he (realTable m v) (Submodule.subset_span ⟨v,rfl⟩))
  let V := Submodule.span ℂ (Set.range (affine m))
  suffices hs : ∀ f ∈ realTables m, matrixOf f ∈ V from hs _ hf
  intro f hmem
  induction hmem using Submodule.span_induction with
  | mem f h =>
    obtain ⟨v,rfl⟩ := h
    exact Submodule.subset_span ⟨v,rfl⟩
  | zero => exact V.zero_mem
  | add f g _ _ ih ik => exact V.add_mem ih ik
  | smul c f _ ih => exact V.smul_mem c ih

end Pencils.Cayley
