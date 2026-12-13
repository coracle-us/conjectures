import CutFour.Shape

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
namespace CutFour

/-- Both real components of every unobserved complex entry are free. -/
def bump (i j : N) (z : ℂ) : Big :=
  Matrix.single (false,i) (true,j) z + Matrix.single (true,j) (false,i) (star z)

variable {i j : N} {z : ℂ} {Z : Big}

theorem bump_diag (p : J) : bump i j z p p = 0 := by
  obtain ⟨b,k⟩ := p
  cases b <;> simp [bump]

theorem bump_shape (hne : i ≠ j) (z : ℂ) : bump i j z ∈ shape := by
  refine ⟨?_,fun _ => bump_diag _ |>.trans (bump_diag _).symm,?_,?_⟩
  · unfold Matrix.IsHermitian bump
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_single,Matrix.conjTranspose_single,
      star_star,add_comm]
  · intro k l
    simp [bump]
  · have h (k : N) : bump i j z (false,k) (true,k) = 0 := by
      by_cases h' : i = k
      · subst k; simp [bump, Ne.symm hne]
      simp [bump,h']
    exact fun k l => (h k).trans (h l).symm

theorem hidden (hj : j ≠ 0) (k : Fin 4) : (true,j) ≠ pick k := by
  fin_cases k <;> simp [pick,hj]

theorem bump_zero (hj : j ≠ 0) : project (bump i j z) = 0 := by
  ext a b
  change bump i j z (pick a) (pick b) = 0
  rw [bump,Matrix.add_apply,Matrix.single_apply,Matrix.single_apply,
    if_neg (fun h => hidden hj b h.2),if_neg (fun h => hidden hj a h.1),add_zero]

theorem sparse_of_trace (hz : Z.IsHermitian) (h : ∀ X ∈ shape,
    project X = 0 → mass X = 0 → (Z * X).trace.re = 0) : Sparse Z := by
  intro i j hij hj
  let z := Z (false,i) (true,j)
  have hm : mass (bump i j z) = 0 := by
    change (bump i j z anchor anchor).re = 0
    rw [bump_diag, Complex.zero_re]
  have he := h _ (bump_shape hij z) (bump_zero hj) hm
  rw [Matrix.trace_mul_comm,bump,Matrix.add_mul,Matrix.trace_add,
    Matrix.trace_single_mul, Matrix.trace_single_mul,smul_eq_mul,smul_eq_mul,
    ← hz.apply (true,j) (false,i)] at he
  change (z * conj z + conj z * z).re = 0 at he
  rw [mul_comm (conj z),Complex.mul_conj, Complex.add_re, Complex.ofReal_re] at he
  exact Complex.normSq_eq_zero.mp (by change Complex.normSq z = 0; linarith)

end CutFour

