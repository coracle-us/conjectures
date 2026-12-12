import Continuation

/-!
# Arbitrary-site Schur–Weyl inclusion in every finite local dimension

The spectral theorem reduces the Hermitian case to diagonal matrices
and unitaries. A second affine continuation along the real line reaches
every complex matrix. The finite bicommutant argument then applies.
-/

set_option autoImplicit false
noncomputable section
open Matrix
namespace WBBoundary.Collective

open WBDispersion WBDispersion.Permutations

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

theorem commuting_hermitian {T : Operator ι α} (h : Werner T)
    {A : Square α} (ha : A.IsHermitian) : commutesPower T A := by
  let U := (ha.eigenvectorUnitary : Square α)
  have hu : Uᴴ * U = 1 := ha.eigenvectorUnitary.property.1
  have hv : (star U)ᴴ * star U = 1 := by
    rw [Matrix.star_eq_conjTranspose,conjTranspose_conjTranspose]
    exact ha.eigenvectorUnitary.property.2
  rw [ha.spectral_theorem,Unitary.conjStarAlgAut_apply]
  exact commuting_product (commuting_product (commuting_unitary h hu)
    (commuting_diagonal h _)) (commuting_unitary h hv)

def realPartOp (A : Square α) := (1/2:ℂ) • (A + Aᴴ)
def imagPartOp (A : Square α) := (Complex.I/2) • (Aᴴ - A)

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem hermitian_path (A : Square α) (t : ℝ) :
    (realPartOp A + (t:ℂ) • imagPartOp A).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp only [realPartOp,imagPartOp,Matrix.conjTranspose_apply, Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,star_mul,star_add,star_sub,star_star]
  simp only [Complex.star_def,map_div₀,map_one,map_ofNat,Complex.conj_I,Complex.conj_ofReal]
  ring

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem complex_endpoint (A : Square α) :
    realPartOp A + Complex.I • imagPartOp A = A := by
  have hi : Complex.I * (Complex.I/2) = -(1/2:ℂ) := by
    rw [← mul_div_assoc,Complex.I_mul_I,neg_div]
  rw [realPartOp,imagPartOp,smul_smul,hi]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem commuting_all {T : Operator ι α} (h : Werner T) (A : Square α) :
    commutesPower T A := by
  have he := continue_commuting T (realPartOp A) (imagPartOp A)
    (Set.infinite_range_of_injective Complex.ofReal_injective)
    (by
      rintro _ ⟨t,rfl⟩
      exact commuting_hermitian h (hermitian_path A t))
    Complex.I
  rwa [complex_endpoint] at he

theorem schur_weyl {T : Operator ι α} (h : Werner T) : T ∈ permSpace ι α :=
  tensor_commutant (commuting_all h)

end WBBoundary.Collective
