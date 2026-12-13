import Pencils.InverseSpan

/-! The congruence sends the whole Hankel space into the Toeplitz space. -/
noncomputable section
namespace Pencils.Cayley
open Matrix Finset
open scoped ComplexOrder ComplexConjugate MatrixOrder

theorem same_powers {z : ℂ} (hz : ‖z‖ = 1) {a b c d : ℕ} (h : a+d = c+b) :
    z^a * conj (z^b) = z^c * conj (z^d) := by
  have he (n : ℕ) : z^n * conj (z^n) = 1 := by
    rw [map_pow,← mul_pow,unit_cancel hz,one_pow]
  calc
    _ = z^(a+d) * conj (z^(b+d)) := by
      rw [pow_add,pow_add,map_mul,mul_mul_mul_comm,he,mul_one]
    _ = z^(c+b) * conj (z^(d+b)) := by rw [h,add_comm b d]
    _ = _ := by rw [pow_add,pow_add,map_mul,mul_mul_mul_comm,he,mul_one]

variable {ι : Type} [Fintype ι] {m : ι → ℕ}

theorem phase_toeplitz (m : ι → ℕ) {ζ : ι → ℂ} (hz : ∀ i, ‖ζ i‖ = 1) :
    MatrixToeplitz m (outer (evalPhase m ζ)) := by
  intro x y z w h
  simp only [outer_apply,evalPhase,map_prod,← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ same_powers (hz i) (h i)

variable [DecidableEq ι]

theorem push_hankel {M : Mat m} (h : ComplexHankel m M) :
    MatrixToeplitz m (push (change m) M) := by
  have ht := hankel_span h
  clear h
  induction ht using Submodule.span_induction with
  | mem M h =>
    obtain ⟨v,rfl⟩ := h
    have huv (i : ι) : (1 : ι → ℝ) i ≠ 0 ∨ v i ≠ 0 := Or.inl one_ne_zero
    rw [affine,push_real_atom m huv]
    intro x y z w h
    rw [Matrix.smul_apply,Matrix.smul_apply,
      phase_toeplitz m (fun i ↦ unit_ratio (huv i)) x y z w h]
  | zero =>
    rw [map_zero]
    exact fun _ _ _ _ _ ↦ rfl
  | add M N _ _ ih ik =>
    intro x y z w h
    rw [map_add,Matrix.add_apply,Matrix.add_apply,ih x y z w h,ik x y z w h]
  | smul c M _ ih =>
    intro x y z w h
    rw [map_smul,Matrix.smul_apply,Matrix.smul_apply,ih x y z w h]

theorem extend_psd {J : Type} [Fintype J] [DecidableEq J]
    {R : Matrix J J ℝ} (h : R.PosSemidef) : (extend R).PosSemidef := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [hB,Matrix.star_eq_conjTranspose]
  change ((Bᴴ * B).map Complex.ofRealHom).PosSemidef
  rw [Matrix.map_mul, Matrix.conjTranspose_map (⇑Complex.ofRealHom) (fun x ↦ by simp)]
  exact Matrix.posSemidef_conjTranspose_mul_self _

def forward (R : Matrix (Grid m) (Grid m) ℝ) := push (change m) (extend R)

variable {R : Matrix (Grid m) (Grid m) ℝ}

theorem forward_pos (hp : R.PosSemidef) : (forward R).PosSemidef :=
  push_pos _ (extend_psd hp)

theorem forward_toeplitz (hh : MatrixHankel m R) : MatrixToeplitz m (forward R) :=
  push_hankel (fun x y z w h ↦ congrArg Complex.ofReal (hh x y z w h))

theorem forward_rank (R : Matrix (Grid m) (Grid m) ℝ) : (forward R).rank = R.rank := by
  obtain ⟨P,hP⟩ := inverse m
  rw [← extend_rank R]
  refine le_antisymm (push_rank _ _) ?_
  exact (congrArg Matrix.rank (push_inverse hP (extend R))).ge.trans (push_rank _ _)

theorem forward_injective : Function.Injective (forward (m := m)) := by
  intro R S h
  obtain ⟨P,hP⟩ := inverse m
  have he := congrArg (push P) h
  rw [forward,forward,push_inverse hP,push_inverse hP] at he
  ext x y
  exact Complex.ofReal_injective (congrFun (congrFun he x) y)

end Pencils.Cayley
