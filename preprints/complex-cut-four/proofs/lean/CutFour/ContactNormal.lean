import CutFour.ShortModel
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Dual

/-! A reversal-invariant hyperplane cuts the phase torus in an equal-modulus equation. -/

open scoped Matrix ComplexConjugate
open CutShort

namespace CutContact

noncomputable section

variable (G : Matrix (I 2) (I 2) ℂ)

/-- In full rank take the zero equation. In rank three use separation and dimension. -/
theorem normal (hr : 3 ≤ G.rank) :
    ∃ R : I 2 → ℂ, ∀ w, w ∈ LinearMap.range G.mulVecLin ↔ R ⬝ᵥ w = 0 := by
  by_cases h : LinearMap.range G.mulVecLin = ⊤
  · exact ⟨0, fun w ↦ by simp [h]⟩
  obtain ⟨L, hL, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  have he : LinearMap.range G.mulVecLin = LinearMap.ker L := by
    apply Submodule.eq_of_le_of_finrank_le hle
    have hdim := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr hL),
      finrank_top, Module.finrank_self, Module.finrank_pi] at hdim
    have hcard : Fintype.card (I 2) = 4 := by decide
    rw [hcard] at hdim
    change 3 ≤ Module.finrank ℂ (LinearMap.range G.mulVecLin) at hr
    omega
  obtain ⟨R, rfl⟩ := (dotProductEquiv ℂ (I 2)).surjective L
  refine ⟨R, fun w ↦ ?_⟩
  rw [he]
  exact LinearMap.mem_ker

private def rev (p : I 2) : I 2 := (!p.1, p.2.rev)

private theorem involutive_rev : Function.Involutive rev := by
  rintro ⟨i,j⟩
  simp [rev]

/-- Only the two within-block off-diagonals and the equal opposite-block
diagonals enter the reversal identity. -/
private theorem reversal_entry (hh : G.IsHermitian) (ht : Paired G) (p q : I 2) :
    conj (G (rev p) (rev q)) = G p q := by
  rw [← Complex.star_def, hh.apply]
  obtain ⟨hd, he, hx⟩ := ht
  have hy : ∀ i j, G (true,i) (false,i) = G (true,j) (false,j) := by
    intro i j
    rw [← hh.apply (true,i) (false,i), ← hh.apply (true,j) (false,j), hx i j]
  rcases p with ⟨a,i⟩
  rcases q with ⟨b,j⟩
  have hz : Fin.rev (0 : Fin 2) = 1 := rfl
  have ho : Fin.rev (1 : Fin 2) = 0 := rfl
  cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [rev, Bool.not_true, Bool.not_false, hd, he] <;>
    first | rfl | exact hx _ _ | exact hy _ _

private def flip (w : I 2 → ℂ) : I 2 → ℂ := fun p ↦ conj (w (rev p))

private theorem reversal (hh : G.IsHermitian) (ht : Paired G)
    (w : I 2 → ℂ) (hw : w ∈ LinearMap.range G.mulVecLin) :
    flip w ∈ LinearMap.range G.mulVecLin := by
  obtain ⟨v, rfl⟩ := hw
  refine ⟨flip v, ?_⟩
  funext p
  change ∑ q, G p q * conj (v (rev q)) = conj (∑ q, G (rev p) q * v q)
  rw [← Equiv.sum_comp (involutive_rev.toPerm rev) (fun q ↦ G (rev p) q * v q), map_sum]
  apply Finset.sum_congr rfl
  intro q _
  change G p q * conj (v (rev q)) = conj (G (rev p) (rev q) * v (rev q))
  rw [map_mul, reversal_entry G hh ht]

/-- The paired rows with ratio x, allowing arbitrary row amplitudes a and b. -/
def rows (x : Circle) (a b : ℂ) (p : I 2) : ℂ :=
  (if p.2 = 0 then 1 else (x : ℂ)) * (if p.1 then b else a)

/-- Coefficient of one row amplitude in the normal equation. -/
def coeff (R : I 2 → ℂ) (d : Bool) (x : Circle) : ℂ :=
  R (d,0) + R (d,1) * (x : ℂ)

theorem dot_rows (R : I 2 → ℂ) (x : Circle) (a b : ℂ) :
    R ⬝ᵥ rows x a b = coeff R false x * a + coeff R true x * b := by
  simp [rows, coeff, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private theorem flip_rows (x : Circle) (a b : ℂ) :
    (x : ℂ) • flip (rows x a b) = rows x (conj b) (conj a) := by
  have hx : (x : ℂ) * conj (x : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  funext p
  rcases p with ⟨d,i⟩
  have hz : Fin.rev (0 : Fin 2) = 1 := rfl
  have ho : Fin.rev (1 : Fin 2) = 0 := rfl
  cases d <;> fin_cases i <;> simp [flip, rev, rows, hz, ho, ← mul_assoc, hx]

/-- The vector with amplitudes (B,−A) satisfies the normal equation.
Its conjugate reversal gives −A * conj A + B * conj B = 0 after scaling by x.
No choice of a special phase of the normal is required. -/
theorem coeff_norm (hh : G.IsHermitian) (ht : Paired G) (R : I 2 → ℂ)
    (hn : ∀ w, w ∈ LinearMap.range G.mulVecLin ↔ R ⬝ᵥ w = 0) (x : Circle) :
    ‖coeff R false x‖ = ‖coeff R true x‖ := by
  let A := coeff R false x
  let B := coeff R true x
  have h : rows x B (-A) ∈ LinearMap.range G.mulVecLin := by
    rw [hn, dot_rows]
    change A * B + B * -A = 0
    ring
  have h' := (LinearMap.range G.mulVecLin).smul_mem (x : ℂ) (reversal G hh ht _ h)
  rw [flip_rows, hn, dot_rows, map_neg, mul_neg, neg_add_eq_zero] at h'
  change A * conj A = B * conj B at h'
  rw [Complex.mul_conj, Complex.mul_conj, Complex.ofReal_inj,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h'
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

end
end CutContact
