import Pencils.ToeplitzPullback

/-! The rescaling of every real atom is strictly positive. No terms are discarded. -/
noncomputable section
namespace Pencils.Cayley
open Matrix Finset
open scoped ComplexOrder ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
  {R : Matrix (Grid m) (Grid m) ℝ} {T : Mat m}

omit [DecidableEq ι] in
theorem extend_sum {N : ℕ} {a : Fin N → ℝ} {u v : Fin N → ι → ℝ}
    (he : ∀ x y, R x y = ∑ t, a t * evalReal m (u t) (v t) x * evalReal m (u t) (v t) y) :
    extend R = ∑ t, (a t : ℂ) • outer (vector m (u t) (v t)) := by
  ext x y
  simp only [extend_apply,he,Complex.ofReal_sum,Complex.ofReal_mul,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,outer_apply,vector,Complex.conj_ofReal,mul_assoc]

theorem transfer_atoms (he : push (change m) (extend R) = T) (hr : R.rank = T.rank)
    (h : RealAtoms m R) : CircleAtoms m T := by
  obtain ⟨a,u,v,ha,huv,hq⟩ := h
  unfold CircleAtoms
  rw [← hr]
  refine ⟨fun t ↦ a t * Complex.normSq (weight m (u t) (v t)),
    fun t i ↦ ratio (u t i) (v t i),
    fun t ↦ mul_pos (ha t) (Complex.normSq_pos.mpr (weight_ne m (huv t))),
    fun t i ↦ unit_ratio (huv t i),?_⟩
  intro x y
  rw [← he,extend_sum hq,map_sum,Matrix.sum_apply]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [map_smul,push_real_atom m (huv t),Matrix.smul_apply,Matrix.smul_apply,
    outer_apply,smul_eq_mul,smul_eq_mul,Complex.ofReal_mul]
  ring

end Pencils.Cayley
