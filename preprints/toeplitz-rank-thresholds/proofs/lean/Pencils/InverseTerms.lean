import Pencils.InverseModel
import Pencils.InverseImage

/-! The change of basis preserves the set of all possible representation lengths. -/
noncomputable section
namespace Pencils
open Matrix Finset
open scoped ComplexOrder ComplexConjugate

variable {ι : Type} [Fintype ι]

def CircleTerms (m : ι → ℕ) (T : Matrix (Grid m) (Grid m) ℂ) (n : ℕ) : Prop :=
  ∃ (a : Fin n → ℝ) (ζ : Fin n → ι → ℂ),
    (∀ t, 0 < a t) ∧ (∀ t i, ‖ζ t i‖ = 1) ∧
    ∀ x y, T x y = ∑ t, (a t : ℂ) * evalPhase m (ζ t) x * conj (evalPhase m (ζ t) y)

def CircleSum (m : ι → ℕ) (T : Matrix (Grid m) (Grid m) ℂ) : Prop :=
  ∃ n : ℕ, CircleTerms m T n

namespace Cayley

variable [DecidableEq ι] {m : ι → ℕ} {R : Matrix (Grid m) (Grid m) ℝ} {n : ℕ}

theorem forward_formula {a : Fin n → ℝ} {u v : Fin n → ι → ℝ}
    (huv : ∀ t i, u t i ≠ 0 ∨ v t i ≠ 0)
    (he : ∀ x y, R x y = ∑ t, a t * evalReal m (u t) (v t) x * evalReal m (u t) (v t) y)
    (x y : Grid m) :
    forward R x y = ∑ t, ((a t * Complex.normSq (weight m (u t) (v t)) : ℝ) : ℂ) *
      evalPhase m (fun i ↦ ratio (u t i) (v t i)) x *
      conj (evalPhase m (fun i ↦ ratio (u t i) (v t i)) y) := by
  rw [forward,extend_sum he,map_sum,Matrix.sum_apply]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [map_smul,push_real_atom m (huv t),Matrix.smul_apply,Matrix.smul_apply,
    outer_apply,smul_eq_mul,smul_eq_mul,Complex.ofReal_mul]
  ring

theorem forward_terms (h : RealTerms m R n) : CircleTerms m (forward R) n := by
  obtain ⟨a,u,v,ha,huv,he⟩ := h
  exact ⟨fun t ↦ a t * Complex.normSq (weight m (u t) (v t)),
    fun t i ↦ ratio (u t i) (v t i),
    fun t ↦ mul_pos (ha t) (Complex.normSq_pos.mpr (weight_ne m (huv t))),
    fun t i ↦ unit_ratio (huv t i),forward_formula huv he⟩

theorem backward_terms (h : CircleTerms m (forward R) n) : RealTerms m R n := by
  obtain ⟨a,ζ,ha,hζ,he⟩ := h
  choose u v huv hz using fun t i ↦ lift_unit (hζ t i)
  let c := fun t ↦ Complex.normSq (weight m (u t) (v t))
  have hc (t : Fin n) : 0 < c t := Complex.normSq_pos.mpr (weight_ne m (huv t))
  let b := fun t ↦ a t / c t
  let S : Matrix (Grid m) (Grid m) ℝ :=
    Matrix.of fun x y ↦ ∑ t, b t * evalReal m (u t) (v t) x * evalReal m (u t) (v t) y
  have hs : ∀ x y, S x y = ∑ t, b t * evalReal m (u t) (v t) x * evalReal m (u t) (v t) y :=
    fun _ _ ↦ rfl
  have hR : R = S := by
    apply forward_injective
    ext x y
    rw [he,forward_formula huv hs]
    refine sum_congr rfl fun t _ ↦ ?_
    have wt : b t * Complex.normSq (weight m (u t) (v t)) = a t :=
      div_mul_cancel₀ _ (hc t).ne'
    rw [wt,show (fun i ↦ ratio (u t i) (v t i)) = ζ t from funext (hz t)]
  rw [hR]
  exact ⟨b,u,v,fun t ↦ div_pos (ha t) (hc t),huv,hs⟩

theorem forward_terms_iff : CircleTerms m (forward R) n ↔ RealTerms m R n :=
  ⟨backward_terms,forward_terms⟩

theorem forward_sum_iff : CircleSum m (forward R) ↔ RealSum m R :=
  exists_congr fun _ ↦ forward_terms_iff

theorem forward_atoms_iff : CircleAtoms m (forward R) ↔ RealAtoms m R := by
  change CircleTerms m (forward R) (forward R).rank ↔ RealTerms m R R.rank
  rw [forward_rank,forward_terms_iff]

end Cayley
end Pencils
