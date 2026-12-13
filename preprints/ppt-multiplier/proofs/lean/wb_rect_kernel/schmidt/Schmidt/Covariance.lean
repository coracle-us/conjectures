import Schmidt.Cone
import Schmidt.Twirl

/-!
# Local conjugations, partial transpose and rank-bounded mixtures
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix Finset
open scoped Kronecker

variable {I J : Type} [Fintype I] {r : ℕ} {X : Op I}

theorem conjugate_pure (U V M : Sq I) :
    conjugate (U ⊗ₖ V) (pureOp M) = pureOp (U * M * Vᵀ) := by
  have he : (U ⊗ₖ V) *ᵥ vector M = vector (U * M * Vᵀ) := by
    rw [vector,kronecker_mulVec_vec,vector,transpose_mul,transpose_mul,transpose_transpose,
      Matrix.mul_assoc]
  rw [pureOp,conjugate_apply,mul_vecMulVec,vecMulVec_mul,←star_mulVec,he]
  rfl

theorem conjugate_pt (U V : Sq I) (X : Op I) :
    conjugate (U ⊗ₖ V) (pt X) = pt (conjugate (U ⊗ₖ V.map star) X) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [conjugate_apply,pt_apply,mul_apply,Fintype.sum_prod_type,Finset.sum_mul,
    kronecker_apply,conjTranspose_apply,star_mul',map_apply,star_star]
  refine sum_congr rfl fun _ _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Bound.local_action (h : Bound r X) (U V : Sq I) :
    Bound r (conjugate (U ⊗ₖ V) X) := by
  induction h with
  | ket M hr =>
    rw [conjugate_pure]
    exact .ket _ ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hr))
  | add _ _ i j => rw [map_add]; exact .add i j
  | scale hc _ i => rw [map_smul]; exact .scale hc i

theorem Bound.pt_action (h : Bound r (pt X)) (U V : Sq I) :
    Bound r (pt (conjugate (U ⊗ₖ V) X)) := by
  have he := conjugate_pt U V (pt X)
  rw [pt_pt] at he
  rw [he,pt_pt]
  exact h.local_action _ _

theorem factor_one (M : Sq I) (h : M.rank ≤ 1) :
    ∃ U : Matrix I (Fin 1) ℂ, ∃ V : Matrix (Fin 1) I ℂ, U * V = M := by
  classical
  by_cases he : M.rank = 1
  · exact Rect.rank_factor _ he
  obtain ⟨U,V,hv⟩ := Rect.rank_factor M (show M.rank = 0 by omega)
  refine ⟨0,0,?_⟩
  rw [←hv]
  ext
  simp [mul_apply]

theorem pt_pure_one (M : Sq I) (h : M.rank ≤ 1) : Bound 1 (pt (pureOp M)) := by
  obtain ⟨U,V,rfl⟩ := factor_one M h
  have he : pt (pureOp (U * V)) = pureOp (U * V.map star) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [pt_apply,pure_apply,mul_apply,star_mul']
    ring
  rw [he]
  exact .ket _ ((rank_mul_le_left _ _).trans
    ((rank_le_card_width _).trans (Fintype.card_fin 1).le))

theorem Bound.transpose (h : Bound 1 X) : Bound 1 (pt X) := by
  induction h with
  | ket M hr => exact pt_pure_one M hr
  | add _ _ i j => rw [map_add]; exact .add i j
  | scale hc _ i => rw [map_smul]; exact .scale hc i

theorem separable_pt : Bound 1 (pt X) ↔ Bound 1 X :=
  ⟨fun h => by simpa using h.transpose,Bound.transpose⟩

variable [Fintype J] [DecidableEq I] [DecidableEq J] {Y Z : Op (I × J)}

theorem Bound.orbit (h : Bound r Y) (hz : Z ∈ convexHull ℝ (Schmidt.orbit Y)) :
    Bound r Z := by
  refine convexHull_min (t := {W | Bound r W}) ?_ (Bound.convex _) hz
  rintro _ ⟨⟨U,V⟩,_,rfl⟩
  exact h.local_action _ _

theorem Bound.orbit_pt (h : Bound r (pt Y)) (hz : Z ∈ convexHull ℝ (Schmidt.orbit Y)) :
    Bound r (pt Z) := by
  have hc : Convex ℝ {W : Op (I × J) | Bound r (pt W)} := by
    intro A ha B hb u v hu hv _
    change Bound r (pt (u • A + v • B))
    rw [map_add,map_smul,map_smul]
    exact .add (.scale hu ha) (.scale hv hb)
  refine convexHull_min ?_ hc hz
  rintro _ ⟨⟨U,V⟩,_,rfl⟩
  exact h.pt_action _ _

end Schmidt
