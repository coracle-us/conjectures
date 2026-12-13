import Rect.Arithmetic
import Rect.Matching
import Rect.Reflection

/-!
# The frame criterion in all positive dimensions

Descend in the sum of the dimensions. Lower and upper directions
descend together, retaining the adjoint property for the upper one.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Rect

variable {a b r : ℕ}

def Criterion (a b r : ℕ) : Prop :=
  (Feasible a b r → Admissible a b r) ∧ (Admissible a b r → Isometric a b r)

theorem Criterion.swap (h : Criterion a b r) (ha : 0 < a) (hb : 0 < b) :
    Criterion b a r :=
  ⟨fun hf => admissible_symm.mp (h.1 (hf.swap hb ha)),
   fun ht => (h.2 (admissible_symm.mp ht)).swap ha hb⟩

theorem criterion_sorted (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (ih : ∀ u v : ℕ, u+v < a+b → 0 < u → 0 < v → Criterion u v r) :
    Criterion a b r := by
  by_cases hw : b ≤ r*a
  · by_cases he : b = r*a
    · exact ⟨fun _ => admissible_edge he,fun _ => isometric_edge ha he⟩
    by_cases hm : a+b ≤ r*a
    · exact ⟨fun _ => admissible_bulk hab hm,fun _ => isometric_bulk ha hab hm⟩
    let c := r*a-b
    have hc : 0 < c := by unfold c; omega
    have hs : b+c = r*a := by unfold c; omega
    have hsmall := ih a c (by omega) ha hc
    exact ⟨fun hf => (admissible_shift hs).mpr (hsmall.1 (hf.reflect ha hs)),
      fun ht => (hsmall.2 ((admissible_shift hs).mp ht)).reflect ha (by omega)⟩
  · exact ⟨fun hf => (hw hf.width).elim,fun ht => (hw (ht.width ha hb)).elim⟩

theorem criterion {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) : Criterion a b r := by
  rcases le_total a b with hab|hba
  · exact criterion_sorted ha hb hab fun _ _ _ hu hv => criterion hu hv
  · exact (criterion_sorted hb ha hba (r := r) fun _ _ _ hu hv => criterion hu hv).swap hb ha
termination_by a+b
decreasing_by all_goals omega

theorem feasible_iff (ha : 0 < a) (hb : 0 < b) :
    Feasible a b r ↔ Admissible a b r :=
  ⟨(criterion ha hb).1,fun h => ((criterion ha hb).2 h).feasible⟩

theorem isometric_iff (ha : 0 < a) (hb : 0 < b) :
    Isometric a b r ↔ Admissible a b r :=
  ⟨fun h => (feasible_iff ha hb).mp h.feasible,(criterion ha hb).2⟩

theorem isometric_threshold (ha : 0 < a) (hb : 0 < b) : Isometric a b (threshold a b) :=
  (isometric_iff ha hb).mpr ((threshold_le ha hb).mp le_rfl)

end Rect
