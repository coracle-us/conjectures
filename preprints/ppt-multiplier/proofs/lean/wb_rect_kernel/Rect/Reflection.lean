import Rect.Frame
import Mathlib.Tactic.LinearCombination

/-!
# Reflection in the stacked dimension

The complement of C D is an idempotent with trace r a − b. Its splitting
preserves the adjoint property whenever the original frame has it.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Rect
open Matrix

variable {a b c r : ℕ}

theorem complement_ratio (ha : 0 < a) (h : b+c = r*a) :
    (r:ℂ) - (b:ℂ)/a = (c:ℂ)/a := by
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have he : (b:ℂ) + c = (r:ℂ)*a := by exact_mod_cast h
  field_simp
  linear_combination -he

theorem Frame.reflect {C : Stack a b r} {D : Dual a b r}
    (h : Frame C D) (ha : 0 < a) (hs : b+c = r*a) :
    ∃ U : Stack a c r, ∃ V : Dual a c r,
      Frame U V ∧ (D = Cᴴ → V = Uᴴ) := by
  let E : Bip r a := 1 - C * D
  have he : E * E = E := by
    unfold E
    rw [sub_mul,one_mul,mul_sub,mul_one,Matrix.mul_assoc,←Matrix.mul_assoc D C D,
      h.right,Matrix.one_mul,sub_self,sub_zero]
  have ht : E.trace = c := by
    unfold E
    rw [trace_sub,trace_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
        trace_mul_comm,h.right,trace_one,Fintype.card_fin,←hs,Nat.cast_add,add_sub_cancel_left]
  obtain ⟨U,V,hu,hv,hadj⟩ := split_by_trace he ht
  refine ⟨U,V,⟨hv,?_⟩,?_⟩
  · rw [hu]
    unfold E
    rw [second_sub,second_one,h.left,←sub_smul,complement_ratio ha hs]
  · intro hd
    exact hadj (by simp [E,hd,conjTranspose_mul])

theorem Feasible.reflect (h : Feasible a b r) (ha : 0 < a) (hs : b+c = r*a) :
    Feasible a c r := by
  obtain ⟨_,_,hf⟩ := h
  obtain ⟨U,V,hu,_⟩ := hf.reflect ha hs
  exact ⟨U,V,hu⟩

theorem Isometric.reflect (h : Isometric a b r) (ha : 0 < a) (hs : b+c = r*a) :
    Isometric a c r := by
  obtain ⟨C,hf⟩ := h
  obtain ⟨U,V,hu,hv⟩ := hf.reflect ha hs
  exact ⟨U,hv rfl ▸ hu⟩

theorem isometric_edge (ha : 0 < a) (hs : b = r*a) : Isometric a b r := by
  have ht : (1 : Bip r a).trace = b := by
    rw [trace_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hs]
  obtain ⟨U,V,hu,hv,hadj⟩ := split_by_trace (one_mul (1 : Bip r a)) ht
  have he : (b:ℂ)/a = r := by
    rw [hs,Nat.cast_mul,mul_div_cancel_right₀ _ (by exact_mod_cast ha.ne')]
  refine ⟨U,?_⟩
  rw [←hadj (by simp)]
  exact ⟨hv,by rw [hu,second_one,he]⟩

end Rect
