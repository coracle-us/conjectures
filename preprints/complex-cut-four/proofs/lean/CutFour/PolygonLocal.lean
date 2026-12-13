import CutFour.PolygonBase

/-! # Local persistence at a disconnected fiber

Hold the two shorter phases fixed and prescribe the orientation of the remaining
pair. For nearby coefficients the strict annulus inequalities give a completion.
A compact forbidden set misses every such completion near the original point,
because the prescribed completion is unique there.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutPolygon
open scoped Matrix ComplexConjugate
noncomputable section

def pairs (f : Vec → Vec) : Set (Vec × Vec) := {z | z.1 ∈ torus ∧ z.2 ∈ fiber (f z.1)}

theorem pairs_compact {f : Vec → Vec} (hf : Continuous f) : IsCompact (pairs f) := by
  have he : pairs f = (torus ×ˢ torus) ∩ {z : Vec × Vec | star (f z.1) ⬝ᵥ z.2 = 0} := by
    ext z
    exact and_assoc.symm
  rw [he]
  apply (torus_compact.prod torus_compact).inter_right
  apply isClosed_eq _ continuous_const
  simp only [dotProduct,Pi.star_apply,Complex.star_def]
  fun_prop

private theorem choice_closed {f : Vec → Vec} (hf : Continuous f) (e : Perm) (u : Pair)
    (s : Bool) : IsClosed {z : Vec × Vec | choice e u s (f z.1) z.2} := by
  have h₁ : IsClosed {z : Vec × Vec | (split e z.2).1 = u} := by
    apply isClosed_eq _ continuous_const
    unfold split
    fun_prop
  have h₂ : IsClosed {z : Vec × Vec | oriented (right e (f z.1)) s (split e z.2).2} := by
    unfold oriented
    apply side_closed
    unfold total right split
    fun_prop
  exact h₁.inter h₂

private theorem strict_open {f : Vec → Vec} (hf : Continuous f) (e : Perm) :
    IsOpen {x | low (right e (f x)) < low (left e (f x)) ∧
      high (left e (f x)) < high (right e (f x))} := by
  have h₁ : IsOpen {x | low (right e (f x)) < low (left e (f x))} := by
    unfold low left right
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have h₂ : IsOpen {x | high (left e (f x)) < high (right e (f x))} := by
    unfold high left right
    exact isOpen_lt (by fun_prop) (by fun_prop)
  exact h₁.inter h₂

theorem local_avoid {f : Vec → Vec} (hf : Continuous f) {x y : Vec}
    (hd : ¬ IsPreconnected (fiber (f x))) (hy : y ∈ fiber (f x))
    {B : Set (Vec × Vec)} (hb : IsCompact B) (hb' : B ⊆ pairs f) (hxy : (x,y) ∉ B) :
    ∃ U : Set Vec, IsOpen U ∧ x ∈ U ∧ ∀ w ∈ U, ∃ z ∈ fiber (f w), (w,z) ∉ B := by
  let e := order (f x)
  let u := (split e y).1
  let q := right e (f x)
  let v := (split e y).2
  obtain ⟨s,hs⟩ := side_exists (q.1 * v.1 * conj (total q v))
  have hc : choice e u s (f x) y := ⟨rfl,hs⟩
  have hu : u ∈ circles := ((split_closed e (f x) y).mpr hy).1.1
  let D := Prod.fst '' (B ∩ {z : Vec × Vec | choice e u s (f z.1) z.2})
  have hd' : IsClosed D :=
    ((hb.inter_right (choice_closed hf e u s)).image continuous_fst).isClosed
  have hnd : x ∉ D := by
    rintro ⟨⟨a,b⟩,⟨hab,hc'⟩,he⟩
    change a = x at he
    subst a
    have h := choice_unique hd hy hc (hb' hab).2 hc'
    exact hxy (h.symm ▸ hab)
  refine ⟨_, (strict_open hf e).inter hd'.isOpen_compl,
    ⟨⟨strict_low _ hd,strict_high _ hd⟩,hnd⟩, ?_⟩
  rintro w ⟨⟨hlo,hhi⟩,hw⟩
  obtain ⟨z,hz,he⟩ := choice_exists e hu s (f w) hlo.le hhi.le
  exact ⟨z,hz,fun h ↦ hw ⟨(w,z),⟨h,he⟩,rfl⟩⟩

end
end CutPolygon
