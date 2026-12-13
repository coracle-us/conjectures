import CutFour.PolygonCoordinates
import CutFour.PolygonRigidity

/-! # Joining the four triangle choices over a common annulus

Weak orientation inequalities give compact sectors. Projecting a sector to its
complex resultant gives a whole annulus, with connected fibers by the signed
triangle lemma. At the outer radius the shorter pair can be flattened. At the
inner radius the longer pair can be flattened, also when the radius is zero.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutPolygon
open scoped ComplexConjugate
noncomputable section

def sector (p q : Pair) (s t : Bool) : Set Quad :=
  {z | z ∈ closedQuad p q ∧ oriented p s z.1 ∧ oriented q t z.2}

def strip (p q : Pair) (t : Bool) : Set Quad :=
  {z | z ∈ closedQuad p q ∧ oriented q t z.2}

def resultant (p : Pair) (z : Quad) := total p z.1

theorem sector_compact (p q : Pair) (s t : Bool) : IsCompact (sector p q s t) := by
  have hc : IsCompact (closedQuad p q) := by
    apply (circles_compact.prod circles_compact).inter_right
    exact isClosed_eq (by unfold total; fun_prop) (by unfold total; fun_prop)
  have h₁ : IsClosed {z : Quad | oriented p s z.1} := by
    unfold oriented
    apply side_closed
    unfold total
    fun_prop
  have h₂ : IsClosed {z : Quad | oriented q t z.2} := by
    unfold oriented
    apply side_closed
    unfold total
    fun_prop
  exact hc.inter_right (h₁.inter h₂)

theorem sector_image {p q : Pair} (hlo : low p ≤ low q) (hhi : high p ≤ high q) (s t : Bool) :
    resultant p '' sector p q s t = {u : ℂ | low q ≤ ‖u‖ ∧ ‖u‖ ≤ high p} := by
  ext u
  constructor
  · rintro ⟨z,⟨⟨hz,he⟩,_,_⟩,rfl⟩
    exact ⟨by rw [resultant,he]; exact (bounds q hz.2).1, (bounds p hz.1).2⟩
  · rintro ⟨hl,hu⟩
    obtain ⟨x,hx,ex,hs⟩ := oriented_exists p s u (hlo.trans hl) hu
    obtain ⟨y,hy,ey,ht⟩ := oriented_exists q t u hl (hu.trans hhi)
    exact ⟨(x,y),⟨⟨⟨hx,hy⟩,ex.trans ey.symm⟩,hs,ht⟩,ex⟩

theorem sector_preconnected {p q : Pair} (hlo : low p ≤ low q) (hhi : high p ≤ high q)
    (s t : Bool) : IsPreconnected (sector p q s t) := by
  apply compact_projection (f := resultant p) (sector_compact _ _ _ _)
  · unfold resultant total
    fun_prop
  · rw [sector_image hlo hhi]
    exact annulus_preconnected (abs_nonneg _)
  · intro u
    have he : {z | z ∈ sector p q s t ∧ resultant p z = u} =
        triangle p s u ×ˢ triangle q t u := by
      ext z
      constructor
      · rintro ⟨⟨⟨hz,ez⟩,hs,ht⟩,hu⟩
        exact ⟨⟨hz.1,hu,hs⟩,⟨hz.2,ez.symm.trans hu,ht⟩⟩
      · rintro ⟨⟨hx,ex,hs⟩,⟨hy,ey,ht⟩⟩
        exact ⟨⟨⟨⟨hx,hy⟩,ex.trans ey.symm⟩,hs,ht⟩,ex⟩
    rw [he]
    exact (triangle_preconnected _ _ _).prod (triangle_preconnected _ _ _)

private theorem strip_eq (p q : Pair) (t : Bool) :
    strip p q t = sector p q false t ∪ sector p q true t := by
  ext z
  constructor
  · rintro ⟨hz,ht⟩
    obtain ⟨s,hs⟩ := side_exists (p.1 * z.1.1 * conj (total p z.1))
    cases s
    · exact Or.inl ⟨hz,hs,ht⟩
    · exact Or.inr ⟨hz,hs,ht⟩
  · rintro (⟨hz,_,ht⟩ | ⟨hz,_,ht⟩) <;> exact ⟨hz,ht⟩

private theorem quad_eq (p q : Pair) :
    closedQuad p q = strip p q false ∪ strip p q true := by
  ext z
  constructor
  · intro hz
    obtain ⟨t,ht⟩ := side_exists (q.1 * z.2.1 * conj (total q z.2))
    cases t
    · exact Or.inl ⟨hz,ht⟩
    · exact Or.inr ⟨hz,ht⟩
  · rintro (⟨hz,_⟩ | ⟨hz,_⟩) <;> exact hz

theorem strip_preconnected {p q : Pair} (hlo : low p ≤ low q) (hhi : high p ≤ high q)
    (hr : low q ≤ high p) (t : Bool) : IsPreconnected (strip p q t) := by
  obtain ⟨x,hx,hx₁,hx₂⟩ := parallel p
  have he : ‖total p x‖ = high p := by
    rw [total, hx₁, hx₂, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), high]
  obtain ⟨y,hy,ey,ht⟩ := oriented_exists q t (total p x) (hr.trans_eq he.symm) (he.trans_le hhi)
  have hs (s : Bool) : oriented p s x := by
    cases s <;> simp [oriented,side,total,hx₁,hx₂]
  have hz : (x,y) ∈ closedQuad p q := ⟨⟨hx,hy⟩,ey.symm⟩
  rw [strip_eq]
  exact IsPreconnected.union (x,y) ⟨hz,hs false,ht⟩ ⟨hz,hs true,ht⟩
    (sector_preconnected hlo hhi _ _) (sector_preconnected hlo hhi _ _)

theorem quad_preconnected {p q : Pair} (hlo : low p ≤ low q) (hhi : high p ≤ high q)
    (hr : low q ≤ high p) : IsPreconnected (closedQuad p q) := by
  obtain ⟨y,hy,hy₁,hy₂⟩ := opposite q
  have he : ‖total q y‖ = low q := by
    rw [total,hy₁,hy₂,add_comm,← sub_eq_add_neg,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,low]
  obtain ⟨x,hx,ex⟩ := triangle_exists p (total q y) (hlo.trans_eq he.symm) (he.trans_le hr)
  have ht (t : Bool) : oriented q t y := by
    cases t <;> simp [oriented,side,total,hy₁,hy₂]
  have hz : (x,y) ∈ closedQuad p q := ⟨⟨hx,hy⟩,ex⟩
  rw [quad_eq]
  exact IsPreconnected.union (x,y) ⟨hz,ht false⟩ ⟨hz,ht true⟩
    (strip_preconnected hlo hhi hr _) (strip_preconnected hlo hhi hr _)

end
end CutPolygon
