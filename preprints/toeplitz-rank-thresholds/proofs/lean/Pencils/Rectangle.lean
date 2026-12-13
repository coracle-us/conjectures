import Pencils.Borders

/-! Half-open rectangles and the two lists of new vectors. -/
noncomputable section
namespace Pencils
open Module Submodule

variable {K H J : Type*} [Field K] [AddCommGroup H] [Module K H]

def rect (K : Type*) [Field K] [Module K H] (g : ℕ → ℕ → J → H) (a b : ℕ) : Submodule K H :=
  Submodule.span K {v | ∃ (p q : ℕ) (h : J), p < a ∧ q < b ∧ g p q h = v}

def east (g : ℕ → ℕ → J → H) (a b : ℕ) : Set H :=
  {v | ∃ (q : ℕ) (h : J), q < b ∧ g a q h = v}

def north (g : ℕ → ℕ → J → H) (a b : ℕ) : Set H :=
  {v | ∃ (p : ℕ) (h : J), p < a ∧ g p b h = v}

variable {a b : ℕ} {g : ℕ → ℕ → J → H}

theorem rect_mem {p q : ℕ} (hp : p < a) (hq : q < b) (h : J) :
    g p q h ∈ rect K g a b := Submodule.subset_span ⟨p,q,h,hp,hq,rfl⟩

theorem east_le : rect K g (a+1) b ≤ rect K g a b ⊔ Submodule.span K (east g a b) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,q,h,hp,hq,rfl⟩
  by_cases he : p=a
  · subst p
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨q,h,hq,rfl⟩)
  exact Submodule.mem_sup_left (rect_mem (by omega) hq h)

theorem north_le : rect K g a (b+1) ≤ rect K g a b ⊔ Submodule.span K (north g a b) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,q,h,hp,hq,rfl⟩
  by_cases he : q=b
  · subst q
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨p,h,hp,rfl⟩)
  exact Submodule.mem_sup_left (rect_mem hp (by omega) h)

theorem border_coordinates [FiniteDimensional K H]
    (hx : finrank K (rect K g a b) + 2 ≤ finrank K (rect K g (a+1) b))
    (hy : finrank K (rect K g a b) + 2 ≤ finrank K (rect K g a (b+1))) :
    ∃ F G : H →ₗ[K] K, rect K g a b ≤ F.ker ∧ rect K g a b ≤ G.ker ∧
      (∃ (q r : ℕ) (h k : J), q < b ∧ r < b ∧ minor F G (g a q h) (g a r k) ≠ 0) ∧
      (∃ (p s : ℕ) (h k : J), p < a ∧ s < a ∧ minor F G (g p b h) (g s b k) ≠ 0) := by
  obtain ⟨F,G,hF,hG,⟨_,⟨q,h,hq,rfl⟩,_,⟨r,k,hr,rfl⟩,hd⟩,⟨_,⟨p,j,hp,rfl⟩,_,⟨s,l,hs,rfl⟩,he⟩⟩ :=
    project_lists (hx.trans (Submodule.finrank_mono east_le)) (hy.trans (Submodule.finrank_mono north_le))
  exact ⟨F,G,hF,hG,⟨q,r,h,k,hq,hr,hd⟩,⟨p,s,j,l,hp,hs,he⟩⟩

end Pencils
