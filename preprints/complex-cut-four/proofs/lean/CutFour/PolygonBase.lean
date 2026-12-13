import CutFour.PolygonFibers

/-! # A connected base forces at least one preconnected fiber

When all fibers are disconnected, the index of the strictly shortest edge
is locally constant, hence constant.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutPolygon
open scoped Matrix ComplexConjugate
noncomputable section

theorem spread {E : Type} [TopologicalSpace E] {S P : Set E}
    (hs : IsPreconnected S) (hp : IsClosed P) (hne : (S ∩ P).Nonempty)
    (hop : ∀ x ∈ S, x ∈ P → ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ S ∩ U ⊆ P) : S ⊆ P := by
  let V := interior (Sᶜ ∪ P)
  have hv (x) (hx : x ∈ S) (hx' : x ∈ P) : x ∈ V := by
    obtain ⟨U,hu,hxu,he⟩ := hop x hx hx'
    apply mem_interior.mpr
    refine ⟨U,?_,hu,hxu⟩
    intro y hy
    by_cases hys : y ∈ S
    · exact Or.inr (he ⟨hys,hy⟩)
    · exact Or.inl hys
  have hcov : S ⊆ V ∪ Pᶜ := by
    intro x hx
    by_cases hp' : x ∈ P
    · exact Or.inl (hv _ hx hp')
    · exact Or.inr hp'
  obtain ⟨x,hxs,hxp⟩ := hne
  intro y hy
  by_contra h
  obtain ⟨z,hzs,hzv,hzp⟩ := hs V Pᶜ isOpen_interior hp.isOpen_compl hcov
    ⟨x,hxs,hv _ hxs hxp⟩ ⟨y,hy,h⟩
  exact hzp (Or.resolve_left (show z ∈ Sᶜ ∪ P from interior_subset hzv) (fun h ↦ h hzs))

theorem torus_one : (fun _ : Fin 4 ↦ (1 : ℂ)) ∈ torus := fun _ ↦ norm_one

def NoFixedShortest (f : Vec → Vec) : Prop :=
  ∀ h : Fin 4, ∃ x ∈ torus, ∃ i, i ≠ h ∧ ‖f x i‖ ≤ ‖f x h‖

private theorem strict_short {p : Vec} {j : Fin 4} (hd : ¬ IsPreconnected (fiber p))
    (hm : ∀ i, ‖p j‖ ≤ ‖p i‖) (i : Fin 4) (hij : i ≠ j) : ‖p j‖ < ‖p i‖ := by
  have he : j = order p 0 := by
    by_contra hj
    exact (hm _).not_gt (unique_shortest _ hd _ hj)
  subst j
  exact unique_shortest _ hd _ hij

theorem preconnected_fiber {f : Vec → Vec} (hf : Continuous f) (hs : NoFixedShortest f) :
    ∃ x ∈ torus, IsPreconnected (fiber (f x)) := by
  by_contra h
  have hd (x) (hx : x ∈ torus) : ¬ IsPreconnected (fiber (f x)) := fun he ↦ h ⟨x,hx,he⟩
  let u : Vec := fun _ ↦ 1
  let j := order (f u) 0
  let P : Set Vec := {x | ∀ i, ‖f x j‖ ≤ ‖f x i‖}
  let U : Set Vec := {x | ∀ i, i ≠ j → ‖f x j‖ < ‖f x i‖}
  have hp : IsClosed P := by
    simp only [P,Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop)
  have hu : IsOpen U := by
    simp only [U,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (by fun_prop) (by fun_prop)
  have hup : U ⊆ P := by
    intro x hx i
    by_cases he : i = j
    · rw [he]
    exact (hx _ he).le
  have hj : u ∈ P := by
    intro i
    obtain ⟨k,rfl⟩ := (order (f u)).surjective i
    exact sorted _ (Fin.zero_le k)
  have hall : torus ⊆ P := spread torus_preconnected hp ⟨u,torus_one,hj⟩
    (fun x hx hxp ↦ ⟨U,hu,strict_short (hd x hx) hxp,fun _ hv ↦ hup hv.2⟩)
  obtain ⟨x,hx,i,hij,hi⟩ := hs j
  exact hi.not_gt (strict_short (hd x hx) (hall hx) _ hij)

end
end CutPolygon
