import GaugeParity

/-! # Sufficient decompositions in the physical separable cone -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

variable {β ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {l : ℝ} {B : (ι → Fin 3) → Lab β}

theorem add_slack {D : Lab β} (hs : (l • (1 : Lab β) - D).PosSemidef)
    (hx : Separable (D ⊗ₖ (1 : Singles ι) + body B)) :
    Separable (state l B) := by
  have hh := (Separable.identity (ι := ι) hs).add hx
  rwa [← add_assoc,← add_kronecker,sub_add_cancel,smul_kronecker,one_kronecker_one] at hh

theorem primal {A : (ι → Fin 3) → Lab β}
    (hp : ∀ w, (A w + B w).PosSemidef) (hm : ∀ w, (A w - B w).PosSemidef)
    (hs : (l • (1 : Lab β) - ∑ w, A w).PosSemidef) : Separable (state l B) := by
  apply add_slack hs
  rw [sum_kron,body,← Finset.sum_add_distrib]
  exact Separable.sum (fun w => word_separable (hp w) (hm w) w)

omit [DecidableEq β] in
theorem body_decomposition [Fintype κ] {C : κ → Lab β} {v : κ → ι → Fin 3 → ℝ}
    (he : ∀ w, B w = ∑ j, factor (v j) w • C j) :
    body B = ∑ j, C j ⊗ₖ singletons (fun i => spin (v j i)) := by
  simp only [body,he,sum_kron,smul_kronecker,spin_tensor,kron_sum,kronecker_smul]
  exact Finset.sum_comm

theorem primal_general [Fintype κ] {A C : κ → Lab β} {v : κ → ι → Fin 3 → ℝ}
    (hv : ∀ j, UnitBloch (v j))
    (hp : ∀ j, (A j + C j).PosSemidef) (hm : ∀ j, (A j - C j).PosSemidef)
    (hs : (l • (1 : Lab β) - ∑ j, A j).PosSemidef)
    (he : ∀ w, B w = ∑ j, factor (v j) w • C j) :
    Separable (state l B) := by
  apply add_slack hs
  rw [sum_kron,body_decomposition he,← Finset.sum_add_distrib]
  exact Separable.sum (fun j => conditional_separable (hp j) (hm j) (hv j))

theorem Presents.separable (h : Presents l B) : Separable (state l B) := by
  obtain ⟨κ,_,A,C,v,hv,hp,hm,hs,he⟩ := h
  exact primal_general hv hp hm (by rw [hs,sub_self]; exact PosSemidef.zero) he

omit [DecidableEq ι] in
theorem Presents.neg (h : Presents l B) : Presents l (-B) := by
  obtain ⟨κ,_,A,C,v,hv,hp,hm,hs,he⟩ := h
  refine ⟨κ,inferInstance,A,-C,v,hv,?_,?_,hs,?_⟩
  · intro j
    simpa [sub_eq_add_neg] using hm j
  · intro j
    simpa using hp j
  intro w
  simp [he]

end Bell.Gauge
