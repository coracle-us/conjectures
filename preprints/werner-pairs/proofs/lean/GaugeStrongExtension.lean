import GaugeStrongSpace

/-! # M. Riesz extension at the smallest identity coefficient -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker Matrix.Norms.L2Operator
namespace Bell.Gauge

variable {β ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β] {B : Coeff β ι}

/-- Every auxiliary input can be repaired by adding an element of the prescribed plane. -/
theorem cone_majorization [Fintype β] (B : Coeff β ι) (x : Space β ι) :
    ∃ y : plane β ι, (y : Space β ι) + x ∈ positiveCone B := by
  let C := -hermList x.2.2
  let M := herm x.2.1
  let r := ∑ w, ‖C w‖
  have hh : ∀ w, (C w).IsHermitian := fun _ => (herm_self _).neg
  have hp := feasible_upper hh
  have hm : (‖M‖ • (1 : Lab β) + M).PosSemidef := norm_plus (herm_self _)
  refine ⟨⟨axis (r+‖M‖-x.1.1) (-x.1.2),axis_mem _ _⟩,?_⟩
  change Separable (state ((r+‖M‖-x.1.1)+x.1.1)
    (((-x.1.2)+x.1.2) • B - hermList (0+x.2.2)) + herm (0+x.2.1) ⊗ₖ (1 : Singles ι))
  rw [sub_add_cancel,neg_add_cancel,zero_smul,zero_add,zero_add,zero_sub,state_shift]
  exact hp.add (Separable.identity hm)

variable [Fintype β] [Nonempty β] [Nonempty ι]

theorem plane_positive (hb : ∀ w, (B w).IsHermitian) {l t : ℝ}
    (hs : Separable (state l (t • B))) : 0 ≤ l - t*mu B := by
  rw [sub_nonneg]
  rcases lt_or_ge 0 t with ht|ht
  · have h := scale_pos hs (inv_pos.mpr ht).le
    rw [inv_smul_smul₀ ht.ne'] at h
    exact (le_inv_mul_iff₀ ht).mp ((mu_le hb).mp h)
  exact (mul_nonpos_of_nonpos_of_nonneg ht (mu_nonnegative hb)).trans (nonnegative_budget hs)

theorem extension (hb : ∀ w, (B w).IsHermitian) :
    ∃ g : Space β ι →ₗ[ℝ] ℝ,
      (∀ l t : ℝ, g (axis l t) = l - t*mu B) ∧
      ∀ x, Separable (realize B x) → 0 ≤ g x := by
  have hp : ∀ x : plane β ι, (x : Space β ι) ∈ positiveCone B →
      0 ≤ target (mu B) (x : Space β ι) := by
    intro x hx
    change Separable (realize B x.val) at hx
    rw [plane_mem x.property,realize_axis] at hx
    exact plane_positive hb hx
  obtain ⟨g,hg,hn⟩ := riesz_extension (positiveCone B)
    ((target (mu B)).toPMap (plane β ι)) hp (cone_majorization B)
  exact ⟨g,fun l t => hg ⟨axis l t,axis_mem _ _⟩,hn⟩

omit [Fintype β] [Nonempty β] [Nonempty ι] in
theorem extension_zero {g : Space β ι →ₗ[ℝ] ℝ}
    (hg : ∀ x, Separable (realize B x) → 0 ≤ g x) {x : Space β ι}
    (hx : realize B x = 0) : g x = 0 := by
  have hh := hg x (by rw [hx]; exact Separable.zero)
  have hn := hg (-x) (by rw [map_neg,hx,neg_zero]; exact Separable.zero)
  rw [map_neg,neg_nonneg] at hn
  exact le_antisymm hn hh

omit [Fintype β] [Nonempty β] [Nonempty ι] in
theorem extension_identity {g : Space β ι →ₗ[ℝ] ℝ}
    (he : ∀ l t, g (axis l t) = l - t*mu B)
    (hg : ∀ x, Separable (realize B x) → 0 ≤ g x) :
    g (test 1 0) = 1 := by
  have hz : realize B (test 1 0 - axis 1 0) = 0 := by
    rw [map_sub,realize_axis,realize_test,herm_eq isHermitian_one,map_zero,body_zero,
      sub_zero,one_kronecker_one,state,zero_smul,body_zero,one_smul,add_zero,sub_self]
  have hh := extension_zero hg hz
  rw [map_sub,he] at hh
  linarith

omit [Fintype β] [Nonempty β] [Nonempty ι] in
theorem extension_objective (hb : ∀ w, (B w).IsHermitian) {g : Space β ι →ₗ[ℝ] ℝ}
    (he : ∀ l t, g (axis l t) = l - t*mu B)
    (hg : ∀ x, Separable (realize B x) → 0 ≤ g x) :
    g (test 0 B) = mu B := by
  have hz : realize B (test 0 B + axis 0 1) = 0 := by
    rw [map_add,realize_axis,realize_test,map_zero,zero_kronecker,hermList_eq hb,
      state,zero_smul,one_smul,zero_add,zero_sub,neg_add_cancel]
  have hh := extension_zero hg hz
  rw [map_add,he] at hh
  linarith

end Bell.Gauge
