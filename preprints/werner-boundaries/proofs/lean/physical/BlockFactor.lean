import LinearReadings

/-! # Passing from partition products to any chosen singleton subset -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations
open scoped ComplexConjugate
namespace WBBoundary.Physical
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]

def BlockProduct (π : Setoid α) (x : Ket α β) : Prop := by
  classical
  exact ∃ a : Quotient π → Word α β → ℂ,
    (∀ b w u, (∀ i, Quotient.mk π i = b → w i = u i) → a b w = a b u) ∧
    ∀ w, x w = ∏ b, a b w

def singles (π : Setoid α) : Finset α := by
  classical
  exact univ.filter (fun i => ∀ j, Quotient.mk π j = Quotient.mk π i → j = i)

theorem mem_singles {π : Setoid α} {i : α} :
    i ∈ singles π ↔ ∀ j, Quotient.mk π j = Quotient.mk π i → j = i := by
  classical
  simp [singles]

theorem unit_form (x : Local β) :
    ∃ v : Local β, ‖v‖ = 1 ∧ x = (‖x‖ : ℂ) • v := by
  by_cases hx : x = 0
  · obtain ⟨b⟩ := ‹Nonempty β›
    exact ⟨EuclideanSpace.single b 1,by simp,by simp [hx]⟩
  have h : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  refine ⟨(‖x‖:ℂ)⁻¹ • x,?_,(smul_inv_smul₀ h x).symm⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

omit [Fintype α] [DecidableEq α] in
theorem unnormalized {x z : Ket α β} {U : Finset α} {v : α → Local β}
    (hz : Ignores U z) (hx : x = assemble U z v) : Product U x := by
  choose w hw he using fun i => unit_form (v i)
  let a := ∏ i ∈ U, (‖v i‖ : ℂ)
  refine ⟨w,a • z,fun i _ => hw i,?_,?_⟩
  · intro s t h
    rw [PiLp.smul_apply,PiLp.smul_apply,hz s t h]
  ext s
  rw [hx,assemble_apply,assemble_apply,PiLp.smul_apply,smul_eq_mul]
  have hprod : ∏ i ∈ U, v i (s i) = a * ∏ i ∈ U, w i (s i) := by
    unfold a
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    exact congrArg (fun t : Local β => t (s i)) (he i)
  rw [hprod]; ring

theorem BlockProduct.extract {π : Setoid α} {x : Ket α β}
    (h : BlockProduct π x) {U : Finset α} (hs : U ⊆ singles π) : Product U x := by
  classical
  obtain ⟨a,hdep,hprod⟩ := h
  let V := U.image (Quotient.mk π)
  let W := univ \ V
  let v : α → Local β := fun i => WithLp.toLp 2 (fun b => a (Quotient.mk π i) (fun _ => b))
  let z : Ket α β := WithLp.toLp 2 (fun w => ∏ k ∈ W, a k w)
  have hz : Ignores U z := by
    intro w u he
    apply prod_congr rfl
    intro b hb
    apply hdep
    intro i hi
    exact he i (fun g => (mem_sdiff.mp hb).2 (mem_image.mpr ⟨i,g,hi⟩))
  apply unnormalized (v := v) hz
  ext w
  rw [assemble_apply,hprod]
  have hinj : Set.InjOn (Quotient.mk π) U := fun i _ j hj h =>
    mem_singles.mp (hs hj) i h
  have he : ∏ i ∈ U, v i (w i) = ∏ b ∈ V, a b w := by
    rw [show V = U.image (Quotient.mk π) from rfl,prod_image hinj]
    apply prod_congr rfl
    intro i hi
    apply hdep
    intro j hj
    rw [mem_singles.mp (hs hi) j hj]
  rw [he,mul_comm]
  exact (prod_sdiff (f := fun b => a b w) (subset_univ V)).symm

end WBBoundary.Physical
