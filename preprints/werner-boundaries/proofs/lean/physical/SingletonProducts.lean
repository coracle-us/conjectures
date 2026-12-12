import TensorSlice

/-! # Products over singleton sites and a general complementary tensor -/
noncomputable section
open Finset Equiv WBDispersion.Permutations
namespace WBBoundary.Physical

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]

def Ignores (U : Finset α) (z : Ket α β) : Prop :=
  ∀ w u : Word α β, (∀ i, i ∉ U → w i = u i) → z w = z u

def assemble (U : Finset α) (z : Ket α β) (v : α → Local β) : Ket α β :=
  WithLp.toLp 2 (fun w => (∏ i ∈ U, v i (w i)) * z w)

def Product (U : Finset α) (x : Ket α β) : Prop :=
  ∃ (v : α → Local β) (z : Ket α β), (∀ i ∈ U, ‖v i‖ = 1) ∧ Ignores U z ∧
    assemble U z v = x

omit [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β] in
theorem assemble_apply (U : Finset α) (z : Ket α β) (v : α → Local β) (w : Word α β) :
    assemble U z v w = (∏ i ∈ U, v i (w i)) * z w := rfl

variable {U : Finset α} {i : α} {z x : Ket α β} {v : α → Local β}

omit [Fintype α] [Nonempty β] in
theorem Product.subset (h : Product U x) {S : Finset α} (hs : S ⊆ U) :
    Product S x := by
  obtain ⟨v,z,hv,hz,rfl⟩ := h
  refine ⟨v,assemble (U \ S) z v,fun i hi => hv i (hs hi),?_,?_⟩
  · intro w u he
    rw [assemble_apply,assemble_apply,hz w u (fun i hi => he i (fun h => hi (hs h)))]
    exact congrArg (· * z u) (prod_congr rfl (fun i hi =>
      congrArg (fun a => v i a) (he i (mem_sdiff.mp hi).2)))
  ext w
  rw [assemble_apply,assemble_apply,assemble_apply,← mul_assoc,mul_comm (∏ i ∈ S, v i (w i)),prod_sdiff hs]

omit [Fintype α] [Fintype β] in
theorem single_factor (hi : i ∈ U) (hz : Ignores U z) (v : α → Local β) :
    ∃ η : Rest i β, ∀ v' : α → Local β, (∀ k ∈ U.erase i, v' k = v k) →
      assemble U z v' = tensor i (v' i) η := by
  obtain ⟨b⟩ := ‹Nonempty β›
  let pad := fun w : Word (Others i) β => (Equiv.piSplitAt i (fun _ => β)).symm (b,w)
  let η : Rest i β := WithLp.toLp 2 (fun w => assemble (U.erase i) z v (pad w))
  refine ⟨η,?_⟩
  intro v' hv
  ext w
  let w' := pad (fun k => w k.val)
  have hw (k : α) (hk : k ≠ i) : w' k = w k := by
    simp [w',pad,Equiv.piSplitAt_symm_apply,hk]
  have he : z w = z w' :=
    hz w w' (fun k hk => (hw k (ne_of_mem_of_not_mem hi hk).symm).symm)
  rw [assemble_apply,← mul_prod_erase U (fun j => v' j (w j)) hi,mul_assoc,tensor_apply]
  change v' i (w i) * _ = v' i (w i) * assemble (U.erase i) z v w'
  rw [assemble_apply,he]
  congr 2
  apply prod_congr rfl
  intro k hk
  rw [hv k hk,hw k (mem_erase.mp hk).1]

theorem norm_change (hi : i ∈ U) (hz : Ignores U z) (hv : ‖v i‖ = 1)
    (v' : α → Local β) (he : ∀ k ∈ U.erase i, v' k = v k) :
    ‖assemble U z v'‖ = ‖v' i‖ * ‖assemble U z v‖ := by
  obtain ⟨η,hη⟩ := single_factor hi hz v
  rw [hη v' he,hη v (fun _ _ => rfl),tensor_norm,tensor_norm,hv,one_mul]

theorem norm_assemble (hz : Ignores U z) (hv : ∀ i ∈ U, ‖v i‖ = 1)
    (w : α → Local β) :
    ‖assemble U z w‖ = ‖assemble U z v‖ * ∏ i ∈ U, ‖w i‖ := by
  let patch := fun (S : Finset α) (k : α) => if k ∈ S then w k else v k
  have h (S : Finset α) (hs : S ⊆ U) :
      ‖assemble U z (patch S)‖ = ‖assemble U z v‖ * ∏ i ∈ S, ‖w i‖ := by
    induction S using Finset.induction_on with
    | empty => simp [patch]
    | @insert i S hi ih =>
      rw [insert_subset_iff] at hs
      have hv' : ‖patch S i‖ = 1 := by simp [patch,hi,hv i hs.1]
      have he : ∀ k ∈ U.erase i, patch (insert i S) k = patch S k := by
        intro k hk
        simp [patch,(mem_erase.mp hk).1]
      rw [norm_change hs.1 hz hv' _ he,ih hs.2,prod_insert hi]
      simp only [patch,mem_insert_self,if_true]; ring
  have he : assemble U z (patch U) = assemble U z w := by
    ext u
    rw [assemble_apply,assemble_apply]
    exact congrArg (· * z u) (prod_congr rfl (fun i hi => by simp [patch,hi]))
  rw [← he]
  exact h U (Subset.refl _)

end WBBoundary.Physical
