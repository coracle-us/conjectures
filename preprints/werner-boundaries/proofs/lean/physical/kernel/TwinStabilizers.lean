import TwinWords

/-! # Stabilizers of the two color patterns -/
noncomputable section
open Equiv Finset WBDispersion WBDispersion.Permutations
namespace WBBoundary.Kernel
variable {α : Type*} [DecidableEq α] {i j a b : α} {π : Perm α}

theorem Twins.trivial (t : Twins i j a b) (hp : preserves (label i j a b) π)
    (hi : π i = i) (hj : π j = j) : π = 1 := by
  apply Perm.ext
  intro k
  by_cases hki : k = i
  · exact hki ▸ hi
  by_cases hkj : k = j
  · exact hkj ▸ hj
  have hpi : π k ≠ i := by rw [← hi]; exact π.injective.ne hki
  have hpj : π k ≠ j := by rw [← hj]; exact π.injective.ne hkj
  exact t.unique_off hpi hpj hki hkj (hp k)

theorem Twins.pair (t : Twins i j a b) (hp : preserves (label i j a b) π)
    (hi : π i = i) : π = 1 ∨ π = swap j b := by
  have hji : π j ≠ i := by rw [← hi]; exact π.injective.ne t.ij.symm
  rcases (t.fiber_j hji).mp (hp j) with he|he
  · exact Or.inl (t.trivial hp hi he)
  right
  have he' : preserves (label i j a b) (swap j b) := by
    apply preserves.swap
    rw [t.label_j,label_other t.ib.symm t.jb.symm]
  have hm := t.trivial (he'.mul hp)
    (by rw [Perm.mul_apply,hi,swap_apply_of_ne_of_ne t.ij t.ib])
    (by rw [Perm.mul_apply,he,swap_apply_right])
  rw [← inv_eq_iff_mul_eq_one.mpr hm,show (swap j b)⁻¹ = swap j b by simp]

def companions [Fintype α] (i j a b : α) :=
  univ.filter (fun k => label i j a b k = label i j a b i)

variable [Fintype α]

theorem Twins.two_pairs (t : Twins i j a b) (h : a ≠ b) :
    companions i j a b = {i,a} := by
  ext k
  simp [companions,t.fiber_i,h]

theorem Twins.triple (t : Twins i j b b) : companions i j b b = {i,b,j} := by
  ext k
  simp [companions,t.fiber_i]

def stabilizer (i j a b : α) : Finset (Perm α) :=
  univ.filter (fun τ => ∀ k, label i j a b (τ k) = label i j a b k)

theorem mem_stabilizer : π ∈ stabilizer i j a b ↔ preserves (label i j a b) π :=
  by simp [stabilizer,preserves]

theorem Twins.stabilizerSum (t : Twins i j a b) (f : Perm α → ℂ) :
    ∑ π ∈ stabilizer i j a b, f π =
    ∑ k ∈ companions i j a b, (f (swap i k) + f (swap i k * swap j b)) := by
  have hi : swap j b i = i := swap_apply_of_ne_of_ne t.ij t.ib
  have hj : swap j b j = b := swap_apply_left _ _
  have hneq : 1 ≠ swap j b := by
    intro h
    rw [← h] at hj
    exact t.jb hj
  let T : Finset (Perm α) := {1,swap j b}
  have he (τ : Perm α) (hτ : τ ∈ T) : τ i = i ∧ preserves (label i j a b) τ := by
    rcases mem_insert.mp hτ with rfl|h
    · exact ⟨rfl,fun _ => rfl⟩
    rw [mem_singleton.mp h]
    refine ⟨hi,preserves.swap ?_⟩
    rw [t.label_j,label_other t.ib.symm t.jb.symm]
  have hc (k : α) (hk : k ∈ companions i j a b) : preserves (label i j a b) (swap i k) :=
    preserves.swap (mem_filter.mp hk).2.symm
  have hs (π : Perm α) (hp : π ∈ stabilizer i j a b) :
      swap i (π i) * π ∈ T := by
    have ha := mem_stabilizer.mp hp
    have hb : preserves (label i j a b) (swap i (π i)) := preserves.swap (ha i).symm
    have hh := t.pair (hb.mul ha) (by rw [Perm.mul_apply,swap_apply_right])
    simpa [T] using hh
  calc
    _ = ∑ p ∈ companions i j a b ×ˢ T, f (swap i p.1 * p.2) := by
      refine Finset.sum_bij' (fun π _ => (π i,swap i (π i) * π)) (fun p _ => swap i p.1 * p.2)
        ?_ ?_ ?_ ?_ ?_
      · intro π hp
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_stabilizer.mp hp) i⟩,hs π hp⟩
      · intro p hp
        obtain ⟨hk,hτ⟩ := mem_product.mp hp
        exact mem_stabilizer.mpr ((hc _ hk).mul (he _ hτ).2)
      · intro π _
        simp [← mul_assoc]
      · rintro ⟨k,τ⟩ hp
        have hτ := (he τ (mem_product.mp hp).2).1
        simp [Perm.mul_apply,hτ,← mul_assoc]
      intro π _
      simp [← mul_assoc]
    _ = _ := by
      rw [sum_product]
      apply sum_congr rfl
      intro k _
      simp [T,hneq]

end WBBoundary.Kernel
