import Potential
/-! The two directions of a swap and the complete multipartite graph in each clique. -/
open Finset
noncomputable section
namespace Corr
variable {ι : Type*} [DecidableEq ι]

def off (A : Finset ι) (f : ι → ℝ) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A, if x = y then 0 else f x * f y

lemma two_cell {A : Finset ι} {a b : ι → ℝ} {v : ℝ} (h : A.card = 2)
    (hv : ∀ x ∈ A, a x + b x = v) :
    2*(∑ x ∈ A, a x*b x) ≤ off A a + off A b := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h
  have hx : a x+b x = v := hv x (by simp)
  have hy : a y+b y = v := hv y (by simp)
  have h1 : b x = a y + b y - a x := by linarith only [hx,hy]
  simp [off,hxy,hxy.symm]
  rw [h1]
  nlinarith only [sq_nonneg (a x-b y)]

/-- In X, membership in one of the D-cliques connects exactly the different colors. -/
def Colored (X L S : Finset ι) (D : ι → Finset ι) : Prop :=
  ∃ c : ι → Finset ι, ∃ z : Finset ι,
    (∀ x ∈ X, c x = z ↔ x ∈ L) ∧
    (∀ x ∈ X, ∀ y ∈ X, c x ≠ c y ↔ x ≠ y ∧ ∃ j ∈ S, x ∈ D j ∧ y ∈ D j) ∧
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ j ∈ S, x ∈ D j → y ∈ D j →
           ∀ k ∈ S, x ∈ D k → y ∈ D k → k = j)

lemma off_inter (X Y : Finset ι) (a : ι → ℝ) :
    off (X ∩ Y) a = ∑ x ∈ X, ∑ y ∈ X, if x ≠ y ∧ x ∈ Y ∧ y ∈ Y then a x*a y else 0 := by
  rw [off, ← sum_ite_mem X Y]
  apply sum_congr rfl
  intro x _
  rw [← sum_ite_mem X Y]
  by_cases hx : x ∈ Y
  · simp only [hx, if_true, true_and]
    exact sum_congr rfl fun y _ => by by_cases h : x = y <;> simp [h]
  · simp [hx]

lemma same_sum (X : Finset ι) (c : ι → Finset ι) (a : ι → ℝ) :
    (∑ x ∈ X, ∑ y ∈ X, if c x = c y then a x*a y else 0) =
      ∑ z ∈ X.image c, (∑ x ∈ X with c x = z, a x)^2 := by
  let f := fun x => ∑ y ∈ X, if c x = c y then a x*a y else 0
  rw [← sum_fiberwise_of_maps_to (g := c) (t := X.image c) (fun x hx => mem_image_of_mem c hx) f]
  apply sum_congr rfl
  intro z _
  rw [sq, sum_mul]
  apply sum_congr rfl
  intro x hx
  simp only [f, (mem_filter.mp hx).2, mul_sum, sum_filter]
  exact sum_congr rfl fun y _ => by by_cases h : c y = z <;> simp [h, Ne.symm]

lemma clique_bound {X L S : Finset ι} {D : ι → Finset ι}
    (hc : Colored X L S D) (a : ι → ℝ) :
    (∑ j ∈ S, off (X ∩ D j) a) + (∑ x ∈ X ∩ L, a x)^2 ≤ (∑ x ∈ X, a x)^2 := by
  obtain ⟨c,z,hz,hc,hu⟩ := hc
  have h1 : ∀ x ∈ X, ∀ y ∈ X,
      (∑ j ∈ S, if x ≠ y ∧ x ∈ D j ∧ y ∈ D j then a x*a y else 0) +
      (if c x = c y then a x*a y else 0) = a x*a y := by
    intro x hx y hy
    by_cases hxy : c x = c y
    · rw [if_pos hxy, sum_eq_zero, zero_add]
      intro j hj
      exact if_neg fun h => (hc x hx y hy).mpr ⟨h.1,j,hj,h.2⟩ hxy
    · obtain ⟨hne,j,hj,hxj,hyj⟩ := (hc x hx y hy).mp hxy
      rw [if_neg hxy, add_zero, sum_eq_single_of_mem j hj, if_pos ⟨hne,hxj,hyj⟩]
      exact fun k hk hkj => if_neg fun h => hkj (hu x hx y hy hne j hj hxj hyj k hk h.2.1 h.2.2)
  have h2 : (∑ j ∈ S, off (X ∩ D j) a) +
      (∑ x ∈ X, ∑ y ∈ X, if c x = c y then a x*a y else 0) = (∑ x ∈ X, a x)^2 := by
    simp_rw [off_inter]
    rw [sum_comm, ← sum_add_distrib, sq, sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [sum_comm, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl (h1 x hx)
  rw [same_sum] at h2
  rw [← h2]
  apply add_le_add le_rfl
  have he : X ∩ L = X.filter (fun x => c x = z) := by
    ext x
    simp only [mem_inter,mem_filter]
    exact and_congr_right fun hx => (hz x hx).symm
  rw [he]
  by_cases h : z ∈ X.image c
  · exact single_le_sum (f := fun d => (∑ x ∈ X with c x = d, a x)^2)
      (fun _ _ => sq_nonneg _) h
  · have he' : X.filter (fun x => c x = z) = ∅ := by
      exact filter_eq_empty_iff.mpr fun x hx heq => h (mem_image.mpr ⟨x,hx,heq⟩)
    rw [he', sum_empty, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sum_nonneg fun _ _ => sq_nonneg _
end Corr
