import Correlation
/-!
A refinement retaining the contribution from the classes other than the
exclusive class. The extra hypothesis is a proper coloring of active swaps.
-/
open Finset
noncomputable section
namespace Corr
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]
variable {X L I S Q P : Finset ι} {C D : ι → Finset ι}

def Palette (X L S : Finset ι) (D : ι → Finset ι) (tag : ι → κ) (zero : κ) : Prop :=
  (∀ x ∈ X, tag x = zero ↔ x ∈ L) ∧
  (∀ x ∈ X, ∀ y ∈ X, Joinable S D x y → tag x ≠ tag y)

lemma partition_energy (a : ι → ℝ) (c : ι → Finset ι)
    (hc : ∀ x ∈ X, ∀ y ∈ X, c x ≠ c y ↔ x ≠ y ∧ ∃ j ∈ S, x ∈ D j ∧ y ∈ D j)
    (hu : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ j ∈ S, x ∈ D j → y ∈ D j →
           ∀ k ∈ S, x ∈ D k → y ∈ D k → k = j) :
    (∑ j ∈ S, off (X ∩ D j) a) + (∑ z ∈ X.image c, (∑ x ∈ X with c x = z, a x)^2)
    = (∑ x ∈ X, a x)^2 := by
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
  exact h2

lemma palette_card (c : ι → Finset ι) (z : Finset ι)
    (hz : ∀ x ∈ X, c x = z ↔ x ∈ L)
    (hc : ∀ x ∈ X, ∀ y ∈ X, c x ≠ c y ↔ x ≠ y ∧ ∃ j ∈ S, x ∈ D j ∧ y ∈ D j)
    {tag : ι → κ} {zero : κ} (hp : Palette X L S D tag zero) :
    (((X.image c).erase z).card:ℝ) ≤ Fintype.card κ - (1:ℝ) := by
  classical
  have h₁ (y) (hy : y ∈ (X.image c).erase z) : ∃ x ∈ X, c x = y :=
    mem_image.mp (mem_erase.mp hy).2
  have h₂ (x) (hx : x ∈ X) (y) (hy : y ∈ X) (he : tag x = tag y) : c x = c y := by
    by_contra hn
    exact hp.2 x hx y hy ((hc x hx y hy).mp hn) he
  by_cases ht : Nonempty ι
  · let : Inhabited ι := ⟨Classical.choice ht⟩
    let r y := if h : y ∈ (X.image c).erase z then (h₁ y h).choose else default
    have hr (y) (hy : y ∈ (X.image c).erase z) : r y ∈ X ∧ c (r y) = y := by
      simpa only [r,dif_pos hy] using (h₁ y hy).choose_spec
    have hk : ((X.image c).erase z).card ≤ ((univ : Finset κ).erase zero).card := by
      apply card_le_card_of_injOn (fun y => tag (r y))
      · intro y hy
        obtain ⟨h,w⟩ := hr y hy
        exact mem_erase.mpr ⟨fun eq => (mem_erase.mp hy).1
          (w.symm.trans ((hz _ h).mpr ((hp.1 _ h).mp eq))),mem_univ _⟩
      intro y hy y' hy' eq
      obtain ⟨h,w⟩ := hr y hy
      obtain ⟨h',w'⟩ := hr y' hy'
      exact w.symm.trans ((h₂ _ h _ h' eq).trans w')
    rw [card_erase_of_mem (mem_univ _),card_univ] at hk
    have hpos := Fintype.card_pos_iff.mpr (show Nonempty κ from ⟨zero⟩)
    have he : ((X.image c).erase z).card + 1 ≤ Fintype.card κ := by omega
    exact le_sub_iff_add_le.mpr (by exact_mod_cast he)
  · have he : X = ∅ := eq_empty_iff_forall_notMem.mpr fun x _ => ht ⟨x⟩
    have hpos := Fintype.card_pos_iff.mpr (show Nonempty κ from ⟨zero⟩)
    rw [he,image_empty,erase_empty,card_empty,Nat.cast_zero]
    exact sub_nonneg.mpr (by exact_mod_cast hpos)

lemma palette_cost (hc₀ : Colored X L S D) {tag : ι → κ} {zero : κ}
    (hp : Palette X L S D tag zero) (f : ι → ℝ) {s : ℝ}
    (hf : ∑ x ∈ X, f x = s) (r a c : ℝ) :
    r^2*(∑ j ∈ S, off (X ∩ D j) f) + 2*r*s*(a-c)*(∑ x ∈ X ∩ L, f x) ≤
    (r^2 + a^2 + (Fintype.card κ - (1:ℝ))*c^2 - 2*r*c)*s^2 := by
  obtain ⟨g,z,hz,hc,hu⟩ := hc₀
  let Y := (X.image g).erase z
  let mass y := ∑ x ∈ X with g x = y, f x
  have hz' : mass z = ∑ x ∈ X ∩ L, f x := by
    have he : X.filter (fun x => g x = z) = X ∩ L := by
      ext x
      simp only [mem_inter,mem_filter]
      exact and_congr_right (hz x)
    unfold mass
    rw [he]
  have hcau := lineSq Y mass r (s*c)
  have he : ∀ (u : ℝ → ℝ), u 0 = 0 →
      (∑ y ∈ Y, u (mass y)) + u (mass z) = ∑ y ∈ X.image g, u (mass y) := by
    intro u hu₀
    by_cases h : z ∈ X.image g
    · exact sum_erase_add _ (fun y => u (mass y)) h
    have h0 : X.filter (fun x => g x = z) = ∅ :=
      filter_eq_empty_iff.mpr fun x hx eq => h (mem_image.mpr ⟨x,hx,eq⟩)
    simp [Y,erase_eq_of_notMem h,mass,h0,hu₀]
  have he₁ := he (fun x => x) rfl
  have he₂ := he (fun x => x^2) (by norm_num)
  have ht : ∑ y ∈ X.image g, mass y = s :=
    (sum_fiberwise_of_maps_to (g := g) (t := X.image g)
        (fun x hx => mem_image_of_mem _ hx) f).trans hf
  have he₃ := partition_energy f g hc hu
  rw [hf] at he₃
  have hc' : (Y.card:ℝ) ≤ Fintype.card κ - (1:ℝ) := palette_card g z hz hc hp
  rw [← hz']
  change (∑ j ∈ S, off (X ∩ D j) f) + (∑ y ∈ X.image g, (mass y)^2) = s^2 at he₃
  rw [← he₂] at he₃
  rw [ht] at he₁
  linarith only [hcau,congrArg (fun w => 2*r*s*c*w) he₁,
     mul_le_mul_of_nonneg_right hc' (sq_nonneg (s*c)),
     sq_nonneg (r*mass z-s*a),congrArg (fun w => r^2*w) he₃]

end Corr
