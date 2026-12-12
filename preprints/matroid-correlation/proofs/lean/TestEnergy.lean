import Chromatic

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin

open Corr
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]
  {X L I S Q P : Finset ι} {C D : ι → Finset ι} {s t : ℝ}

lemma colored_test (hc : Colored X L S D) {g : ι → κ}
    (ht : ∀ x ∈ X, ∀ y ∈ X, g x ≠ g y ↔ Joinable S D x y)
    (a : ι → ℝ) (p : κ → ℝ) (ha : ∑ x ∈ X, a x = s) :
    (∑ j ∈ S, off (X ∩ D j) a) + 2*s*(∑ x ∈ X, a x*p (g x)) ≤ s^2*(1+∑ c, p c^2) := by
  classical
  obtain ⟨_,_,_,_,hu⟩ := hc
  have h1 : ∀ x ∈ X, ∀ y ∈ X,
      (∑ j ∈ S, if x ≠ y ∧ x ∈ D j ∧ y ∈ D j then a x*a y else 0) +
      (if g x = g y then a x*a y else 0) = a x*a y := by
    intro x hx y hy
    by_cases hxy : g x = g y
    · rw [if_pos hxy, sum_eq_zero, zero_add]
      intro j hj
      exact if_neg fun h => (ht x hx y hy).mpr ⟨h.1,j,hj,h.2⟩ hxy
    · obtain ⟨hne,j,hj,hxj,hyj⟩ := (ht x hx y hy).mp hxy
      rw [if_neg hxy, add_zero, sum_eq_single_of_mem j hj, if_pos ⟨hne,hxj,hyj⟩]
      exact fun k hk hkj => if_neg fun h => hkj (hu x hx y hy hne j hj hxj hyj k hk h.2.1 h.2.2)
  have h2 : (∑ j ∈ S, off (X ∩ D j) a) +
      (∑ x ∈ X, ∑ y ∈ X, if g x = g y then a x*a y else 0) = s^2 := by
    rw [← ha]
    simp_rw [off_inter]
    rw [sum_comm, ← sum_add_distrib, sq, sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [sum_comm, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl (h1 x hx)
  have h3 : ∀ x ∈ X, ∑ y ∈ X, (if g x = g y then a x*a y else 0) =
      a x * (∑ z ∈ X with g z = g x, a z) := by
    intro x _
    rw [sum_filter,mul_sum]
    exact sum_congr rfl fun y _ => by by_cases h : g y = g x <;> simp [h,Ne.symm]
  rw [sum_congr rfl h3,← sum_fiberwise X g] at h2
  have h4 : ∀ c : κ, (∑ x ∈ X with g x = c, a x * ∑ z ∈ X with g z = g x, a z) =
      (∑ z ∈ X with g z = c, a z)^2 := by
    intro c
    rw [sq,sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [sum_congr rfl (fun c _ => h4 c)] at h2
  have h5 (c : κ) :
      2*s*(∑ x ∈ X with g x = c, a x*p (g x)) ≤
      (∑ x ∈ X with g x = c, a x)^2 + s^2*p c^2 := by
    rw [sum_congr rfl (show ∀ x ∈ X.filter (fun i => g i = c), a x*p (g x) = a x*p c from
      fun x hx => by rw [(mem_filter.mp hx).2]),← sum_mul]
    nlinarith only [sq_nonneg ((∑ x ∈ X with g x = c, a x) - s*p c)]
  have h6 := sum_le_sum (s := univ) fun c _ => h5 c
  rw [← mul_sum,sum_fiberwise X g (fun x => a x*p (g x)),sum_add_distrib,← mul_sum] at h6
  linarith only [h6,h2]

lemma test_list (hC : ∀ i ∈ I, C i ⊆ Q) (hc : ∀ i ∈ I, Colored (C i) L S D) {g : ι → κ}
    (ht : ∀ i ∈ I, ∀ x ∈ C i, ∀ y ∈ C i, g x ≠ g y ↔ Joinable S D x y)
    (a : ι → ι → ℝ) (p : κ → ℝ) (ha : ∀ i ∈ I, ∑ x ∈ C i, a i x = s) :
    (∑ i ∈ I, ∑ j ∈ S, off (C i ∩ D j) (a i)) +
      2*(∑ x ∈ Q, s*loadAt I C a x*p (g x)) ≤ I.card*s^2*(1+∑ c, p c^2) := by
  have h := sum_le_sum (s := I) (fun i hi => colored_test (hc i hi) (ht i hi) (a i) p (ha i hi))
  have hl : ∑ x ∈ Q, s*loadAt I C a x*p (g x) =
      s * ∑ i ∈ I, ∑ x ∈ C i, a i x*p (g x) := by
    rw [← loadAt_sum hC (fun i x => a i x*p (g x)),mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [loadAt,mul_assoc,sum_mul,ite_mul,zero_mul]
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  rw [hl]
  linarith only [h]

theorem linear_energy (T : Chart I S Q P C D) (F : Flows I S C D s t) (hst : s*t=1)
    (hC : ∀ i ∈ I, C i ⊆ Q) (hD : ∀ j ∈ S, D j ⊆ Q)
    (hL : ∀ i ∈ I, Colored (C i) (Q \ P) S D)
    (hR : ∀ j ∈ S, Colored (D j) (Q \ P) I C) {g : ι → κ}
    (hl : ∀ i ∈ I, ∀ x ∈ C i, ∀ y ∈ C i, g x ≠ g y ↔ Joinable S D x y)
    (hr : ∀ j ∈ S, ∀ x ∈ D j, ∀ y ∈ D j, g x ≠ g y ↔ Joinable I C x y)
    (p : κ → ℝ) {z : ℝ} (ha : I.card*s^2=z) (hb : S.card*t^2=z) :
    (∑ x ∈ Q, (s*loadAt I C F.a x)^2) + 2*(∑ x ∈ Q, s*loadAt I C F.a x*p (g x)) ≤
      z*(1+∑ c, p c^2) + (P \ Q).card := by
  rw [gather hC F hst]
  have he := sum_le_sum (s := I) fun i hi =>
      sum_le_sum (s := S) fun j hj => cell_bound T F i hi j hj
  simp only [sum_add_distrib, ← mul_sum] at he
  have h₁ := test_list hC hL hl F.a p F.massA
  have h₂ := test_list hD hR hr F.b p F.massB
  rw [ha] at h₁
  rw [hb,sum_comm (s := S) (t := I)] at h₂
  simp_rw [← F.balance] at h₂
  have et : (∑ i ∈ I, ∑ j ∈ S, ∑ r ∈ P \ Q, tileCost T F r i j) ≤ ((P \ Q).card:ℝ) := by
    have ht := sum_le_sum (s := P \ Q) fun r hr' => tile_total T F hst r hr'
    rw [sum_comm, sum_const, nsmul_eq_mul, mul_one] at ht
    apply le_trans _ ht
    exact le_of_eq (sum_congr rfl fun i _ => sum_comm)
  linarith only [he,h₁,h₂,et]

end Twin
