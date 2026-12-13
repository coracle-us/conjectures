import CutFour.ShortSpectral

/-!
# At most three distinct phases are separated by moments of orders −1, 0, 1

For the phase `s` to isolate, cover the other phases by `a,b`. The function
`z - (a+b) + a*b*conj z` vanishes on those phases and is nonzero at `s`.
This argument includes repeated eigenvalues and any multiplicities.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutShort

open scoped ComplexOrder ComplexConjugate Classical
noncomputable section

private theorem cover_two {Z : Finset ℂ} {s : ℂ} (hs : s ∉ Z) (hs₀ : s ≠ 0) (h : Z.card ≤ 2) :
    ∃ a b : ℂ, s ≠ a ∧ s ≠ b ∧ ∀ z ∈ Z, z = a ∨ z = b := by
  rcases Z.eq_empty_or_nonempty with hZ | ⟨a,ha⟩
  · exact ⟨0,0,hs₀,hs₀,by simp [hZ]⟩
  have hsa : s ≠ a := by rintro rfl; exact hs ha
  have hc : (Z.erase a).card ≤ 1 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  rcases (Z.erase a).eq_empty_or_nonempty with h₀ | ⟨b, hb⟩
  · refine ⟨a,a,hsa,hsa,fun z hz ↦ Or.inl ?_⟩
    by_contra hh
    have := Finset.mem_erase.mpr ⟨hh,hz⟩
    simp [h₀] at this
  have hsb : s ≠ b := by rintro rfl; exact hs (Finset.mem_erase.mp hb).2
  refine ⟨a, b, hsa, hsb, fun z hz ↦ or_iff_not_imp_left.mpr fun hza ↦ ?_⟩
  exact Finset.card_le_one.mp hc _ (Finset.mem_erase.mpr ⟨hza,hz⟩) _ hb

variable {K : Type} [Fintype K]

theorem isolate_phase (z : K → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hc : (Finset.univ.image z).card ≤ 3) {s : ℂ} (hs : s ∈ Finset.univ.image z)
    (u v : K → ℂ) (h₀ : ∑ i, u i = ∑ i, v i)
    (h₁ : ∑ i, z i * u i = ∑ i, z i * v i)
    (h₂ : ∑ i, conj (z i) * u i = ∑ i, conj (z i) * v i) :
    ∑ i with z i = s, u i = ∑ i with z i = s, v i := by
  have hs₁ : ‖s‖ = 1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact hz i
  have hs₀ : s ≠ 0 := by intro h; simp [h] at hs₁
  have hcard : ((Finset.univ.image z).erase s).card ≤ 2 := by
    rw [Finset.card_erase_of_mem hs]
    omega
  obtain ⟨a,b,hsa,hsb,hab⟩ := cover_two (Finset.notMem_erase _ _) hs₀ hcard
  let L (w : ℂ) := w - (a + b) + a * b * conj w
  have hL (w : ℂ) (hw : ‖w‖ = 1) : w * L w = (w - a) * (w - b) := by
    have hww : w * conj w = 1 := by rw [Complex.mul_conj', hw]; simp
    calc
      _ = w * (w - (a + b)) + a * b * (w * conj w) := by unfold L; ring
      _ = _ := by rw [hww]; ring
  have hsL : L s ≠ 0 := by
    intro h
    exact mul_ne_zero (sub_ne_zero.mpr hsa) (sub_ne_zero.mpr hsb)
      ((hL s hs₁).symm.trans (by rw [h, mul_zero]))
  have hkill (i : K) (hi : z i ≠ s) : L (z i) = 0 := by
    have hzi : z i ≠ 0 := by intro h; simpa [h] using hz i
    apply (mul_eq_zero.mp _).resolve_left hzi
    rw [hL _ (hz i)]
    rcases hab _ (Finset.mem_erase.mpr ⟨hi,Finset.mem_image_of_mem z (Finset.mem_univ i)⟩)
      with h | h <;> simp [h]
  have htest (f : K → ℂ) :
      L s * ∑ i with z i = s, f i =
        (∑ i, z i * f i) - (a+b) * (∑ i, f i) + a*b * (∑ i, conj (z i) * f i) := by
    calc
      _ = ∑ i, L (z i) * f i := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : z i = s
        · simp [h]
        · simp [h,hkill i h]
      _ = _ := by
        simp only [L, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.mul_sum, mul_assoc]
  apply mul_left_cancel₀ hsL
  rw [htest, htest, h₀, h₁, h₂]

variable {n : ℕ}

def fiber (z : K → ℂ) (v : K → Fin n → ℂ) (s : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ k with z k = s, Matrix.vecMulVec (v k) (star (v k))

theorem fiber_psd (z : K → ℂ) (v : K → Fin n → ℂ) (s : ℂ) :
    (fiber z v s).PosSemidef :=
  Matrix.posSemidef_sum _ fun k _ ↦ Matrix.posSemidef_vecMulVec_self_star (v k)

theorem fiber_diag {T : Matrix (I n) (I n) ℂ} (ht : Paired T)
    (z : K → ℂ) (v : K → Fin n → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hc : (Finset.univ.image z).card ≤ 3)
    (he : ∀ p q, T p q = ∑ k, phase (z k) (v k) p * conj (phase (z k) (v k) q))
    {s : ℂ} (hs : s ∈ Finset.univ.image z) (i j : Fin n) :
    fiber z v s i i = fiber z v s j j := by
  let d (i : Fin n) (k : K) := v k i * conj (v k i)
  have h₀ : ∑ k, d i k = ∑ k, d j k := by
    have h := (ht.1 (false,i)).trans (ht.1 (false,j)).symm
    rw [he,he] at h
    exact h
  have h₂ : ∑ k, conj (z k) * d i k = ∑ k, conj (z k) * d j k := by
    have h := ht.2.2 i j
    rw [he,he] at h
    simpa [d,phase,mul_assoc,mul_left_comm,mul_comm] using h
  have h₁ : ∑ k, z k * d i k = ∑ k, z k * d j k := by
    simpa [d,mul_assoc,mul_left_comm,mul_comm] using congrArg conj h₂
  rw [fiber, Matrix.sum_apply, Matrix.sum_apply]
  exact isolate_phase z hz hc hs (d i) (d j) h₀ h₁ h₂

end
end CutShort
