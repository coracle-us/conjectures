import CutFour.ShortMoments
import CutFour.ShortOrdinary

/-! # Lifting a constant-diagonal block and assembling the paired convex hull -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutShort

open scoped ComplexOrder ComplexConjugate Classical
noncomputable section

variable {n : ℕ}

def leg (s : ℂ) (b : Bool) : ℂ := if b then s else 1

def bundle (s : ℂ) : Gram (Fin n) →ₗ[ℝ] Gram (I n) where
  toFun A := Matrix.of fun p q ↦ leg s p.1 * A p.2 q.2 * conj (leg s q.1)
  map_add' := by
    intro A B
    ext p q
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add, add_mul]
  map_smul' := by
    intro r A
    ext p q
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, mul_smul_comm, smul_mul_assoc]

theorem bundle_atom (s : ℂ) (u : Fin n → ℂ) :
    bundle s (Matrix.vecMulVec u (star u)) =
      Matrix.vecMulVec (phase s u) (star (phase s u)) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  cases i <;> cases j <;>
    simp [bundle, phase, leg, Matrix.vecMulVec_apply, mul_comm, mul_left_comm, mul_assoc]

theorem bundle_hull (s : ℂ) (hs : ‖s‖ = 1) {A : Gram (Fin n)}
    (hA : A ∈ convexHull ℝ (ordinaryAtoms n)) :
    bundle s A ∈ convexHull ℝ (atoms n) := by
  have h : bundle s A ∈ (bundle s) '' convexHull ℝ (ordinaryAtoms n) := ⟨A,hA,rfl⟩
  rw [LinearMap.image_convexHull] at h
  refine convexHull_mono ?_ h
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨s, u, hs, hu, bundle_atom s u⟩

theorem normalize_block (h₁ : 1 ≤ n) (h₃ : n ≤ 3) {s : ℂ} (hs : ‖s‖ = 1)
    (A : Gram (Fin n)) (hp : A.PosSemidef) (hd : ∀ i j, A i i = A j j) :
    ∃ (w : ℝ) (N : Gram (I n)), 0 ≤ w ∧ N ∈ convexHull ℝ (atoms n) ∧
      bundle s A = w • N ∧ ∀ i, A i i = (w : ℂ) := by
  let j : Fin n := ⟨0,h₁⟩
  let w : ℝ := (A j j).re
  have hw : 0 ≤ w := (Complex.nonneg_iff.mp (show 0 ≤ A j j from hp.diag_nonneg)).1
  have hwA (i : Fin n) : A i i = (w : ℂ) :=
    (hd i j).trans (congrFun hp.isHermitian.coe_re_diag j).symm
  rcases hw.eq_or_lt with he | hpos
  · have ha : A = 0 := hp.trace_eq_zero_iff.mp (by simp [Matrix.trace, Matrix.diag, hwA, ← he])
    let u (i : Fin n) := (1 : ℂ)
    refine ⟨w, Matrix.vecMulVec (phase s u) (star (phase s u)), hw,
      subset_convexHull ℝ _ ⟨s,u,hs,fun _ ↦ norm_one,rfl⟩, ?_, hwA⟩
    rw [ha, map_zero, ← he, zero_smul]
  · have hd' (i : Fin n) : (w⁻¹ • A) i i = 1 := by
      rw [Matrix.smul_apply, hwA, Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel₀]
      exact_mod_cast hpos.ne'
    refine ⟨w, bundle s (w⁻¹ • A), hw,
      bundle_hull s hs (ordinary h₁ h₃ _ (hp.smul (inv_nonneg.mpr hw)) hd'), ?_, hwA⟩
    rw [← map_smul, smul_inv_smul₀ hpos.ne']

variable {K : Type} [Fintype K]

theorem group_blocks {T : Gram (I n)} (z : K → ℂ) (v : K → Fin n → ℂ)
    (he : ∀ p q, T p q = ∑ k, phase (z k) (v k) p * conj (phase (z k) (v k) q)) :
    T = ∑ s ∈ Finset.univ.image z, bundle s (fiber z v s) := by
  ext p q
  rw [he, Matrix.sum_apply]
  have hu : ∀ k ∈ Finset.univ, z k ∈ Finset.univ.image z := fun _ hk ↦ Finset.mem_image_of_mem z hk
  rw [← Finset.sum_fiberwise_of_maps_to hu]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [fiber, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [bundle_atom, ← (Finset.mem_filter.mp hk).2]
  rfl

theorem short_support {T : Gram (I n)} (h₁ : 1 ≤ n) (h₃ : n ≤ 3)
    (ht : Paired T) (z : K → ℂ) (v : K → Fin n → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hc : (Finset.univ.image z).card ≤ 3)
    (he : ∀ p q, T p q = ∑ k, phase (z k) (v k) p * conj (phase (z k) (v k) q)) :
    T ∈ convexHull ℝ (atoms n) := by
  let S := Finset.univ.image z
  have h (s : ℂ) (hs : s ∈ S) :
      ∃ (w : ℝ) (N : Gram (I n)), 0 ≤ w ∧ N ∈ convexHull ℝ (atoms n) ∧
        bundle s (fiber z v s) = w • N ∧ ∀ i, fiber z v s i i = (w : ℂ) := by
    have hs₁ : ‖s‖ = 1 := by
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hs
      exact hz k
    exact normalize_block h₁ h₃ hs₁ _ (fiber_psd z v s) (fiber_diag ht z v hz hc he hs)
  choose! w N hw hN hscale hd using h
  have hT := group_blocks z v he
  let i : Fin n := ⟨0,h₁⟩
  have hsum : ∑ s ∈ S, w s = 1 := by
    have h₀ := ht.1 (false,i)
    rw [hT, Matrix.sum_apply] at h₀
    calc
      _ = (∑ s ∈ S, bundle s (fiber z v s) (false,i) (false,i)).re := by
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun s hs ↦ by simp [bundle, leg, hd s hs i]
      _ = _ := by rw [h₀, Complex.one_re]
  rw [hT, Finset.sum_congr (s₂ := S) rfl hscale]
  exact (convex_convexHull ℝ (atoms n)).sum_mem hw hsum hN

end
end CutShort
