import CutFour.ShortOrdinary

/-! # Every positive-weight phase in a convex combination belongs to its range -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutShort

open scoped Matrix ComplexOrder ComplexConjugate

variable {J : Type} [Fintype J]

private theorem dual_dot (f : (J → ℂ) →ₗ[ℂ] ℂ) :
    ∃ a : J → ℂ, ∀ v : J → ℂ, f v = star a ⬝ᵥ v := by
  classical
  let a (j : J) := star (f (Pi.single j 1))
  refine ⟨a, fun v ↦ ?_⟩
  calc
    f v = ∑ i, f (Pi.single i (v i)) := by rw [← map_sum, Finset.univ_sum_single]
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx : Pi.single i (v i) = (v i) • (Pi.single i 1 : J → ℂ) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [hx, map_smul]
      simp [a, mul_comm]

theorem phase_in_range {K : Type} [Fintype K] (w : K → ℝ) (v : K → J → ℂ)
    (hw : ∀ i, 0 < w i) (M : Matrix J J ℂ)
    (he : ∑ i, w i • Matrix.vecMulVec (v i) (star (v i)) = M) (j : K) :
    v j ∈ LinearMap.range M.mulVecLin := by
  by_contra hn
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨a, ha⟩ := dual_dot f
  have hh := LinearMap.mem_ker.mp (hk (LinearMap.mem_range_self M.mulVecLin a))
  rw [ha, Matrix.mulVecLin_apply, ← he, Matrix.sum_mulVec, dotProduct_sum] at hh
  simp only [Matrix.smul_mulVec, dotProduct_smul] at hh
  have hnonneg (i : K) (_ : i ∈ Finset.univ) :
      0 ≤ w i • (star a ⬝ᵥ (Matrix.vecMulVec (v i) (star (v i)) *ᵥ a)) :=
    smul_nonneg (hw i).le ((Matrix.posSemidef_vecMulVec_self_star (v i)).dotProduct_mulVec_nonneg a)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hh j (Finset.mem_univ _)
  have h := (smul_eq_zero.mp hz).resolve_left (hw j).ne'
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul] at h
  change (star a ⬝ᵥ v j) * (star (v j) ⬝ᵥ a) = 0 at h
  rw [← ha, Matrix.star_dotProduct, ← ha] at h
  exact (mul_ne_zero hf (star_ne_zero.mpr hf)) h

theorem hull_contact (S : Set (J → ℂ)) (M : Matrix J J ℂ)
    (hm : M ∈ convexHull ℝ ((fun u ↦ Matrix.vecMulVec u (star u)) '' S)) :
    ∃ v ∈ S, v ∈ LinearMap.range M.mulVecLin := by
  obtain ⟨K, _, z, w, hz, _, hw, hn, he⟩ := eq_pos_convex_span_of_mem_convexHull hm
  have hv (i : K) : ∃ v ∈ S, Matrix.vecMulVec v (star v) = z i := hz ⟨i, rfl⟩
  choose v hvs hvz using hv
  have hk : Nonempty K := by
    by_contra! h
    simp at hn
  obtain ⟨j⟩ := hk
  refine ⟨v j, hvs j, phase_in_range w v hw M ?_ j⟩
  simpa only [hvz] using he

theorem ordinary_contact {n : ℕ} (h₁ : 1 ≤ n) (h₃ : n ≤ 3) (M : Matrix (Fin n) (Fin n) ℂ)
    (hp : M.PosSemidef) (hd : ∀ i, M i i = 1) :
    ∃ u : Fin n → ℂ, (∀ i, ‖u i‖ = 1) ∧ u ∈ LinearMap.range M.mulVecLin := by
  apply hull_contact {u : Fin n → ℂ | ∀ i, ‖u i‖ = 1} M
  refine convexHull_mono ?_ (ordinary h₁ h₃ M hp hd)
  exact fun _ ⟨u, hu, he⟩ ↦ ⟨u, hu, he.symm⟩

theorem atoms_contact {n : ℕ} (M : Gram (I n)) (hm : M ∈ convexHull ℝ (atoms n)) :
    ∃ (s : ℂ) (u : Fin n → ℂ), ‖s‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧
      phase s u ∈ LinearMap.range M.mulVecLin := by
  let S := {v : I n → ℂ | ∃ (s : ℂ) (u : Fin n → ℂ),
      ‖s‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧ v = phase s u}
  have hs : atoms n ⊆ (fun u ↦ Matrix.vecMulVec u (star u)) '' S :=
    fun _ ⟨s, u, h₁, h₂, he⟩ ↦ ⟨phase s u, ⟨s, u, h₁, h₂, rfl⟩, he.symm⟩
  obtain ⟨_, ⟨s, u, h₁, h₂, rfl⟩, hr⟩ := hull_contact S M (convexHull_mono hs hm)
  exact ⟨s, u, h₁, h₂, hr⟩

end CutShort
