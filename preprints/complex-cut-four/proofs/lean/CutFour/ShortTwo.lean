import CutFour.ShortBlocks
import CutFour.ShortContact

/-!
# Rank three and the extra rank-four case for two pairs

A full-rank feasible matrix cannot be extreme. Varying the entire cross-block
by the same real constant preserves all affine constraints, and a small
variation of either sign preserves positivity. This avoids choosing a maximal
rank-one subtraction.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutShort

open scoped Matrix ComplexOrder ComplexConjugate Classical

theorem short {n : ℕ} (h₁ : 1 ≤ n) (h₃ : n ≤ 3) (T : Matrix (I n) (I n) ℂ)
    (hp : T.PosSemidef) (ht : Paired T) (hr : T.rank ≤ 3) :
    T ∈ convexHull ℝ {M | ∃ (s : ℂ) (u : Fin n → ℂ), ‖s‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧
      M = Matrix.vecMulVec (phase s u) (star (phase s u))} := by
  obtain ⟨r,z,v,hd,hz,he⟩ := spectral_split T hp ht
  have hc : (Finset.univ.image z).card ≤ 3 :=
    Finset.card_image_le.trans (by simpa [hd] using hr)
  exact short_support h₁ h₃ ht z v hz hc he

theorem paired_contact {n : ℕ} (h₁ : 1 ≤ n) (h₃ : n ≤ 3) (T : Matrix (I n) (I n) ℂ)
    (hp : T.PosSemidef) (ht : Paired T) (hr : T.rank ≤ 3) :
    ∃ (s : ℂ) (u : Fin n → ℂ), ‖s‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧
      phase s u ∈ LinearMap.range T.mulVecLin :=
  atoms_contact T (short h₁ h₃ T hp ht hr)

private noncomputable def cross : Gram (I 2) := Matrix.of fun p q ↦ if p.1 = q.1 then 0 else 1

private theorem cross_ne : cross ≠ 0 := by
  intro h
  have h' := congrArg (fun M : Gram (I 2) ↦ M (false,0) (true,0)) h
  simp [cross] at h'

private theorem paired_add {T : Gram (I 2)} (ht : Paired T) (t : ℝ) :
    Paired (T + t • cross) := by
  refine ⟨fun p ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp [cross, ht.1]
  · simp [cross, ht.2.1]
  · simp [cross, ht.2.2 i j]

theorem two_extreme {T : Gram (I 2)}
    (he : T ∈ Set.extremePoints ℝ {M : Gram (I 2) | M.PosSemidef ∧ Paired M}) :
    T.rank ≤ 3 := by
  by_contra! hn
  have hcard : Fintype.card (I 2) = 4 := by simp [I]
  have hr : T.rank = 4 := le_antisymm (T.rank_le_card_height.trans_eq hcard) hn
  obtain ⟨A, hA, hrA⟩ := full_factor (M := T) ⟨he.1.1,he.1.2.1⟩ hr
  obtain ⟨B, hB⟩ := full_right_inverse hrA
  have hBA : B * A = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by rw [Fintype.card_fin, hcard])).mp hB
  let H := Bᴴ * cross * B
  have hh : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul B
    (Matrix.IsHermitian.ext fun i j ↦ by simp [cross, eq_comm])
  have hc : Aᴴ * H * A = cross := by
    calc
      _ = (B*A)ᴴ * cross * (B*A) := by simp only [H, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hBA, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hnH : H ≠ 0 := by
    intro hz
    apply cross_ne
    rw [← hc,hz,Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨t,ht,hp,hm⟩ := perturb_interval hh hnH
  have hp' : (T + t • cross).PosSemidef := by
    simpa only [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, hA, hc] using hp.conjTranspose_mul_mul_same A
  have hm' : (T - t • cross).PosSemidef := by
    simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, hA, hc] using hm.conjTranspose_mul_mul_same A
  have hpT := paired_add he.1.2 t
  have hmT : Paired (T - t • cross) := by simpa [sub_eq_add_neg] using paired_add he.1.2 (-t)
  have h := he.2 ⟨hp',hpT⟩ ⟨hm',hmT⟩ (perturb_segment _ _)
  exact cross_ne ((smul_eq_zero.mp (add_left_cancel (h.trans (add_zero _).symm))).resolve_left ht.ne')

theorem two (T : Matrix (I 2) (I 2) ℂ) (hp : T.PosSemidef) (ht : Paired T) :
    T ∈ convexHull ℝ {M | ∃ (s : ℂ) (u : Fin 2 → ℂ), ‖s‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧
      M = Matrix.vecMulVec (phase s u) (star (phase s u))} := by
  let : LocallyConvexSpace ℝ (Gram (I 2)) :=
    inferInstanceAs (LocallyConvexSpace ℝ (I 2 → I 2 → ℂ))
  let S := {M : Gram (I 2) | M.PosSemidef ∧ Paired M}
  have hs : S.extremePoints ℝ ⊆ convexHull ℝ (atoms 2) :=
    fun M h ↦ short (by decide) (by decide) M h.1.1 h.1.2 (two_extreme h)
  have hm : T ∈ closure (convexHull ℝ (S.extremePoints ℝ)) := by
    rw [closure_convexHull_extremePoints (show IsCompact S from paired_compact 2) (paired_convex 2)]
    exact ⟨hp,ht⟩
  exact closure_minimal (convexHull_min hs (convex_convexHull ℝ _))
    (compact_hull (atoms_compact 2)).isClosed hm

theorem two_contact (T : Matrix (I 2) (I 2) ℂ) (hp : T.PosSemidef) (ht : Paired T) :
    ∃ (s : ℂ) (u : Fin 2 → ℂ), ‖s‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧
      phase s u ∈ LinearMap.range T.mulVecLin :=
  atoms_contact T (two T hp ht)

end CutShort
