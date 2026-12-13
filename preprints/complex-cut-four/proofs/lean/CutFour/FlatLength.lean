import CutFour.FlatSaturation

/-! # Exact length by lifting each atom

A weighted decomposition of length r gives a paired lift of rank at most r,
even if some weights vanish. Thus the four displayed atoms are optimal.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutFlat
open CutShort (I Paired phase paired_convex)
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

private theorem unit_conj {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj', h]
  simp

private theorem phase_paired {n : ℕ} {s : ℂ} {u : Fin n → ℂ}
    (hs : ‖s‖ = 1) (hu : ∀ i, ‖u i‖ = 1) :
    Paired (Matrix.vecMulVec (phase s u) (star (phase s u))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a,i⟩
    apply unit_conj
    cases a <;> simp [phase, hu, hs]
  · intro i j
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, phase,
      Bool.false_eq_true, ↓reduceIte, map_mul]
    calc
      _ = (s * conj s) * (u i * conj (u j)) := by rw [unit_conj hs, one_mul]
      _ = _ := by ring
  · intro i j
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, phase,
      Bool.false_eq_true, ↓reduceIte, map_mul]
    calc
      _ = conj s * (u i * conj (u i)) := by ring
      _ = conj s * (u j * conj (u j)) := by rw [unit_conj (hu i), unit_conj (hu j)]
      _ = _ := by ring

def complete (u : Fin 4 → ℂ) : I 3 → ℂ :=
  phase (u 3 * conj (u 0)) (fun i : Fin 3 ↦ u i.castSucc)

theorem complete_proj {u : Fin 4 → ℂ} (hu : ∀ i, ‖u i‖ = 1) (i : Fin 4) :
    complete u (pick i) = u i := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change u 3 * conj (u 0) * u 0 = u 3
    rw [mul_assoc, Complex.conj_mul', hu]
    simp

private theorem complete_paired {u : Fin 4 → ℂ} (hu : ∀ i, ‖u i‖ = 1) :
    Paired (Matrix.vecMulVec (complete u) (star (complete u))) := by
  unfold complete
  exact phase_paired (by simp [hu]) fun i ↦ hu i.castSucc

variable {K : Type} [Fintype K] {w : K → ℝ} {v : K → Fin 4 → ℂ}

def lifted (w : K → ℝ) (v : K → Fin 4 → ℂ) : Matrix (I 3) (I 3) ℂ :=
  ∑ k, w k • Matrix.vecMulVec (complete (v k)) (star (complete (v k)))

theorem lifts_of_represents (h : Represents w v) : Lifts (lifted w v) := by
  have hp : lifted w v ∈ {M : Matrix (I 3) (I 3) ℂ | M.PosSemidef ∧ Paired M} := by
    exact (paired_convex 3).sum_mem (fun k _ ↦ h.1 k) h.2.1 fun k _ ↦
      ⟨Matrix.posSemidef_vecMulVec_self_star _, complete_paired (h.2.2.1 k)⟩
  refine ⟨hp.1,hp.2,?_⟩
  rw [← h.2.2.2]
  ext i j
  simp only [Matrix.submatrix_apply, lifted, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, complete_proj (h.2.2.1 _)]

theorem lifted_rank_le (w : K → ℝ) (v : K → Fin 4 → ℂ) :
    (lifted w v).rank ≤ Fintype.card K := by
  let U : Matrix (I 3) K ℂ := Matrix.of fun i k ↦ w k • complete (v k) i
  let V : Matrix (I 3) K ℂ := Matrix.of fun i k ↦ complete (v k) i
  have he : lifted w v = U * Vᴴ := by
    ext i j
    simp only [lifted, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, U, V, Matrix.of_apply, smul_mul_assoc]
  rw [he]
  exact (Matrix.rank_mul_le_left U Vᴴ).trans U.rank_le_card_width

theorem length_ge (h : Represents w v) : 4 ≤ Fintype.card K := by
  obtain ⟨hp,ht,hx⟩ := lifts_of_represents h
  exact (lift_rank_ge hp ht hx).trans (lifted_rank_le w v)

theorem least_length :
    IsLeast {n : ℕ | ∃ (w : Fin n → ℝ) (v : Fin n → Fin 4 → ℂ), Represents w v} 4 := by
  refine ⟨⟨_,_,four_atoms⟩, ?_⟩
  rintro n ⟨w,v,h⟩
  simpa using length_ge h

theorem exists_lift : ∃ T, Lifts T :=
  ⟨_, lifts_of_represents four_atoms⟩

theorem lift_rank {T : Matrix (I 3) (I 3) ℂ} (hp : T.PosSemidef) (ht : Paired T)
    (hx : T.submatrix pick pick = X) : T.rank = 4 := by
  apply le_antisymm _ (lift_rank_ge hp ht hx)
  rw [unique ⟨hp,ht,hx⟩ (lifts_of_represents four_atoms)]
  simpa using lifted_rank_le (fun _ : Fin 4 ↦ 1/4) atom

end
end CutFlat
