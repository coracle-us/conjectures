import CutFour.Sic.Unique

/-! # The exposed face is a simplex of four projectors -/

noncomputable section
open scoped Matrix ComplexConjugate
namespace CutSic

/-- The diagonal and two off-diagonal entries determine all four weights. -/
theorem vertices_independent : LinearIndependent ℝ (fun i => atom (vertex i)) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  rw [Fin.sum_univ_four] at hf
  have h00 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => (A 0 0).re) hf
  have h03 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => (A 0 3).re) hf
  have g03 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => (A 0 3).im) hf
  have g13 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => (A 1 3).im) hf
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, atom, Matrix.vecMulVec_apply,
    Pi.star_apply, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    at h00 h03 g03 g13
  simp [vertex, lift] at h00 h03 g03 g13
  fin_cases i <;> simp <;> linarith only [h00, h03, g03, g13]

/-- The entire exposed face, including singular points. -/
theorem phase_face :
    {X | X ∈ convexHull ℝ phaseAtoms ∧ score X = 6} =
      convexHull ℝ (Set.range (fun i => atom (vertex i))) := by
  let S := Set.range (fun i => atom (vertex i))
  let T := convexHull ℝ S
  have hs : S ⊆ phaseAtoms := by
    rintro _ ⟨i, rfl⟩
    exact ⟨vertex i, vertex_norm i, rfl⟩
  have hsource : convexHull ℝ phaseAtoms ⊆ {X | score X ≤ 6 ∧ (score X = 6 → X ∈ T)} := by
    apply convexHull_min
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨phase_bound x hx, ?_⟩
      intro h
      obtain ⟨i, hi⟩ := (phase_equality x hx).mp h
      exact subset_convexHull ℝ S ⟨i, hi.symm⟩
    · intro A hA B hB a b ha hb hab
      obtain ⟨ha6, haT⟩ := hA
      obtain ⟨hb6, hbT⟩ := hB
      constructor
      · rw [score_combo]
        linarith only [mul_le_mul_of_nonneg_left ha6 ha, mul_le_mul_of_nonneg_left hb6 hb, hab]
      · intro he
        rw [score_combo] at he
        rcases ha.eq_or_lt with ha0 | ha'
        · have hb1 : b = 1 := by linarith only [hab, ha0]
          rw [← ha0, hb1, zero_smul, one_smul, zero_add]
          apply hbT
          rw [← ha0, hb1, zero_mul, one_mul, zero_add] at he
          exact he
        rcases hb.eq_or_lt with hb0 | hb'
        · have ha1 : a = 1 := by linarith only [hab, hb0]
          rw [← hb0, ha1, zero_smul, one_smul, add_zero]
          apply haT
          rw [← hb0, ha1, zero_mul, one_mul, add_zero] at he
          exact he
        have haeq : score A = 6 := by
          by_contra hne
          linarith only [he, hab, mul_lt_mul_of_pos_left (ha6.lt_of_ne hne) ha',
            mul_le_mul_of_nonneg_left hb6 hb]
        have hbeq : score B = 6 := by
          by_contra hne
          linarith only [he, hab, mul_lt_mul_of_pos_left (hb6.lt_of_ne hne) hb',
            mul_le_mul_of_nonneg_left ha6 ha]
        exact convex_convexHull ℝ S (haT haeq) (hbT hbeq) ha hb hab
  have htarget : T ⊆ {X | score X = 6} := by
    apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      exact vertex_score i
    · intro A hA B hB a b _ _ hab
      change score A = 6 at hA
      change score B = 6 at hB
      change score (a • A + b • B) = 6
      rw [score_combo, hA, hB, ← add_mul, hab, one_mul]
  apply Set.Subset.antisymm
  · rintro X ⟨hx, he⟩
    exact (hsource hx).2 he
  · intro X hx
    exact ⟨convexHull_mono hs hx, htarget hx⟩


/-- The contact point on the tetrahedral line lies in this exposed face. -/
theorem M_half_face : M (1/2) ∈ convexHull ℝ phaseAtoms ∧ score (M (1/2)) = 6 := by
  change M (1/2) ∈ {X | X ∈ convexHull ℝ phaseAtoms ∧ score X = 6}
  rw [phase_face]
  let S := Set.range (fun i => atom (vertex i))
  have hv (i : Fin 4) : atom (vertex i) ∈ convexHull ℝ S :=
    subset_convexHull ℝ S ⟨i, rfl⟩
  have hm {A B : Matrix (Fin 4) (Fin 4) ℂ}
      (ha : A ∈ convexHull ℝ S) (hb : B ∈ convexHull ℝ S) :
      (1/2 : ℝ) • (A + B) ∈ convexHull ℝ S := by
    rw [smul_add]
    exact convex_convexHull ℝ S ha hb (by norm_num) (by norm_num) (by norm_num)
  have h := hm (hm (hv 0) (hv 1)) (hm (hv 2) (hv 3))
  rw [← smul_add, smul_smul, ← add_assoc, show (1/2 : ℝ)*(1/2) = 1/4 by norm_num] at h
  rw [vertex_average]
  exact h

/-- Its unique coefficients in the exposed simplex are all equal. -/
theorem M_half_weights (w : Fin 4 → ℝ) (hw : ∑ i, w i • atom (vertex i) = M (1/2)) :
    ∀ i, w i = 1/4 := by
  have h : ∑ i, (w i - 1/4 : ℝ) • atom (vertex i) = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, hw, ← Finset.smul_sum, Fin.sum_univ_four, ← vertex_average, sub_self]
  intro i
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp vertices_independent)
    (fun j => w j - 1/4) h i)

end CutSic
