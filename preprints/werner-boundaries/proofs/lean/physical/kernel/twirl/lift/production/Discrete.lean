import ProductionCost

/-! # A fully product realization with cost given by a principal cofactor -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
namespace WBBoundary.Production
variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] {q i j : ι}

variable {S : Finset ι} {P : Mat S} {k : ι} {e : Others q ≃ Levels S}

def without (q : ι) : Finset ι := univ.erase q

theorem mem_without : i ∈ without q ↔ i ≠ q := by simp [without]

def omitSite (q : ι) : Others q ≃ ↥(without q) where
  toFun a := ⟨a.val,mem_without.mpr a.property⟩
  invFun a := ⟨a.val,mem_without.mp a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def rows (S : Finset ι) (v : ι → Local S) : Mat S := Matrix.of fun i j => v i.val j

omit [Fintype ι] [DecidableEq ι] in
theorem row_rows (v : ι → Local S) (s : S) :
    rowVector (rows S v) s = v s.val := rfl

theorem independent_rows {δ : Type} [DecidableEq δ] [Fintype δ] {P : Mat δ}
    (hP : P.det ≠ 0) : LinearIndependent ℂ (rowVector P) := by
  have h : LinearIndependent ℂ P.row :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hP))
  let e := (EuclideanSpace.equiv δ ℂ).symm.toLinearEquiv
  exact h.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)

theorem common_minor {v : ι → Local (without q)} (hv : ∑ i, v i = 0)
    (hP : (rows (without q) v).det ≠ 0) (i : ι) :
    amplitude (omitSite q) i (simple v) = (rows (without q) v).det • v i := by
  let e := omitSite q
  let d := (rows (without q) v).det
  have hq : amplitude e q (simple v) = d • v q := by
    rw [simple_anchor]
    have he : square e v = (rows (without q) v).submatrix e e := rfl
    rw [he,Matrix.det_submatrix_equiv_self]
  let w := fun j => amplitude e j (simple v) - d • v j
  have hz : ∑ j, w j = 0 := by
    unfold w
    rw [sum_sub_distrib,amplitude_sum,← Finset.smul_sum,hv,smul_zero,sub_zero]
  have he : ∑ a : ↥(without q), (cofactor e a v - d) • rowVector (rows (without q) v) a = 0 := by
    calc
      _ = ∑ a : ↥(without q), w a := by
        apply sum_congr rfl
        intro a _
        rw [sub_smul,row_rows]
        unfold w
        rw [simple_amplitude]
      _ = ∑ j ∈ without q, w j := (sum_subtype _ (fun _ => Iff.rfl) _).symm
      _ = ∑ j, w j := by
        apply sum_subset (subset_univ _)
        intro j _ hj
        have : j = q := by simpa [without] using hj
        exact this.symm ▸ sub_eq_zero.mpr hq
      _ = 0 := hz
  by_cases hi : i = q
  · exact hi.symm ▸ hq
  have h := Fintype.linearIndependent_iff.mp (independent_rows hP) _ he
    (⟨i,mem_without.mpr hi⟩ : ↥(without q))
  rw [simple_amplitude,show cofactor (omitSite q) i v = d from sub_eq_zero.mp h]

theorem discrete_production (π : Setoid ι) {v : ι → Local (without q)} (hv : ∑ i, v i = 0)
    (hP : (rows (without q) v).det ≠ 0) {R : ℝ} (hR : ∀ i, ‖v i‖ ≤ R) :
    ∃ X ∈ tested ↥(without q) {π}, Y X = gramOf v ∧
      ‖(rows (without q) v).det‖^2 * X.trace.re ≤ (R ^ Fintype.card ι)^2 := by
  let d := (rows (without q) v).det
  let x := d⁻¹ • simple v
  have he (i : ι) : amplitude (omitSite q) i x = v i := by
    unfold x d
    rw [map_smul,common_minor hv hP,inv_smul_smul₀ hP]
  have hb : ‖d‖ * ‖x‖ ≤ R ^ Fintype.card ι := by
    unfold x
    rw [norm_smul,norm_inv,mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hP),simple_norm]
    exact (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hR i)).trans
      (by rw [prod_const,card_univ])
  refine ⟨proj x,PointedCone.subset_hull ⟨π,Set.mem_singleton _,x,
    scaled_block q _ (simple_blocks π _),rfl⟩,?_,?_⟩
  · simp only [Y_amplitude (omitSite q) x,he]
  rw [proj_trace,← Complex.ofReal_pow,Complex.ofReal_re,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb _

end WBBoundary.Production
