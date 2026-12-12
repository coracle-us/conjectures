import CompactOrbit

/-! # Minimizing the Frobenius norm on the convex collective orbit -/
noncomputable section
open Matrix Finset WBDispersion WBDispersion.Permutations
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace WBBoundary.Collective
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem rotate_rotate (U V : Square α) (X : Operator ι α) :
    rotate U (rotate V X) = rotate (U*V) X := by
  unfold rotate
  rw [← power_mul,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq α] in
theorem rotate_sum {γ : Type} [Fintype γ] (U : Square α)
    (w : γ → ℝ) (X : γ → Operator ι α) :
    rotate U (∑ i, w i • X i) = ∑ i, w i • rotate U (X i) := by
  simp only [rotate,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul]

theorem orbit_hull_stable {ρ σ : Operator ι α} (h : σ ∈ convexHull ℝ (orbit ρ))
    {U : Square α} (hu : Uᴴ*U = 1) : rotate U σ ∈ convexHull ℝ (orbit ρ) := by
  obtain ⟨γ,fg,w,z,hw,hn,hz,rfl⟩ := mem_convexHull_iff_exists_fintype.mp h
  rw [rotate_sum]
  refine mem_convexHull_of_exists_fintype w _ hw hn ?_ rfl
  intro i
  obtain ⟨V,hV,he⟩ := hz i
  refine ⟨U * V,?_,?_⟩
  · change (U*V)ᴴ * (U*V) = 1
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul]
    exact hV
  exact (rotate_rotate U V ρ).symm.trans (congrArg (rotate U) he)

def energy (A : Operator ι α) : ℝ := (A*Aᴴ).trace.re

omit [DecidableEq α] in
theorem energy_pos {A : Operator ι α} (h : A ≠ 0) : 0 < energy A := by
  have ht : 0 < (A*Aᴴ).trace :=
    lt_of_le_of_ne (posSemidef_self_mul_conjTranspose A).trace_nonneg
      (Ne.symm (mt trace_mul_conjTranspose_self_eq_zero_iff.mp h))
  exact (Complex.pos_iff.mp ht).1

omit [DecidableEq α] in
theorem energy_continuous : Continuous (energy (ι:=ι) (α := α)) := by
  unfold energy
  apply Complex.continuous_re.comp
  simp only [trace,diag_apply]
  fun_prop

omit [DecidableEq α] in
theorem energy_midpoint (A B : Operator ι α) :
    energy (A-B) + 4*energy ((1/2:ℝ) • A + (1/2:ℝ) • B) =
      2*energy A + 2*energy B := by
  simp only [energy,conjTranspose_sub,conjTranspose_add,conjTranspose_smul,star_trivial,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,smul_mul_assoc,mul_smul_comm,
    trace_sub,trace_add,trace_smul,Complex.sub_re,Complex.add_re,Complex.smul_re,smul_eq_mul]
  ring

theorem rotate_energy {U : Matrix α α ℂ} (hu : Uᴴ*U = 1) (A : Operator ι α) :
    energy (rotate U A) = energy A := by
  have hp : (powerOp (ι:=ι) U)ᴴ * powerOp U = 1 := by
    rw [powerOp,collective_star,collective_mul,hu,collective_one]
  have hm (X : Operator ι α) : (powerOp U)ᴴ * (powerOp U * X) = X := by
    rw [← Matrix.mul_assoc,hp,Matrix.one_mul]
  simp only [energy,rotate,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc,hm]
  rw [trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,hp,Matrix.mul_one]

theorem minimizer_invariant {ρ σ : Operator ι α} (h : σ ∈ convexHull ℝ (orbit ρ))
    (hm : IsMinOn energy (convexHull ℝ (orbit ρ)) σ) : Werner σ := by
  intro U hu
  change rotate U σ = σ
  have hv := mul_eq_one_comm.mp hu
  by_contra hne
  have hp := energy_pos (sub_ne_zero.mpr hne)
  have hc := (convex_convexHull ℝ (orbit ρ)) (orbit_hull_stable h hv) h
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hmid := energy_midpoint (rotate U σ) σ
  rw [rotate_energy hv] at hmid
  have hle : energy σ ≤ energy ((1/2:ℝ) • rotate U σ + (1/2:ℝ) • σ) := hm hc
  linarith

theorem invariant_average [Nonempty α] (ρ : Operator ι α) :
    ∃ σ ∈ convexHull ℝ (orbit ρ), Werner σ := by
  have hn : (convexHull ℝ (orbit ρ)).Nonempty := by
    exact ⟨rotate 1 ρ,subset_convexHull ℝ _ ⟨1,show (1 : Square α)ᴴ * 1 = 1 by simp,rfl⟩⟩
  obtain ⟨σ,hs,hm⟩ := (compact_orbit_hull ρ).exists_isMinOn hn energy_continuous.continuousOn
  exact ⟨σ,hs,minimizer_invariant hs hm⟩

end WBBoundary.Collective
