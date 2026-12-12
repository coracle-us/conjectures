import OneChange

/-! # A bounded numerator independent of singleton degeneracy -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
namespace WBBoundary.Production
variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] {q i j : ι}

variable {S : Finset ι} {P : Mat S} {k : ι} {e : Others q ≃ Levels S}

open scoped Classical
variable {π : Setoid ι} {f : ι → ι} {y : ι → Local S}

omit [DecidableEq β] in
theorem simple_norm (v : ι → Local β) : ‖simple v‖ = ∏ i, ‖v i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (prod_nonneg (fun _ _ => norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq,← Finset.prod_pow]
  simp only [simple_apply,norm_prod,← Finset.prod_pow,EuclideanSpace.norm_sq_eq]
  exact (Fintype.prod_sum (fun i b => ‖v i b‖^2)).symm

omit [DecidableEq ι] in
theorem coord_norm (x : Local S) : ‖coordinate S x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type,coord_left,coord_right]

def capacity (π : Setoid ι) (e : Others q ≃ Levels S) (f : ι → ι) (R : ℝ) : ℝ :=
  ∑ m : Choice π, ‖cost e f m‖ * ∏ i : ι, max R (max ‖spike S‖ ‖extra S i‖)

theorem template_bound {R : ℝ} (hp : ∀ s : S, ‖rowVector P s‖ ≤ R)
    (hy : ∀ i, ‖y i‖ ≤ R) (f : ι → ι) (o : Option ι) (i : ι) :
    ‖template f P y o i‖ ≤ max R (max ‖spike S‖ ‖extra S i‖) := by
  rw [template.eq_def]
  split
  · rw [coord_norm]; exact (hp _).trans (le_max_left _ _)
  cases o with
  | none => exact (le_max_right _ _).trans (le_max_right _ _)
  | some j =>
    simp only
    split
    · rw [coord_norm]; exact (hy i).trans (le_max_left _ _)
    split
    · exact (le_max_left _ _).trans (le_max_right _ _)
    exact (le_max_right _ _).trans (le_max_right _ _)

theorem built_bound (π : Setoid ι) (e : Others q ≃ Levels S) (f : ι → ι)
    {R : ℝ} (hp : ∀ s : S, ‖rowVector P s‖ ≤ R) (hy : ∀ i, ‖y i‖ ≤ R) :
    ‖built π e f P y‖ ≤ capacity π e f R := by
  unfold built capacity
  refine (norm_sum_le _ _).trans (sum_le_sum (fun m _ => ?_))
  rw [norm_smul,simple_norm]
  exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _)
    (fun i _ => template_bound hp hy _ _ i)) (norm_nonneg _)

omit [DecidableEq ι] [Fintype β] [DecidableEq β] in
theorem scaled_block (q : ι) (c : ℂ) {x : Ket ι β} (h : BlockProduct π x) :
    BlockProduct π (c • x) := by
  obtain ⟨a,ha,hx⟩ := h
  refine ⟨fun b u => (if b = Quotient.mk π q then c else 1) * a b u,?_,?_⟩
  · intro b u v h
    exact congrArg (fun z => (if b = Quotient.mk π q then c else 1) * z) (ha b u v h)
  intro u
  rw [PiLp.smul_apply,smul_eq_mul,hx,prod_mul_distrib]
  simp

theorem prescribed (e : Others q ≃ Levels S) (hf : Partners π S f) (hP : P.det ≠ 0)
    (hy : ∑ i, y i = 0) (hp : ∀ s : S, ∃ c : ℂ, y s = c • rowVector P s)
    {R : ℝ} (hp' : ∀ s : S, ‖rowVector P s‖ ≤ R) (hy' : ∀ i, ‖y i‖ ≤ R) :
    ∃ x : Ket ι (Levels S), BlockProduct π x ∧ (∀ i, amplitude e i x = coordinate S (y i)) ∧
      ‖P.det‖ * ‖x‖ ≤ capacity π e f R := by
  refine ⟨P.det⁻¹ • built π e f P y,scaled_block q _ (built_blocks ..),?_,?_⟩
  · intro i
    rw [map_smul,built_amplitude e hf hP hy hp,inv_smul_smul₀ hP]
  rw [norm_smul,norm_inv,mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hP)]
  exact built_bound _ _ _ hp' hy'

theorem gram_production (e : Others q ≃ Levels S) (hf : Partners π S f) (hP : P.det ≠ 0)
    (hy : ∑ i, y i = 0) (hp : ∀ s : S, ∃ c : ℂ, y s = c • rowVector P s)
    {R : ℝ} (hp' : ∀ s : S, ‖rowVector P s‖ ≤ R) (hy' : ∀ i, ‖y i‖ ≤ R) :
    ∃ X ∈ tested (Levels S) {π}, Y X = gramOf y ∧
      ‖P.det‖^2 * X.trace.re ≤ capacity π e f R ^ 2 := by
  obtain ⟨x,hx,he,hb⟩ := prescribed e hf hP hy hp hp' hy'
  refine ⟨proj x,PointedCone.subset_hull ⟨π,Set.mem_singleton _,x,hx,rfl⟩,?_,?_⟩
  · rw [Y_amplitude e]
    ext i j
    simp only [gramOf,Matrix.of_apply,he,coord_inner]
  rw [proj_trace,← Complex.ofReal_pow,Complex.ofReal_re,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb _

end WBBoundary.Production
