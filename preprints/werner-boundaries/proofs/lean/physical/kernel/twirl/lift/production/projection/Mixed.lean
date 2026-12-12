import Extraction

/-! # Projected and residual contributions with a common trace budget -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Projection
variable {ι β J : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] [Nonempty β] {q i j : ι}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [FiniteDimensional ℂ J]
  {S : Finset ι} {π : Setoid ι} {f : ι → ι} {w : ι → J} {R : ℝ}

omit [Nonempty β] in
theorem nonnegative {X : Operator ι β} (hx : X ∈ tested β {π}) : 0 ≤ X.trace.re :=
  (norm_nonneg _).trans (norm_le_trace (tested_positive hx))

theorem combine_estimates {m d b c u v t : ℝ} (_hm : 0 < m) (hm1 : m ≤ 1)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : m ≤ d*t) (hb : d*u ≤ b) (hc : v ≤ c) :
    m * (u+v) ≤ b*t+c := by
  rw [mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_right hd hu).trans ?_)
    ((mul_le_of_le_one_left hv hm1).trans hc)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hb ht

theorem projected_operator (e : Others q ≃ Levels S) (hf : Partners π S f)
    (hw : ∑ i, w i = 0) (hb : ∀ i, 2 * ‖w i‖ ≤ R)
    (hi : IndependentOn w S) {T : Local S →ₗᵢ[ℂ] J}
    (ht : ∀ s : S, T (pull T (w s.val)) = w s.val) :
    ∃ X ∈ tested (Levels S) {π}, Y X = gramOf (pull T ∘ w) ∧
      ‖(rows S (pull T ∘ w)).det‖^2 * X.trace.re ≤ capacity π e f R ^ 2 := by
  have hb' : ∀ i, ‖(pull T ∘ w) i‖ ≤ R := by
    intro i
    exact (pull_bound _ _).trans (by linarith [norm_nonneg (w i),hb i])
  have hy : ∑ i, (pull T ∘ w) i = 0 := by
    simp only [Function.comp_apply,← map_sum,hw,map_zero]
  exact gram_production e hf (projected_determinant hi ht) hy
    (fun s => ⟨1,by rw [one_smul,row_rows]⟩) (fun s => hb' s.val) hb'

theorem mixed_exact (e : Others q ≃ Levels S) (hf : Partners π S f)
    (s : S) (hw : ∑ i, w i = 0) (hi : IndependentOn w S) :
    Makes (Levels S) {π} (gramOf w) := by
  let R := 1 + ∑ i, 2 * ‖w i‖
  have hR : 1 ≤ R := le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  have hb : ∀ i, 2 * ‖w i‖ ≤ R := fun i =>
    (single_le_sum (f := fun j => 2 * ‖w j‖) (fun _ _ => by positivity) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨T,ht⟩ := exists_frame hi
  obtain ⟨X,hX,hx,_⟩ := projected_operator e hf hw hb hi ht
  obtain ⟨Z,hZ,hz,_⟩ := residual_operator e hf s hR hw hb ht
  exact ⟨_,(tested _ _).add_mem hX hZ,by rw [Y_add,hx,hz,← gram_split]⟩

def budget (π : Setoid ι) (e : Others q ≃ Levels S)
    (f : ι → ι) (A : Tests J S) (R : ℝ) : ℝ :=
  capacity π e f R ^ 2 * scale A ^ 2 + Module.finrank ℂ J * capacity π e f R ^ 2

theorem mixed_upper (e : Others q ≃ Levels S) (hf : Partners π S f)
    (s : S) (hR : 1 ≤ R) (hw : ∑ i, w i = 0) (hb : ∀ i, 2 * ‖w i‖ ≤ R)
    {m : ℝ} (hm : m ∈ Set.Ioc 0 1) (A : Tests J S) (hd : m ≤ ‖(samples A w).det‖^2) :
    ∃ X ∈ tested (Levels S) {π}, Y X = gramOf w ∧ X.trace.re * m ≤ budget π e f A R := by
  have hi := samples_independent (A:=A) (w:=w) (by
    intro h
    rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hd
    exact hm.1.not_ge hd)
  obtain ⟨T,ht⟩ := exists_frame hi
  obtain ⟨X,hX,hx,hbX⟩ := projected_operator e hf hw hb hi ht
  obtain ⟨Z,hZ,hz,hbZ⟩ := residual_operator e hf s hR hw hb ht
  refine ⟨_,(tested _ _).add_mem hX hZ,by rw [Y_add,hx,hz,← gram_split],?_⟩
  rw [trace_add,Complex.add_re,mul_comm]
  exact combine_estimates hm.1 hm.2 (sq_nonneg _) (nonnegative hX) (nonnegative hZ)
    (hd.trans (volume_bound A ht)) hbX hbZ

end WBBoundary.Projection
