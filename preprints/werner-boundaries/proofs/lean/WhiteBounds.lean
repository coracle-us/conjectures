import Witness

/-! # A uniform bound for the noise contribution -/
noncomputable section
open Finset
namespace WBBoundary
variable {α Y : Type*} [Fintype α] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {r : ℕ} {C H : ℝ}

theorem combination_bound (_hc : 0 ≤ C) (U : Finset α) (v : α → ℂ) (y : α → Y)
    (hv : ∀ i ∈ U, ‖v i‖ ≤ C) :
    ‖∑ i ∈ U, v i • y i‖ ^ 2 ≤ Fintype.card α * C^2 * signal y := by
  have h1 : ‖∑ i ∈ U, v i • y i‖ ≤ ∑ i ∈ U, C * ‖y i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hv i hi) (norm_nonneg _)
  have h2 := sum_mul_sq_le_sq_mul_sq U (fun _ => C) (fun i => ‖y i‖)
  rw [sum_const,nsmul_eq_mul] at h2
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans (h2.trans ?_)
  have hn : (U.card:ℝ) ≤ Fintype.card α := by exact_mod_cast card_le_univ U
  exact mul_le_mul (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)

theorem defect_le (c : Circuits α r C) (y : α → Y) (h : signal y ≤ H) :
    defect c y ≤ Kmax (Fintype.card α) r C H := by
  have hc := zero_le_one.trans c.size
  have h1 : ‖∑ i, y i‖^2 ≤ Fintype.card α * C^2 * H := by
    have h' := combination_bound hc univ (fun _ => 1) y (fun _ _ => by simpa using c.size)
    simp only [one_smul] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left h (by positivity))
  let P := powersetCard (r+1) (univ : Finset α)
  have h2 : (∑ U ∈ P, ‖∑ i ∈ U, c.coeff U i • y i‖ ^ 2) ≤
      ∑ _ ∈ P, Fintype.card α * C^2 * H := by
    apply sum_le_sum
    intro U hU
    exact (combination_bound hc U _ y (c.upper U (mem_powersetCard.mp hU).2)).trans
      (mul_le_mul_of_nonneg_left h (by positivity))
  refine (add_le_add h1 h2).trans ?_
  unfold P Kmax
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ]
  exact le_of_eq (by ring)

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {A : Set X} {z : X} {L : Readings X}

theorem nonnegative_hull (f : X →ₗ[ℝ] ℝ) (g : ∀ x ∈ A, 0 ≤ f x)
    (hz : z ∈ PointedCone.hull ℝ A) : 0 ≤ f z := by
  let K : PointedCone ℝ X :=
    { carrier := {x | 0 ≤ f x}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        rw [Set.mem_ofPred_eq,map_add]
        exact add_nonneg hx hy
      smul_mem' := by
        rintro ⟨t,ht⟩ x hx
        change 0 ≤ f (t • x)
        rw [map_smul,smul_eq_mul]
        exact mul_nonneg ht hx }
  have hh : PointedCone.hull ℝ A ≤ K := Submodule.span_le.mpr (fun _ hx => g _ hx)
  exact hh hz

theorem Readings.noise_bounds (c : Circuits α r C)
    (g : ∀ x ∈ A, ∃ y : α → Y, L.R x = signal y ∧ L.K x = defect c y ∧
      signal y ≤ H * L.mass x)
    (hz : z ∈ PointedCone.hull ℝ A) :
    0 ≤ L.R z ∧ L.R z ≤ H * L.mass z ∧ 0 ≤ L.K z ∧
      L.K z ≤ Kmax (Fintype.card α) r C H * L.mass z := by
  refine ⟨nonnegative_hull _ ?_ hz,?_,nonnegative_hull _ ?_ hz,?_⟩
  · intro x hx
    obtain ⟨y,hr,_⟩ := g x hx
    rw [hr]
    exact signal_nonneg _
  · apply sub_nonneg.mp
    apply nonnegative_hull (H • L.mass - L.R) _ hz
    intro x hx
    obtain ⟨y,hr,_,he⟩ := g x hx
    exact sub_nonneg.mpr (hr.le.trans he)
  · intro x hx
    obtain ⟨y,_,hk,_⟩ := g x hx
    rw [hk]
    exact defect_nonneg _ _
  apply sub_nonneg.mp
  apply nonnegative_hull (Kmax (Fintype.card α) r C H • L.mass - L.K) _ hz
  intro x hx
  obtain ⟨y,_,hk,he⟩ := g x hx
  apply sub_nonneg.mpr
  exact (hk.le.trans (defect_le c y he)).trans (le_of_eq (by rw [LinearMap.smul_apply,smul_eq_mul]; unfold Kmax; ring))

end WBBoundary
