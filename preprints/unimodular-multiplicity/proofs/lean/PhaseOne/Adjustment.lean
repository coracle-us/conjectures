import PhaseOne.Cayley

/-! # Control of the correction on the entire ball -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PhaseOne

variable {m n : ℕ} {p q : ℕ → ℂ}

def phase (w : Vec n) : Vec n :=
  WithLp.toLp 2 (fun j : Fin n ↦ turn (quarter n j) (w j))

def residual (w : Vec n) : Vec n :=
  WithLp.toLp 2 (fun j : Fin n ↦ err (quarter n j) (w j))

def step (m : ℕ) (w : Vec n) : Vec n := w - proj m n (phase w)

variable {w v : Vec n}

lemma coord_to_norm {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, ‖w j‖ ≤ c * ‖v j‖) :
    ‖w‖ ≤ c * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h j) 2

lemma quarter_sq (j : Fin n) : (quarter n j)^2 = (-1:ℂ)^j.val := by
  rw [quarter,takeV_apply,← pow_mul,mul_comm,pow_mul,Complex.I_sq]

lemma phase_formula (w : Vec n) :
    phase w = quarter n + (w - mirror w) + residual w := by
  ext j
  change turn (quarter n j) (w j) =
    quarter n j + (w j - (-1:ℂ)^j.val * conj (w j)) + err (quarter n j) (w j)
  rw [err,quarter_sq]
  ring

lemma step_formula (hw : w ∈ space m n) :
    step m w = proj m n (mirror w) - proj m n (quarter n) - proj m n (residual w) := by
  rw [step,phase_formula,map_add,map_add,map_sub,proj_self hw]
  abel

lemma point_small (hn : Long m n) (hw : w ∈ space m n) (hr : ‖w‖ ≤ 2/3) (j : Fin n) :
    ‖w j‖ ≤ 1/6 := by
  linarith [point_norm hn hw j]

lemma residual_le (hn : Long m n) (hw : w ∈ space m n) (hr : ‖w‖ ≤ 2/3) :
    ‖residual w‖ ≤ 1/3*‖w‖ := by
  apply coord_to_norm (by norm_num)
  intro j
  refine (err_bound (quarter_unit j) (w j)).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [point_small hn hw hr j]) (norm_nonneg _)

lemma residual_sub (hn : Long m n) (hw : w ∈ space m n) (hr : ‖w‖ ≤ 2/3)
    (hv : v ∈ space m n) (hs : ‖v‖ ≤ 2/3) :
    ‖residual w-residual v‖ ≤ 2/3*‖w-v‖ := by
  apply coord_to_norm (by norm_num)
  intro j
  refine (err_lip (quarter_unit j) (w j) (v j)).trans ?_
  change _ ≤ 2/3*‖w j-v j‖
  have h : ‖w j‖+‖v j‖ ≤ 1/3 := by
    linarith [point_small hn hw hr j,point_small hn hv hs j]
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg (w j-v j))]

lemma step_le (hn : Long m n) (hw : w ∈ space m n) (hr : ‖w‖ ≤ 2/3) :
    ‖step m w‖ ≤ 146/225 := by
  rw [step_formula hw]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) ((space m n).norm_starProjection_apply_le _)).trans ?_
  change ‖proj m n (mirror w)‖ + ‖proj m n (quarter n)‖ + ‖residual w‖ ≤ _
  linarith [quarter_bound hn,mirror_bound hn hw,residual_le hn hw hr]

lemma step_lip (hn : Long m n) (hw : w ∈ space m n) (hr : ‖w‖ ≤ 2/3)
    (hv : v ∈ space m n) (hs : ‖v‖ ≤ 2/3) :
    ‖step m w - step m v‖ ≤ 11/12*‖w-v‖ := by
  have he : step m w - step m v =
      proj m n (mirror (w-v)) - proj m n (residual w-residual v) := by
    rw [step_formula hw,step_formula hv,mirror_sub,map_sub,map_sub]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans (LE.le.trans
    (add_le_add (mirror_bound hn ((space m n).sub_mem hw hv))
    ((space m n).norm_starProjection_apply_le _)) ?_)
  linarith [residual_sub hn hw hr hv hs]

end PhaseOne
