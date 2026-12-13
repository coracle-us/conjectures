import Multiplier.Activation
import Multiplier.Success

/-! Strict positivity for interior auxiliary states and the separable limit. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix
open scoped ComplexOrder Topology

variable {a s : ℕ} {p : ℝ}

theorem pt_Q_posDef (ha : 2 ≤ a) : (Schmidt.pt (Schmidt.Q a)).PosDef := by
  let F := Schmidt.flipOp (Fin a)
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have ha'' : (0:ℝ) < a := by linarith
  have h1 := posSemidef_conjTranspose_mul_self (1 - F)
  rw [conjTranspose_sub,conjTranspose_one,Schmidt.flip_adjoint,Schmidt.antisym_square] at h1
  have h2 := h1.smul (show (0:ℝ) ≤ 2⁻¹ by norm_num)
  rw [←smul_assoc,Complex.real_smul] at h2
  norm_num at h2
  have he : Schmidt.pt (Schmidt.Q a) =
      ((a:ℝ)^2-1)⁻¹ • ((1 - (a:ℝ)⁻¹) • (1 : Schmidt.Op (Fin a)) +
        (a:ℝ)⁻¹ • (1 - F)) := by
    rw [Schmidt.pt_Q,Schmidt.pt_P,smul_sub,sub_smul,one_smul]
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Complex.real_smul,
      smul_eq_mul,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_pow,
      Complex.ofReal_natCast,Complex.ofReal_one,F]
    ring
  rw [he]
  have hc : 0 < 1 - (a:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha')
  have hc' : 0 < ((a:ℝ)^2-1)⁻¹ := inv_pos.mpr (by nlinarith)
  exact ((PosDef.one.smul hc).add_posSemidef (h2.smul (by positivity))).smul hc'

set_option maxHeartbeats 500000 in
theorem auxiliary_posDef (ha : 2 ≤ a) (hs : 2 ≤ s) (hp : 0 ≤ p)
    (hl : p < endpoint a s) : (pt (tau a s p)).PosDef := by
  have h0 : (pt (tau a s 0)).PosDef := by
    change (Schmidt.pt (Schmidt.line a (a*s) 0)).PosDef
    rw [Schmidt.line_zero,Schmidt.pt_box,Schmidt.box]
    exact ((pt_Q_posDef ha).kronecker (pt_Q_posDef (ha.trans (dim_lt ha hs).le))).submatrix
      (Equiv.prodProdProdComm (Fin a) (Fin (a*s)) (Fin a) (Fin (a*s))).injective
  let e := endpoint a s
  have he : 0 < e := endpoint_pos ha hs
  have h1 := (tau_costs (show Admissible a s e from ⟨ha,hs,he,le_rfl⟩)).1.2
  have hm : tau a s p = (1-p/e) • tau a s 0 + (p/e) • tau a s e := by
    rw [tau_mix a s p,tau_mix a s e,mix,mix,smul_add,smul_smul,smul_smul,
      div_mul_cancel₀ _ he.ne',←add_assoc,←add_smul]
    have ht : 1 - p / e + p / e * (1 - e) = 1 - p := by
      rw [mul_sub,mul_one,div_mul_cancel₀ _ he.ne']
      ring
    rw [ht]
  rw [hm,map_add,map_smul,map_smul]
  exact (h0.smul (sub_pos.mpr ((div_lt_one he).mpr hl))).add_posSemidef
    (h1.smul (div_nonneg hp he.le))

theorem separable_limit (ha : 2 ≤ a) (hs : 2 ≤ s) :
    Exact 1 (tau a s 0) ∧ Exact 1 (pt (tau a s 0)) ∧
    Filter.Tendsto (tau a s) (𝓝[>] 0) (𝓝 (tau a s 0)) ∧
    Filter.Tendsto (fun q => pt (tau a s q)) (𝓝[>] 0) (𝓝 (pt (tau a s 0))) := by
  have hc : Continuous (tau a s) := by
    unfold tau Schmidt.line
    fun_prop
  have hc' : Continuous fun q => pt (tau a s q) := pt.continuous_of_finiteDimensional.comp hc
  exact ⟨(tau_zero ha hs).1,(tau_zero ha hs).2,hc.continuousWithinAt,hc'.continuousWithinAt⟩

end Multiplier
