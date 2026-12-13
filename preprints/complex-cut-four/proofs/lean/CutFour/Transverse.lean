import CutFour.Four
import CutFour.Area

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


open CutLever (cost cost_eq_of_solve)

theorem phase_detects {n : Vec} (hn : n ≠ 0) : ∃ x : Vec, UnitPhase x ∧ star x ⬝ᵥ n ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, n i ≠ 0 := Function.ne_iff.mp hn
  let u : Vec := fun _ => 1
  let v : Vec := fun j => if j = i then (-1:ℂ) else 1
  have hu : UnitPhase u := fun j => norm_one
  have hv : UnitPhase v := by intro j;unfold v;split <;> simp
  by_cases ha : star u ⬝ᵥ n = 0
  · refine ⟨v,hv,fun hb => hi ?_⟩
    have he : star u - star v = Pi.single i (2:ℂ) := by
      ext j
      by_cases hj : j=i
      · subst j;simp [u,v];norm_num
      · simp [u,v,hj]
    have h := congrArg (fun w => w ⬝ᵥ n) he
    rw [sub_dotProduct,ha,hb,sub_zero,single_dotProduct] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
  · exact ⟨u,hu,ha⟩

theorem transverse {R : Out} (hr : R.rank = 3) :
    ∃ x : Vec, UnitPhase x ∧ ∃ n : Vec, R *ᵥ n = 0 ∧ star x ⬝ᵥ n = 1 := by
  have hi : ¬Function.Injective R.mulVec := by
    intro hi
    have h := Matrix.rank_of_isUnit _ (Matrix.mulVec_injective_iff_isUnit.mp hi)
    rw [hr,Fintype.card_fin] at h
    contradiction
  obtain ⟨u,v,he,hne⟩ := Function.not_injective_iff.mp hi
  have h0 : R *ᵥ (u-v) = 0 := by rw [Matrix.mulVec_sub,he,sub_self]
  obtain ⟨x,hx,h⟩ := phase_detects (sub_ne_zero.mpr hne)
  refine ⟨x,hx,(star x ⬝ᵥ (u-v))⁻¹ • (u-v),?_,?_⟩
  · rw [Matrix.mulVec_smul,h0,smul_zero]
  · rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ h]

def added (R : Out) (x : Vec) (t : ℝ) := (1-t) • R + t • atom x

theorem added_diag {R : Out} {x : Vec} (hd : ∀ i, R i i = 1) (hx : UnitPhase x)
    (t : ℝ) (i : Fin 4) : added R x t i i = 1 := by
  simp [added,hd,atom_unit hx,Complex.real_smul]

theorem added_full {R : Out} {x n : Vec} (hp : R.PosSemidef) (hr : R.rank = 3)
    (hx : UnitPhase x) (hn : R *ᵥ n = 0) (he : star x ⬝ᵥ n = 1)
    {t : ℝ} (ha : 0 < t) (hb : t < 1) :
    (added R x t).PosDef ∧ remMat (added R x t) x = (1-t) • R := by
  have huv : (added R x t).PosSemidef := (hp.smul (sub_nonneg.mpr hb.le)).add
    ((CutFour.atom_psd _).smul ha.le)
  have hs : added R x t *ᵥ (t⁻¹ • n) = x := by
    rw [Matrix.mulVec_smul,added,Matrix.add_mulVec,Matrix.smul_mulVec,hn,smul_zero,zero_add,
      Matrix.smul_mulVec,atom,CutLever.outer_vec,he,one_smul,inv_smul_smul₀ ha.ne']
  have hw : weight (added R x t) x = t := by
    rw [weight,cost_eq_of_solve _ _ huv hs,dotProduct_smul,he,Complex.real_smul,mul_one,
      Complex.ofReal_re,inv_inv]
  have hm : remMat (added R x t) x = (1-t) • R := by
    rw [remMat,hw,added,add_sub_cancel_right]
  refine ⟨?_,hm⟩
  have hc := CutLever.sub_rank_add_one _ x huv (phase_nonzero hx) ⟨_,hs⟩
  change (added R x t).rank = (remMat (added R x t) x).rank + 1 at hc
  have hk : ((1-t:ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hb).ne'
  rw [hm,← Complex.coe_smul, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_iff_ne_zero.mpr hk),hr] at hc
  by_contra hn'
  exact (rank_singular huv hn').ne hc

theorem scaled_weight {R : Out} {y : Vec} (hp : R.PosSemidef) (hy : ∃ v, R *ᵥ v = y)
    {s : ℝ} (hs : 0 < s) : weight (s • R) y = s * weight R y := by
  obtain ⟨v,hv⟩ := hy
  have he : (s • R) *ᵥ (s⁻¹ • v) = y := by
    rw [Matrix.smul_mulVec,Matrix.mulVec_smul,hv,smul_inv_smul₀ hs.ne']
  rw [weight,weight,cost_eq_of_solve _ _ (hp.smul hs.le) he, cost_eq_of_solve _ _ hp hv,
    dotProduct_smul,Complex.smul_re,smul_eq_mul,mul_inv_rev,inv_inv,mul_comm]

end CutTorus
