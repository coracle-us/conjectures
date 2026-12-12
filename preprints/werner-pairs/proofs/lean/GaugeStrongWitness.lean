import GaugeStrongAdjoint

/-! # A feasible trace-one witness attaining the minimum -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

variable {β ι : Type} [Fintype ι] [DecidableEq ι] {B : Coeff β ι}

theorem body_bundle (v : ι → Fin 3 → ℝ) (C : Lab β) :
    body (bundle v C) = C ⊗ₖ singletons (fun i => spin (v i)) := by
  simp only [body,bundle,smul_kronecker,spin_tensor,kron_sum,kronecker_smul]

variable [DecidableEq β]

theorem test_support (B : Coeff β ι) {A C : Lab β} (ha : A.IsHermitian) (hc : C.IsHermitian)
    (hp : (A+C).PosSemidef) (hm : (A-C).PosSemidef) {v : ι → Fin 3 → ℝ} (hv : UnitBloch v) :
    Separable (realize B (test A (bundle v C))) := by
  rw [realize_test,herm_eq ha,hermList_eq (bundle_herm hc _),body_bundle,
    sub_eq_add_neg,← neg_one_smul ℝ (C ⊗ₖ _),← smul_kronecker,neg_one_smul]
  exact conditional_separable (by rwa [← sub_eq_add_neg]) (by rwa [sub_neg_eq_add]) hv

variable [Fintype β] {g : Space β ι →ₗ[ℝ] ℝ}

theorem witnesses_plus (hg : ∀ x, Separable (realize B x) → 0 ≤ g x)
    (v : ι → Fin 3 → ℝ) (hv : UnitBloch v) :
    (dualG g + eval (dualY g) v).PosSemidef := by
  apply positive_by_trace ((dualG_herm g).add (eval_herm (dualY_herm g) v))
  intro A ha
  have hp := test_support B ha.isHermitian ha.isHermitian (ha.add ha)
    (by rw [sub_self]; exact PosSemidef.zero) hv
  have h := hg _ hp
  rw [dual_pair ha.isHermitian ha.isHermitian] at h
  rwa [Matrix.mul_add,trace_add,Complex.add_re]

theorem witnesses_minus (hg : ∀ x, Separable (realize B x) → 0 ≤ g x)
    (v : ι → Fin 3 → ℝ) (hv : UnitBloch v) :
    (dualG g - eval (dualY g) v).PosSemidef := by
  apply positive_by_trace ((dualG_herm g).sub (eval_herm (dualY_herm g) v))
  intro A ha
  have hp := test_support B ha.isHermitian ha.isHermitian.neg
    (by rw [add_neg_cancel]; exact PosSemidef.zero) (by rw [sub_neg_eq_add]; exact ha.add ha) hv
  have h := hg _ hp
  rw [dual_pair ha.isHermitian ha.isHermitian.neg,neg_mul,trace_neg,Complex.neg_re,
    ← sub_eq_add_neg] at h
  rwa [Matrix.mul_sub,trace_sub,Complex.sub_re]

def Feasible (G : Lab β) (Y : Coeff β ι) : Prop :=
  G.IsHermitian ∧ (∀ w, (Y w).IsHermitian) ∧ G.trace = 1 ∧
  (∀ v, UnitBloch v → (G + eval Y v).PosSemidef) ∧
  (∀ v, UnitBloch v → (G - eval Y v).PosSemidef)

variable [Nonempty β] [Nonempty ι]

theorem witness_exists (hb : ∀ w, (B w).IsHermitian) :
    ∃ (G : Lab β) (Y : Coeff β ι), Feasible G Y ∧
      ∑ w, (B w * Y w).trace.re = mu B := by
  obtain ⟨g,he,hg⟩ := extension hb
  exact ⟨dualG g,dualY g,⟨dualG_herm _,dualY_herm _,dualG_one he hg,
    witnesses_plus hg,witnesses_minus hg⟩,dualY_objective hb he hg⟩

theorem maximum (hb : ∀ w, (B w).IsHermitian) :
    IsGreatest {s : ℝ | ∃ (G : Lab β) (Y : Coeff β ι), Feasible G Y ∧
      ∑ w, (B w * Y w).trace.re = s} (mu B) := by
  refine ⟨witness_exists hb,?_⟩
  rintro _ ⟨G,Y,⟨_,_,ht,hp,hm⟩,rfl⟩
  exact (le_abs_self _).trans (dual (at_mu hb) ht hp hm)

end Bell.Gauge
