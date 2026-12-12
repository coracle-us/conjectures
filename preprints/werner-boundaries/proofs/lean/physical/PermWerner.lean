import PermScalar

/-! # The explicit section on Hilbert space

The only dimensional restriction for realizing the prescribed moments
is d ≥ n. No representation-theoretic spanning theorem is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Equiv Matrix
open scoped ComplexConjugate
namespace WBDispersion.Permutations

variable {ι δ : Type*} [Fintype ι] [DecidableEq ι] [Fintype δ] [DecidableEq δ]
variable {M : Mat ι} {X Y : Operator ι δ}

def E (δ : Type*) [Fintype δ] [DecidableEq δ] (M : Mat ι) : Operator ι δ :=
  (scalar ι δ)⁻¹ • synthesis δ (prescription M)

omit [DecidableEq ι] [Fintype δ] in
theorem P_one : P δ (1:Perm ι) = 1 := by
  ext x y
  simp only [P,Matrix.of_apply,Matrix.one_apply]
  rfl

theorem E_moments (hd : Fintype.card ι ≤ Fintype.card δ) (hm : Centered M) :
    readings (E δ M) = prescription M := by
  funext σ
  change trace (((scalar ι δ)⁻¹ • synthesis δ (prescription M)) * P δ σ) = _
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul]
  change (scalar ι δ)⁻¹ * readings (synthesis δ (prescription M)) σ = _
  rw [synthesis_scalar hm,inv_mul_cancel_left₀ (scalar_ne hd)]

theorem E_measure (hd : Fintype.card ι ≤ Fintype.card δ) (hm : Centered M) :
    measure (E δ M) = M := by rw [measure,E_moments hd hm,Z_prescription hm]

theorem E_trace (hd : Fintype.card ι ≤ Fintype.card δ) (hm : Centered M) :
    trace (E δ M) = factor ι * trace M := by
  have he := congrFun (E_moments hd hm) 1
  rw [readings,P_one,mul_one,prescription,sgn_one,mul_one] at he
  exact he

omit [Fintype δ] in
theorem synthesis_hermitian (hm : M.IsHermitian) : (synthesis δ (prescription M)).IsHermitian := by
  change (synthesis δ (prescription M))ᴴ = _
  rw [synthesis,Matrix.conjTranspose_sum]
  apply Fintype.sum_equiv (Equiv.inv (Perm ι))
  intro σ
  change (prescription M σ • (P δ σ)ᴴ)ᴴ = prescription M σ⁻¹ • (P δ σ⁻¹)ᴴ
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,Complex.star_def,
    prescription_conj hm,P_star,inv_inv]

theorem E_hermitian (hm : M.IsHermitian) : (E δ M).IsHermitian := by
  apply (synthesis_hermitian hm).smul
  change conj ((scalar ι δ)⁻¹) = _
  simp [scalar,falling]

theorem synthesis_commutes (μ : Perm ι → ℂ) (U : Mat δ) :
    Commute (collective ι U) (synthesis δ μ) := by
  change collective ι U * synthesis δ μ = synthesis δ μ * collective ι U
  rw [synthesis,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Matrix.mul_smul,Matrix.smul_mul,P_star,(collective_commute U σ⁻¹).eq]

theorem E_werner (M : Mat ι) : Werner (E δ M) :=
  werner_of_commute (fun U => (synthesis_commutes _ U).smul_right _)

theorem Werner.sub (hx : Werner X) (hy : Werner Y) : Werner (X-Y) := by
  intro U hu
  rw [mul_sub,sub_mul,hx U hu,hy U hu]

theorem Werner.smul (hx : Werner X) (a : ℂ) : Werner (a • X) := by
  intro U hu
  rw [Matrix.mul_smul,Matrix.smul_mul,hx U hu]

theorem measure_smul (X : Operator ι δ) (a : ℂ) : measure (a • X) = a • measure X := by
  simp only [measure,Z,readings,Matrix.smul_mul,trace_smul,smul_eq_mul,Finset.smul_sum,
    smul_smul,mul_left_comm a]

theorem measure_sub (X Y : Operator ι δ) : measure (X-Y) = measure X - measure Y := by
  simp only [measure,Z,readings,sub_mul,trace_sub,mul_sub,sub_smul,Finset.sum_sub_distrib]

/-- The trace correction can use any given Hermitian Werner reference
with trace one and zero moment. -/
def corrected (X : Operator ι δ) (M : Mat ι) : Operator ι δ :=
  E δ M - trace (E δ M) • X

theorem trace_correction (hd : Fintype.card ι ≤ Fintype.card δ) (hm : Centered M)
    (hx : X.IsHermitian) (hw : Werner X) (ht : trace X = 1) (hz : measure X = 0) :
    (corrected X M).IsHermitian ∧ Werner (corrected X M) ∧
      trace (corrected X M) = 0 ∧ measure (corrected X M) = M := by
  have he : (E δ M).IsHermitian := E_hermitian hm.hermitian
  have hr : IsSelfAdjoint (trace (E δ M)) := by
    change star (trace (E δ M)) = _
    rw [← Matrix.trace_conjTranspose,he.eq]
  refine ⟨he.sub (hx.smul hr),(E_werner _).sub (hw.smul _),?_,?_⟩
  · rw [corrected,trace_sub,trace_smul,smul_eq_mul,ht,mul_one,sub_self]
  · rw [corrected,measure_sub,measure_smul,hz,smul_zero,sub_zero,E_measure hd hm]

end WBDispersion.Permutations
