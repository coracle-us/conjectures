import GaugeAtoms

/-! # The dual certificate from positive trace pairings -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

variable {β ι κ : Type} [Fintype β] {A C G H : Lab β}

theorem trace_nonneg (ha : A.PosSemidef) (hg : G.PosSemidef) : 0 ≤ (A*G).trace.re := by
  classical
  obtain ⟨T,rfl⟩ := psd_factor ha
  rw [Matrix.mul_assoc,trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hg.mul_mul_conjTranspose_same T).trace_nonneg).1

theorem trace_bound (hap : (A+C).PosSemidef) (ham : (A-C).PosSemidef)
    (hgp : (G+H).PosSemidef) (hgm : (G-H).PosSemidef) :
    |(C*H).trace.re| ≤ (A*G).trace.re := by
  have h₁ := trace_nonneg hap hgm
  have h₂ := trace_nonneg ham hgp
  have h₃ := trace_nonneg hap hgp
  have h₄ := trace_nonneg ham hgm
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,trace_add,
    trace_sub,Complex.add_re,Complex.sub_re] at h₁ h₂ h₃ h₄
  rw [abs_le]
  constructor <;> linarith

variable [Fintype ι] [DecidableEq ι] {B Y : (ι → Fin 3) → Lab β}

theorem score_eq [Fintype κ] {C : κ → Lab β} {v : κ → ι → Fin 3 → ℝ}
    (he : ∀ w, B w = ∑ j, factor (v j) w • C j) (Y : (ι → Fin 3) → Lab β) :
    ∑ w, (B w * Y w).trace.re = ∑ j, (C j * eval Y (v j)).trace.re := by
  simp only [he,eval,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    trace_sum,trace_smul,Complex.re_sum]
  exact Finset.sum_comm

variable [DecidableEq β] {l : ℝ}

theorem Presents.bound (hs : Presents l B)
    (hp : ∀ v, UnitBloch v → (G + eval Y v).PosSemidef)
    (hm : ∀ v, UnitBloch v → (G - eval Y v).PosSemidef) :
    |∑ w, (B w * Y w).trace.re| ≤ l * G.trace.re := by
  obtain ⟨κ,_,A,C,v,hv,hap,ham,hs,he⟩ := hs
  rw [score_eq he]
  calc
    _ ≤ ∑ j, |(C j * eval Y (v j)).trace.re| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (A j*G).trace.re := sum_le_sum (fun j _ =>
      trace_bound (hap j) (ham j) (hp _ (hv j)) (hm _ (hv j)))
    _ = _ := by
      rw [← Complex.re_sum,← trace_sum,← Finset.sum_mul,hs,Matrix.smul_mul,
        Matrix.one_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]

variable [Nonempty ι]

theorem dual_general (hs : Separable (state l B))
    (hp : ∀ v, UnitBloch v → (G + eval Y v).PosSemidef)
    (hm : ∀ v, UnitBloch v → (G - eval Y v).PosSemidef) :
    |∑ w, (B w * Y w).trace.re| ≤ l * G.trace.re :=
  (extract hs).bound hp hm

theorem dual (hs : Separable (state l B)) (ht : G.trace = 1)
    (hp : ∀ v, UnitBloch v → (G + eval Y v).PosSemidef)
    (hm : ∀ v, UnitBloch v → (G - eval Y v).PosSemidef) :
    |∑ w, (B w * Y w).trace.re| ≤ l := by
  simpa only [ht,Complex.one_re,mul_one] using dual_general hs hp hm

end Bell.Gauge
