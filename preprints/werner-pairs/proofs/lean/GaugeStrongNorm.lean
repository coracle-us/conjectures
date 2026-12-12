import GaugeStrongWitness

/-! # The operator-norm minimum and the norm axioms -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker Matrix.Norms.L2Operator
namespace Bell.Gauge

variable {β ι : Type} [Fintype β] [DecidableEq β] [Fintype ι]
    {A B : Coeff β ι}

/-- The costs use the Hilbert-space operator norm on the laboratory. -/
def costs (B : Coeff β ι) : Set ℝ :=
  {r | ∃ (κ : Type) (_ : Fintype κ) (A C : κ → Lab β) (v : κ → ι → Fin 3 → ℝ),
    (∀ j, UnitBloch (v j)) ∧
    (∀ j, (A j + C j).PosSemidef) ∧ (∀ j, (A j - C j).PosSemidef) ∧
    (∀ w, B w = ∑ j, factor (v j) w • C j) ∧ ‖∑ j, A j‖ = r}

omit [Fintype β] [DecidableEq β] in
theorem block_positive {H C : Lab β} (hp : (H+C).PosSemidef) (hm : (H-C).PosSemidef) :
    H.PosSemidef := by
  have hh := (hp.add hm).smul (by norm_num : (0:ℝ) ≤ 1/2)
  rw [show (1/2:ℝ) • (H+C+(H-C)) = H by module] at hh
  exact hh

variable [DecidableEq ι] [Nonempty β] [Nonempty ι]

theorem least_cost (hb : ∀ w, (B w).IsHermitian) : IsLeast (costs B) (mu B) := by
  constructor
  · obtain ⟨κ,_,H,C,v,hv,hp,hm,hs,he⟩ := extract (at_mu hb)
    refine ⟨κ,inferInstance,H,C,v,hv,hp,hm,he,?_⟩
    rw [hs,norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg (mu_nonnegative hb)]
  rintro _ ⟨κ,_,H,C,v,hv,hp,hm,he,rfl⟩
  have hh : (∑ j, H j).PosSemidef :=
    posSemidef_sum _ (fun j _ => block_positive (hp j) (hm j))
  exact (mu_le hb).mp (primal_general hv hp hm (norm_minus hh.isHermitian) he)

theorem scaled_iff {l t : ℝ} (hb : ∀ w, (B w).IsHermitian) :
    Separable (state l (t • B)) ↔ |t| * mu B ≤ l := by
  obtain ⟨G,Y,⟨_,_,ht,hp,hm⟩,he⟩ := witness_exists hb
  exact matched (at_mu hb) (by rw [ht,Complex.one_re]; exact one_pos) hp hm
    (by rw [ht,Complex.one_re,mul_one,he])

theorem mu_smul (hb : ∀ w, (B w).IsHermitian) (t : ℝ) :
    mu (t • B) = |t| * mu B := by
  have hh : ∀ w, ((t • B) w).IsHermitian :=
    fun w => (hb w).smul (show IsSelfAdjoint t by rfl)
  exact le_antisymm ((mu_le hh).mp ((scaled_iff hb).mpr le_rfl))
    ((scaled_iff hb).mp (at_mu hh))

theorem mu_neg (hb : ∀ w, (B w).IsHermitian) : mu (-B) = mu B := by
  simpa using mu_smul hb (-1)

theorem mu_add (ha : ∀ w, (A w).IsHermitian) (hb : ∀ w, (B w).IsHermitian) :
    mu (A+B) ≤ mu A + mu B := by
  have hh : ∀ w, ((A+B) w).IsHermitian := fun w => (ha w).add (hb w)
  apply (mu_le hh).mp
  rw [state_add]
  exact (at_mu ha).add (at_mu hb)

theorem mu_zero_iff (hb : ∀ w, (B w).IsHermitian) : mu B = 0 ↔ B = 0 := by
  constructor
  · intro h
    have hs := (at_mu hb).psd
    rw [h] at hs
    have hz := trace_zero hs (by rw [state_trace]; simp)
    funext w
    rw [← read_state_word 0 B w,hz,map_zero]
    rfl
  intro h
  apply le_antisymm _ (mu_nonnegative hb)
  apply (mu_le hb).mp
  rw [h,state,body_zero,zero_smul,zero_add]
  exact Separable.zero

theorem mu_pos (hb : ∀ w, (B w).IsHermitian) (hn : B ≠ 0) : 0 < mu B :=
  (mu_nonnegative hb).lt_of_ne (Ne.symm (mt (mu_zero_iff hb).mp hn))

end Bell.Gauge
