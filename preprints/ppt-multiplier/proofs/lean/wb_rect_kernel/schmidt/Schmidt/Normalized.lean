import Schmidt.Cone

/-!
# Unit kets with strictly positive probabilities

Discard zero summands and normalize all remaining kets by their
Frobenius norm. On trace-one operators this gives exactly the usual
notion of a finite Schmidt-rank-bounded pure-state ensemble.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix Finset

variable {I : Type} [Fintype I] {r : ℕ} {X : Op I}

def Ensemble (r : ℕ) (X : Op I) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (M : ι → Sq I),
    (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, energy (M i) = 1 ∧ (M i).rank ≤ r) ∧
    ∑ i, w i • pureOp (M i) = X

def number (X : Op I) : ℕ := sInf {r | Ensemble r X}

def unitKet (M : Sq I) : Sq I := (Real.sqrt (energy M)⁻¹ : ℂ) • M

theorem unitKet_rank (M : Sq I) : (unitKet M).rank ≤ M.rank := rank_scale_le _ _

theorem unitKet_norm {M : Sq I} (h : energy M ≠ 0) : energy (unitKet M) = 1 := by
  have he := congrArg Matrix.trace (pure_scaled (inv_nonneg.mpr (energy_nonneg M)) M)
  rw [pure_trace,trace_smul,pure_trace,Complex.real_smul,←Complex.ofReal_mul,
    inv_mul_cancel₀ h] at he
  exact Complex.ofReal_injective he

theorem unitKet_restore {M : Sq I} (h : energy M ≠ 0) :
    energy M • pureOp (unitKet M) = pureOp M := by
  rw [unitKet,pure_scaled (inv_nonneg.mpr (energy_nonneg M)),smul_smul,
    mul_inv_cancel₀ h,one_smul]

theorem Bound.normalize (h : Bound r X) (ht : X.trace = 1) : Ensemble r X := by
  classical
  obtain ⟨n,M,hr,he⟩ := h.ensemble
  let s := univ.filter (fun i => energy (M i) ≠ 0)
  have hs (i : s) : energy (M i) ≠ 0 := (mem_filter.mp i.property).2
  have hw : ∑ i, energy (M i) = 1 := by
    rw [←he,trace_sum] at ht
    simp only [pure_trace,←Complex.ofReal_sum] at ht
    exact Complex.ofReal_injective (ht.trans Complex.ofReal_one.symm)
  refine ⟨s,inferInstance,fun i => energy (M i),fun i => unitKet (M i),
    fun i => lt_of_le_of_ne (energy_nonneg _) (hs i).symm,?_,
    fun i => ⟨unitKet_norm (hs i),(unitKet_rank _).trans (hr i)⟩,?_⟩
  · rw [univ_eq_attach,Finset.sum_attach (f := fun i => energy (M i))]
    exact (sum_filter_ne_zero _).trans hw
  · rw [Finset.sum_congr (s₁ := univ) rfl (fun i _ => unitKet_restore (hs i)),
      univ_eq_attach,Finset.sum_attach (f := fun i => pureOp (M i))]
    refine Eq.trans (sum_filter_of_ne ?_) he
    intro i _ hn hz
    exact hn (by rw [energy_eq_zero hz,pure_zero])

theorem Ensemble.bound (h : Ensemble r X) : Bound r X := by
  obtain ⟨ι,_,w,M,hp,_,hr,rfl⟩ := h
  exact Bound.sum _ _ fun i _ => .scale (hp i).le (.ket _ (hr i).2)

theorem normalized_iff (ht : X.trace = 1) : Bound r X ↔ Ensemble r X :=
  ⟨fun h => h.normalize ht,Ensemble.bound⟩

theorem Exact.least (h : Exact r X) (ht : X.trace = 1) : IsLeast {k | Ensemble k X} r :=
  ⟨h.1.normalize ht,fun k hk => h.2 k (Ensemble.bound hk)⟩

theorem Exact.number (h : Exact r X) (ht : X.trace = 1) : Schmidt.number X = r :=
  (h.least ht).csInf_eq

end Schmidt
