import GaugePrimal
import GaugeDual

/-! # A separability gauge for one block and at least one single qubit

`criterion` and `budget_iff` give equivalent primal descriptions. The
two trace bounds `dual_general` and `dual` use arbitrary and trace-one
dual matrices, respectively. The theorem `matched` gives the full interval
whenever the explicit primal and dual certificates meet.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

variable {β ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {l L t : ℝ} {A B : (ι → Fin 3) → Lab β}

theorem criterion [Nonempty ι] : Separable (state l B) ↔ Presents l B :=
  ⟨extract,Presents.separable⟩

theorem budget_iff [Nonempty ι] : Separable (state l B) ↔
    ∃ (κ : Type) (_ : Fintype κ) (A C : κ → Lab β) (v : κ → ι → Fin 3 → ℝ),
      (∀ j, UnitBloch (v j)) ∧
      (∀ j, (A j + C j).PosSemidef) ∧ (∀ j, (A j - C j).PosSemidef) ∧
      (l • (1 : Lab β) - ∑ j, A j).PosSemidef ∧
      ∀ w, B w = ∑ j, factor (v j) w • C j := by
  constructor
  · intro h
    obtain ⟨κ,_,U,C,v,hv,hp,hm,hs,he⟩ := extract h
    exact ⟨κ,inferInstance,U,C,v,hv,hp,hm,by rw [hs,sub_self]; exact PosSemidef.zero,he⟩
  rintro ⟨κ,_,U,C,v,hv,hp,hm,hs,he⟩
  exact primal_general hv hp hm hs he

theorem neg_iff [Nonempty ι] : Separable (state l (-B)) ↔ Separable (state l B) := by
  rw [criterion,criterion]
  exact ⟨fun h => by simpa only [neg_neg] using h.neg,Presents.neg⟩

omit [DecidableEq β] in
theorem body_smul (t : ℝ) (B : (ι → Fin 3) → Lab β) : body (t • B) = t • body B := by
  simp only [body,Pi.smul_apply,smul_kronecker,Finset.smul_sum]

theorem monotone (h : Separable (state L B)) (hl : L ≤ l) : Separable (state l B) := by
  apply add_slack (D := L • (1 : Lab β))
  · rw [← sub_smul]
    exact PosSemidef.one.smul (sub_nonneg.mpr hl)
  rw [smul_kronecker,one_kronecker_one]
  exact h

theorem scale_pos (h : Separable (state L B)) (ht : 0 ≤ t) :
    Separable (state (t*L) (t • B)) := by
  rw [state,body_smul,← smul_smul,← smul_add]
  exact h.smul ht

theorem scale [Nonempty ι] (h : Separable (state L B)) (hl : |t| * L ≤ l) :
    Separable (state l (t • B)) := by
  apply monotone _ hl
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact scale_pos h ht
  rw [abs_of_nonpos ht,← neg_iff,← neg_smul]
  exact scale_pos h (neg_nonneg.mpr ht)

theorem scale_primal [Nonempty ι]
    (hp : ∀ w, (A w + B w).PosSemidef) (hm : ∀ w, (A w - B w).PosSemidef)
    (hs : (L • (1 : Lab β) - ∑ w, A w).PosSemidef) (hl : |t| * L ≤ l) :
    Separable (state l (t • B)) :=
  scale (primal hp hm hs) hl

variable [Fintype β] [Nonempty ι] {Y : (ι → Fin 3) → Lab β} {G : Lab β}

theorem scale_dual (hs : Separable (state l (t • B)))
    (hp : ∀ v, UnitBloch v → (G + eval Y v).PosSemidef)
    (hm : ∀ v, UnitBloch v → (G - eval Y v).PosSemidef) :
    |t| * |∑ w, (B w * Y w).trace.re| ≤ l * G.trace.re := by
  have h := dual_general hs hp hm
  simpa only [Pi.smul_apply,Matrix.smul_mul,trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul,← Finset.mul_sum,abs_mul] using h

theorem matched (hs : Separable (state L B)) (ht : 0 < G.trace.re)
    (hp : ∀ v, UnitBloch v → (G + eval Y v).PosSemidef)
    (hm : ∀ v, UnitBloch v → (G - eval Y v).PosSemidef)
    (he : ∑ w, (B w * Y w).trace.re = L * G.trace.re) :
    Separable (state l (t • B)) ↔ |t| * L ≤ l := by
  refine ⟨fun h => ?_,scale hs⟩
  have hu := scale_dual h hp hm
  rw [he] at hu
  apply le_of_mul_le_mul_right _ ht
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans hu

end Bell.Gauge
