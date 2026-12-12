import GaugeDensityProducts

/-! # From the unnormalized separable cone to a convex hull of product states -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

variable {β ι : Type} [Fintype β] [Fintype ι] [DecidableEq ι] {X : Full β ι}

theorem convex_normalized :
    Convex ℝ {T : Full β ι | Separable T ∧ T.trace = 1} := by
  rintro U ⟨hu,tu⟩ V ⟨hv,tv⟩ a b ha hb hab
  refine ⟨(hu.smul ha).add (hv.smul hb),?_⟩
  rw [trace_add,trace_smul,trace_smul,tu,tv,Complex.real_smul,Complex.real_smul,
    mul_one,mul_one,← Complex.ofReal_add,hab,Complex.ofReal_one]

theorem SeparableState.props (hx : SeparableState X) : Separable X ∧ X.trace = 1 :=
  convexHull_min (fun _ h => productState_props h) convex_normalized hx

theorem SeparableState.density (hx : SeparableState X) : Density X :=
  ⟨hx.props.1.psd,hx.props.2⟩

variable [Nonempty β]

theorem separableState_iff : SeparableState X ↔ Separable X ∧ X.trace = 1 :=
  ⟨SeparableState.props,fun h => separableState_of_trace h.1 h.2⟩

theorem normalize_iff {t : ℝ} (ht : 0 < t) (hx : X.trace = (t:ℂ)) :
    SeparableState ((1/t) • X) ↔ Separable X := by
  have h : ((1/t) • X).trace = 1 := by
    rw [trace_smul,hx,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
  rw [separableState_iff,and_iff_left h,Separable.smul_iff (one_div_pos.mpr ht)]

variable [DecidableEq β] [Nonempty ι]

theorem line_iff (B : (ι → Fin 3) → Lab β) :
    SeparableState ((1/((Fintype.card β:ℝ) * 2 ^ Fintype.card ι)) • state 1 B) ↔
      Separable (state 1 B) := by
  apply normalize_iff (by positivity)
  rw [state_trace,Complex.ofReal_one,one_mul,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_pow,Complex.ofReal_ofNat]

theorem qubit_line_iff {k : ℕ} (hk : Fintype.card β = 2 ^ k) (B : (ι → Fin 3) → Lab β) :
    SeparableState ((1/2 ^ (Fintype.card ι + k):ℝ) • state 1 B) ↔ Separable (state 1 B) := by
  rw [pow_add,mul_comm,← line_iff B,hk,Nat.cast_pow,Nat.cast_ofNat]

omit [Fintype β] [DecidableEq β] [Nonempty β] in
theorem pair_line_iff (B : (ι → Fin 3) → Bell.Op) :
    SeparableState ((1/2 ^ (Fintype.card ι + 2):ℝ) • state 1 B) ↔ Separable (state 1 B) :=
  qubit_line_iff (by decide : Fintype.card Bell.Site = 2 ^ 2) B

omit [Fintype β] [DecidableEq β] [Nonempty β] in
theorem singleton_line_iff (B : (ι → Fin 3) → Bell.Small) :
    SeparableState ((1/2 ^ (Fintype.card ι + 1):ℝ) • state 1 B) ↔ Separable (state 1 B) :=
  qubit_line_iff (by decide : Fintype.card (Fin 2) = 2 ^ 1) B

theorem normalized_matched {G : Lab β} {L t : ℝ} {B Y : (ι → Fin 3) → Lab β}
    (hs : Separable (state L B)) (ht : 0 < G.trace.re)
    (hp : ∀ v, UnitBloch v → (G + eval Y v).PosSemidef)
    (hm : ∀ v, UnitBloch v → (G - eval Y v).PosSemidef)
    (he : ∑ w, (B w * Y w).trace.re = L * G.trace.re) :
    SeparableState ((1/((Fintype.card β:ℝ) * 2 ^ Fintype.card ι)) • state 1 (t • B)) ↔
      |t| * L ≤ 1 :=
  (line_iff _).trans (matched hs ht hp hm he)

end Bell.Gauge
