import GaugeStrongSlice
import GaugeStrongOrder

/-! # Closedness of the physical separable cone and existence of the minimum -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

variable {β ι : Type} [Fintype β] [Fintype ι]

omit [Fintype β] in
theorem convex_separable : Convex ℝ {X : Full β ι | Separable X} :=
  fun _ hx _ hy _ _ ha hb _ => Separable.add (Separable.smul hx ha) (Separable.smul hy hb)

theorem hull_separable {X : Full β ι} (hx : X ∈ convexHull ℝ (productSet β ι)) :
    Separable X :=
  convexHull_min (fun _ h => product_separable h) convex_separable hx

variable [DecidableEq ι]

theorem closed_separable : IsClosed {X : Full β ι | Separable X} := by
  let K := convexHull ℝ (productSet β ι)
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp (hull_compact (productCompact β ι))
  let S : Set (Full β ι × ↥K) :=
    {p | 0 ≤ p.1.trace.re ∧ p.1 = p.1.trace.re • (p.2 : Full β ι)}
  have hc : IsClosed S := by
    have ht : Continuous (fun p : Full β ι × ↥K => p.1.trace.re) := by
      simp only [trace,diag_apply]
      fun_prop
    exact (isClosed_le continuous_const ht).inter
      (isClosed_eq continuous_fst (ht.smul (continuous_subtype_val.comp continuous_snd)))
  have he : {X : Full β ι | Separable X} = Prod.fst '' S := by
    ext X
    constructor
    · intro hx
      obtain ⟨Y,hy,he⟩ := normalize_separable hx
      exact ⟨(X,⟨Y,hy⟩),⟨trace_positive (Separable.psd hx),he⟩,rfl⟩
    rintro ⟨⟨Z,Y⟩,⟨hp,hz⟩,rfl⟩
    change Separable Z
    change Z = Z.trace.re • (Y : Full β ι) at hz
    exact hz.symm ▸ (hull_separable Y.property).smul hp
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hc

variable [DecidableEq β]

def budgets (B : (ι → Fin 3) → Lab β) := {l : ℝ | Separable (state l B)}

def mu (B : (ι → Fin 3) → Lab β) := sInf (budgets B)

theorem closed_budgets (B : (ι → Fin 3) → Lab β) : IsClosed (budgets B) := by
  have hc : Continuous (fun l : ℝ => state l B) := by unfold state; fun_prop
  exact closed_separable.preimage hc

variable [Nonempty β] [Nonempty ι] {B : (ι → Fin 3) → Lab β}

theorem minimum (hb : ∀ w, (B w).IsHermitian) :
    IsLeast (budgets B) (mu B) := by
  have hn : (budgets B).Nonempty := ⟨_,feasible_upper hb⟩
  have hl : BddBelow (budgets B) := ⟨0,fun _ h => nonnegative_budget h⟩
  exact ⟨(closed_budgets B).csInf_mem hn hl,fun _ h => csInf_le hl h⟩

theorem at_mu (hb : ∀ w, (B w).IsHermitian) : Separable (state (mu B) B) :=
  (minimum hb).1

theorem mu_nonnegative (hb : ∀ w, (B w).IsHermitian) : 0 ≤ mu B :=
  nonnegative_budget (at_mu hb)

theorem mu_le {l : ℝ} (hb : ∀ w, (B w).IsHermitian) :
    Separable (state l B) ↔ mu B ≤ l :=
  ⟨fun h => (minimum hb).2 h,monotone (at_mu hb)⟩

end Bell.Gauge
