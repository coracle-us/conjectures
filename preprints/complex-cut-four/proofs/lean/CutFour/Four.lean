import CutFour.Zeros

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


open Topology

theorem four_compact : IsCompact {C | FourTerms C} := by
  let X := stdSimplex ℝ (Fin 4) ×ˢ {v : Fin 4 → Vec | ∀ i, UnitPhase (v i)}
  let F := fun q : (Fin 4 → ℝ) × (Fin 4 → Vec) =>
    ∑ i, q.1 i • atom (q.2 i)
  have hc : Continuous F := by
    unfold F
    apply continuous_finsetSum
    intro i _
    exact (by fun_prop : Continuous (fun q : (Fin 4 → ℝ) × (Fin 4 → Vec) => q.1 i)).smul
      (atom_cont.comp (by fun_prop : Continuous (fun q : (Fin 4 → ℝ) × (Fin 4 → Vec) => q.2 i)))
  have hx : IsCompact {v : Vec | UnitPhase v} := by
    have h : IsCompact {v : Vec | ∀ i, v i ∈ Metric.sphere 0 1} :=
      isCompact_pi_infinite fun _ => isCompact_sphere _ _
    simpa [UnitPhase,Metric.mem_sphere] using h
  have hs : IsCompact X :=
    (isCompact_stdSimplex ℝ (Fin 4)).prod (isCompact_pi_infinite fun _ => hx)
  have he : {C | FourTerms C} = F '' X := by
    ext C
    constructor
    · rintro ⟨w,v,hw,hm,hv,hC⟩
      exact ⟨(w,v),⟨⟨hw,hm⟩,hv⟩,hC.symm⟩
    · rintro ⟨⟨w,v⟩,⟨⟨hw,hm⟩,hv⟩,rfl⟩
      exact ⟨w,v,hw,hm,hv,rfl⟩
  rw [he]
  exact hs.image hc

theorem ident_cut : (1 : Out) ∈ cut := by
  have ht : Paired (1 : Big) := by
    exact ⟨fun i => by simp,shape_one.2.2⟩
  have h := project_mem Matrix.PosSemidef.one ht
  have he : project (1 : Big) = 1 := by
    have hi : Function.Injective pick := by unfold Function.Injective; decide
    ext i j
    change (1 : Big) (pick i) (pick j) = (1 : Out) i j
    simp [Matrix.one_apply,hi.eq_iff]
  rwa [he] at h

theorem cut_convex : Convex ℝ cut := convex_convexHull ℝ _

theorem four_terms {C : Out} (hc : C ∈ cut) : FourTerms C := by
  let f : ℝ → Out := fun t => t • (1 : Out) + (1-t) • C
  have hcont : Continuous f := by unfold f;fun_prop
  have ht : Filter.Tendsto f (𝓝[>] (0:ℝ)) (𝓝 C) := by
    have hf := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
      (hcont.tendsto 0)
    simpa [f] using hf
  apply four_compact.isClosed.mem_of_tendsto ht
  have hu : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hv : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  apply (hu.and hv).mono
  rintro t ⟨ha,hb⟩
  have hp := ((cut_iff C).mp hc).1
  exact positive_four ((Matrix.PosDef.one.smul ha).add_posSemidef (hp.smul (sub_nonneg.mpr hb.le)))
    (cut_convex ident_cut hc ha.le (sub_nonneg.mpr hb.le) (add_sub_cancel _ _))

/-- The toroidal rank of every four-label toroidal matrix is at most four.
No nondegeneracy or rank hypothesis on the matrix is needed. -/
theorem four_iff (C : Out) : C ∈ convexHull ℝ (ordinaryAtoms 4) ↔
    ∃ (w : Fin 4 → ℝ) (u : Fin 4 → Fin 4 → ℂ),
      (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k i, ‖u k i‖ = 1) ∧
      C = ∑ k, w k • Matrix.vecMulVec (u k) (star (u k)) := by
  refine ⟨four_terms,?_⟩
  rintro ⟨w,u,hw,hm,hv,he⟩
  exact mem_convexHull_iff_exists_fintype.mpr
    ⟨Fin 4,inferInstance,w,fun k => atom (u k),hw,hm,fun k => ⟨u k,hv k,rfl⟩,he.symm⟩

end CutTorus
