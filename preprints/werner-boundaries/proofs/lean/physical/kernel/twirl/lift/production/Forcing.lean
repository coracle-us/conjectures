import Skeleton

/-! # Detecting vanished cofactors and forcing the remaining outputs -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
namespace WBBoundary.Production
variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] {q i j : ι}

variable {S : Finset ι} {P : Mat S} {k : ι} {e : Others q ≃ Levels S}

variable {v : ι → Local (Levels S)}

theorem dependent_zero (e : Others q ≃ Levels S) (hP : P.det ≠ 0)
    (hs : ∀ a : S, v a.val = coordinate S (rowVector P a))
    (hi : i ∉ S) (hj : j ∉ S) (hne : j ≠ i) (y : Local S)
    (hy : v j = coordinate S y) : cofactor e i v = 0 := by
  by_contra hc
  obtain ⟨x,hx⟩ := cofactor_solve e hc (fun a => if a = j then 1 else 0)
  have hz : P *ᵥ (x ∘ Sum.inl) = 0 := by
    funext a
    have h := hx a.val (fun he => hi (he ▸ a.property))
    rw [hs,rowVector_dot,if_neg (show a.val ≠ j from fun he => hj (he ▸ a.property))] at h
    exact h
  have h := hx j hne
  rw [hy,coord_dot,Matrix.eq_zero_of_mulVec_eq_zero hP hz,dotProduct_zero,if_pos rfl] at h
  exact zero_ne_one h

theorem missing_zero (e : Others q ≃ Levels S) (i : ι) (hv : ∀ j, v j (.inr none) = 0) :
    cofactor e i v = 0 := by
  have h : (square e (v ∘ swap q i)).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (e.symm (.inr none))
    intro k
    rw [square,Matrix.of_apply,e.apply_symm_apply,Function.comp_apply,hv]
  rw [cofactor,h,mul_zero]

theorem rows_independent (hP : P.det ≠ 0) :
    LinearIndependent ℂ (fun s => coordinate S (rowVector P s)) := by
  have h : LinearIndependent ℂ P.row :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hP))
  let e := (EuclideanSpace.equiv S ℂ).symm.toLinearEquiv
  have h' : LinearIndependent ℂ (rowVector P) :=
    h.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  exact h'.map' (coordinate S) (LinearMap.ker_eq_bot.mpr coord_inj)

theorem support_unique (hP : P.det ≠ 0) (hz : ∑ i, v i = 0)
    (hA : ∀ i, i ∉ S → v i = 0)
    (hS : ∀ s : S, ∃ c : ℂ, v s = c • coordinate S (rowVector P s)) :
    ∀ i, v i = 0 := by
  choose c hc using hS
  have he : ∑ s : S, c s • coordinate S (rowVector P s) = 0 := by
    calc
      _ = ∑ s : S, v s := sum_congr rfl (fun s _ => (hc s).symm)
      _ = ∑ i ∈ S, v i := (Finset.sum_subtype S (fun _ => Iff.rfl) v).symm
      _ = ∑ i, v i := sum_subset (subset_univ S) (fun i _ hi => hA i hi)
      _ = 0 := hz
  have hc0 := Fintype.linearIndependent_iff.mp (rows_independent hP) c he
  intro i
  by_cases hi : i ∈ S
  · exact (hc ⟨i,hi⟩).trans (by rw [hc0,zero_smul])
  exact hA i hi

theorem force_outputs (e : Others q ≃ Levels S) (hP : P.det ≠ 0)
    (x : Ket ι (Levels S)) (y : ι → Local S) (hy : ∑ i, y i = 0)
    (ha : ∀ i, i ∉ S → amplitude e i x = P.det • coordinate S (y i))
    (hs : ∀ s : S, ∃ c : ℂ, amplitude e s x = c • coordinate S (rowVector P s))
    (hp : ∀ s : S, ∃ c : ℂ, y s = c • rowVector P s) :
    ∀ i, amplitude e i x = P.det • coordinate S (y i) := by
  have hz : ∑ i, (amplitude e i x - P.det • coordinate S (y i)) = 0 := by
    rw [sum_sub_distrib,amplitude_sum,← Finset.smul_sum,← map_sum,hy,map_zero,smul_zero,sub_zero]
  intro i
  apply sub_eq_zero.mp
  refine support_unique hP hz (fun j hj => sub_eq_zero.mpr (ha j hj)) ?_ i
  intro s
  obtain ⟨a,ha'⟩ := hs s
  obtain ⟨b,hb⟩ := hp s
  exact ⟨a-P.det*b,by rw [ha',hb,map_smul,smul_smul,sub_smul]⟩

end WBBoundary.Production
