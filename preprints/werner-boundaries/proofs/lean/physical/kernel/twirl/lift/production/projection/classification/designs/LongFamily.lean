import Cancellations

/-! # Independence and the design in every order r ≥ 2 -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Explicit
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  {n r : ℕ} {e : ι ≃ Fin n} {i j : ι} {U : Finset ι}

theorem full_spark (e : ι ≃ Fin n) (h : U.card ≤ r) :
    IndependentOn (longColumn r e) U := by
  let g := (Fintype.equivFinOfCardEq (show Fintype.card U = U.card from Fintype.card_coe _)).symm
  let x := fun i => node e (g i).val
  have hx : Function.Injective x := (node_injective e).comp (Subtype.val_injective.comp g.injective)
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  let b := fun i => a (g i) * weight e (g i).val
  have hb : b ᵥ* Matrix.vandermonde x = 0 := by
    funext k
    let j : Fin r := ⟨k.val,k.isLt.trans_le h⟩
    let L : Local (Fin r) →ₗ[ℂ] ℂ := EuclideanSpace.projₗ j
    have he := congrArg L ha
    rw [map_sum,map_zero] at he
    refine Eq.trans ?_ he
    apply Fintype.sum_equiv g
    intro i
    exact mul_assoc (a (g i)) (weight e (g i).val) (x i ^ k.val)
  have hz := Matrix.eq_zero_of_vecMul_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hx) hb
  intro s
  obtain ⟨k,rfl⟩ := g.surjective s
  exact (mul_eq_zero.mp (congrFun hz k)).resolve_right (weight_ne e _)

omit [DecidableEq ι] in
theorem positive_of_independent {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    {w : ι → J} (h : ∀ U : Finset ι, U.card ≤ r → IndependentOn w U)
    (hr : 0 < r) (hn : 0 < Fintype.card ι) : 0 < signal w := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
  have hi : w i ≠ 0 :=
    LinearIndependent.ne_zero (⟨i,mem_singleton_self i⟩ : ↥({i} : Finset ι))
      (h {i} (by rw [card_singleton]; exact hr))
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

def longData (e : ι ≃ Fin n) (hr : 1 ≤ r) : Circuits ι r (limit r (outside e)) :=
  build _ hr (outside e) (fun _ _ _ hi => outside_good e hi)

theorem long_design (e : ι ≃ Fin n) (hr : 2 ≤ r) (hn : r+1 < Fintype.card ι) :
    Design (longData e (by omega : 1 ≤ r)) (longColumn r e) := by
  have hi := fun (U : Finset ι) (h : U.card ≤ r) => full_spark e h
  exact ⟨hn,long_center e hn,positive_of_independent hi (by omega) (by omega),
    fun _ h => long_cancel e (by omega),hi,fun h => False.elim (by omega)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem long_integral (e : ι ≃ Fin n) (i : ι) (k : Fin r) :
    Integral (longColumn r e i k) := by
  obtain ⟨a,ha⟩ := weight_integral e i
  obtain ⟨b,hb⟩ := node_integral e i
  refine ⟨a*b^k.val,?_⟩
  change weight e i * node e i ^ k.val = _
  rw [ha,hb,Int.cast_mul,Int.cast_pow]

end WBBoundary.Explicit
