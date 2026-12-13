import CutFour.Singular
import CutFour.Contact

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
namespace CutFour

variable {T Z : Big}

abbrev Five := Option (I 2)

def keep (p : J) : Five → J
  | none => (!p.1,p.2)
  | some (b,i) => (b,p.2.succAbove i)

def delete (T : Big) (p : J) : Matrix Five Five ℂ := T.submatrix (keep p) (keep p)

theorem keep_paired (ht : Paired T) (p : J) :
    Paired ((delete T p).submatrix some some) :=
  ⟨fun _ => ht.1 _, fun _ _ => ht.2.1 _ _, fun _ _ => ht.2.2 _ _⟩

theorem deletion_sum (p : J) (f : J → ℂ) :
    ∑ i, f i = f p + ∑ i, f (keep p i) := by
  obtain ⟨b,i⟩ := p
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option, Fintype.sum_prod_type,
    Fintype.sum_bool, Fin.sum_univ_succAbove (fun j => f (true,j)) i,
    Fin.sum_univ_succAbove (fun j => f (false,j)) i]
  cases b <;> simp only [keep, Bool.not_true, Bool.not_false] <;> ac_rfl

theorem keep_cases (p q : J) : q = p ∨ ∃ r, keep p r = q := by
  obtain ⟨b,i⟩ := p
  obtain ⟨c,j⟩ := q
  by_cases h : j = i
  · subst j
    cases b <;> cases c
    · exact Or.inl rfl
    · exact Or.inr ⟨none,rfl⟩
    · exact Or.inr ⟨none,rfl⟩
    · exact Or.inl rfl
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  exact Or.inr ⟨some (c,k),rfl⟩

theorem deletion_rank (hp : T.PosSemidef) (hr : 4 ≤ T.rank) (p : J) :
    3 ≤ (delete T p).rank := by
  obtain ⟨H,g,_,hg⟩ := gram_space T hp
  let V := Submodule.span ℂ (Set.range g)
  let U := Submodule.span ℂ (Set.range (g ∘ keep p))
  have hV : finrank ℂ V = T.rank := gram_rank g T hg
  have hU : finrank ℂ U = (delete T p).rank :=
    gram_rank (g ∘ keep p) (delete T p) (fun i j => hg (keep p i) (keep p j))
  have he : V ≤ U ⊔ Submodule.span ℂ {g p} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    rcases keep_cases p q with rfl|⟨r,rfl⟩
    · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self (f := g ∘ keep p) r))
  have h := Submodule.finrank_mono he
  by_cases hq : g p ∈ U
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hq)] at h
    omega
  · rw [Submodule.finrank_sup_span_singleton hq] at h
    omega

theorem vanish_rest (ht : T.IsHermitian) (hz : Z.IsHermitian) (hc : T * Z = 0)
    (p : J) (he : Z.col p = 0) (u : J → ℂ)
    (hu : u ∘ keep p ∈ LinearMap.range (delete T p).mulVecLin) :
    Z *ᵥ u = 0 := by
  have h : Z * T = 0 := by
    simpa only [Matrix.conjTranspose_mul, ht.eq, hz.eq, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hc
  obtain ⟨v,hv⟩ := hu
  funext k
  have hem : Z k p = 0 := congrFun he k
  have hs (j : Five) : ∑ i, Z k (keep p i) * delete T p i j = 0 := by
    have e : (Z * T) k (keep p j) = 0 := congrFun (congrFun h k) _
    rw [Matrix.mul_apply, deletion_sum p, hem, zero_mul,zero_add] at e
    exact e
  change ∑ i, Z k i * u i = 0
  rw [deletion_sum p, hem,zero_mul,zero_add]
  change (fun i => Z k (keep p i)) ⬝ᵥ u ∘ keep p = 0
  rw [← hv, Matrix.mulVecLin_apply,Matrix.dotProduct_mulVec]
  have he' : (fun i => Z k (keep p i)) ᵥ* delete T p = 0 := funext hs
  rw [he',zero_dotProduct]

end CutFour

