import CutFour.Halves
import CutFour.ShortContact

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
namespace CutFour

variable {T Z : Big}

/-- Lift a single annihilator into the two disjoint halves. -/
def copies (w : N → ℂ) : (Bool → ℂ) →ₗ[ℂ] (J → ℂ) where
  toFun a := fun p => a p.1 * w p.2
  map_add' := by intros; ext p; simp [add_mul]
  map_smul' := by intros; ext p; simp [mul_assoc]

theorem copies_inj {w : N → ℂ} (hw : w ≠ 0) : Function.Injective (copies w) := by
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  intro a b h
  funext c
  exact mul_right_cancel₀ hi (congrFun h (c,i))

theorem ker_copies (ht : Paired T) (hp : T.PosSemidef) (hr : 4 ≤ T.rank)
    {w : N → ℂ} (hw : w ≠ 0) (hw' : base T *ᵥ w = 0) :
    LinearMap.range (copies w) = LinearMap.ker T.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨a,rfl⟩
    have hc : copies w a = a false • half false w + a true • half true w := by
      funext ⟨b,i⟩
      cases b <;> simp [copies,half]
    rw [LinearMap.mem_ker, hc, map_add, map_smul, map_smul, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, half_ker ht hp _ hw', half_ker ht hp _ hw', smul_zero,
      smul_zero, zero_add]
  · rw [LinearMap.finrank_range_of_inj (copies_inj hw), Module.finrank_pi, Fintype.card_bool]
    exact kernel_at_most_two hr

theorem singular_contact (ht : Paired T) (hp : T.PosSemidef) (hr : 4 ≤ T.rank)
    (hi : ¬ Function.Injective (base T).mulVec) (hz : Z.IsHermitian) (hc : T * Z = 0) :
    Contact Z := by
  obtain ⟨x,y,he,hne⟩ := Function.not_injective_iff.mp hi
  let w := x-y
  have hw : w ≠ 0 := sub_ne_zero.mpr hne
  have hw' : base T *ᵥ w = 0 := by rw [show w = x-y from rfl,Matrix.mulVec_sub,he,sub_self]
  have hc' := ker_copies ht hp hr hw hw'
  have hbase : (base T).PosSemidef := hp.submatrix _
  obtain ⟨u,hu,v,rfl⟩ := ordinary_contact (n := 3) (by decide) (le_refl _) (base T) hbase
    (fun i => ht.1 _)
  refine ⟨1,_,norm_one,hu,?_⟩
  have hzero : star w ⬝ᵥ base T *ᵥ v = 0 := by
    rw [Matrix.dotProduct_mulVec, ← hbase.isHermitian.eq, ← Matrix.star_mulVec,
      hw',star_zero,zero_dotProduct]
  funext k
  obtain ⟨a,ha⟩ := show Z.col k ∈ LinearMap.range (copies w) by
    rw [hc', LinearMap.mem_ker]
    exact col_ker hc k
  have he' (i : J) : Z k i = star (a i.1) * star (w i.2) := by
    have h : a i.1 * w i.2 = Z i k := congrFun ha i
    rw [← hz.apply, ← h, star_mul, mul_comm]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    he',phase,ite_self,one_mul,Pi.zero_apply,mul_assoc, ← Finset.mul_sum]
  have hsum : ∑ j, star (w j) * (∑ l, base T j l * v l) = 0 := hzero
  simp only [hsum,mul_zero,Finset.sum_const_zero]

end CutFour

