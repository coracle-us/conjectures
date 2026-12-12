import Cofactors

/-! # Invertibility and interpolation in a deleted-row system -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
namespace WBBoundary.Production
variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] {q i j : ι}

omit [Fintype ι] in
theorem not_site (q i : ι) (j : Others q) : swap q i j.val ≠ i := by
  rw [Ne,swap_apply_eq_iff,swap_apply_right]
  exact j.property

omit [Fintype ι] in
theorem all_other {j : ι} (hj : j ≠ i) (q : ι) : ∃ k : Others q, swap q i k.val = j := by
  refine ⟨⟨swap q i j,?_⟩,swap_apply_self _ _ _⟩
  rw [Ne,swap_apply_eq_iff,swap_apply_left]
  exact hj

omit [DecidableEq β] in
theorem mul_square (e : Others q ≃ β) (v : ι → Local β) (x : β → ℂ) (k : Others q) :
    (square e v *ᵥ (x ∘ e)) k = (v k.val).ofLp ⬝ᵥ x :=
  Fintype.sum_equiv e _ _ (fun _ => rfl)

omit [DecidableEq β] in
theorem cofactor_solve (e : Others q ≃ β) {v : ι → Local β}
    (hc : cofactor e i v ≠ 0) (u : ι → ℂ) :
    ∃ x : β → ℂ, ∀ j, j ≠ i → (v j).ofLp ⬝ᵥ x = u j := by
  have hd : (square e (v ∘ swap q i)).det ≠ 0 := right_ne_zero_of_mul hc
  obtain ⟨y,hy⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
      (fun k : Others q => u (swap q i k.val))
  refine ⟨y ∘ e.symm,fun j hj => ?_⟩
  obtain ⟨k,rfl⟩ := all_other hj q
  have he := mul_square e (v ∘ swap q i) (y ∘ e.symm) k
  rw [show (y ∘ e.symm) ∘ e = y by ext; simp,hy] at he
  exact he.symm

omit [DecidableEq β] in
theorem cofactor_ne (e : Others q ≃ β) {v : ι → Local β}
    (hc : ∀ x : β → ℂ, (∀ j, j ≠ i → (v j).ofLp ⬝ᵥ x = 0) → x = 0) :
    cofactor e i v ≠ 0 := by
  apply mul_ne_zero (by simp [sgn])
  intro h
  obtain ⟨y,hy,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have he : y ∘ e.symm = 0 := by
    apply hc
    intro j hj
    obtain ⟨k,rfl⟩ := all_other hj q
    have hm := mul_square e (v ∘ swap q i) (y ∘ e.symm) k
    rw [show (y ∘ e.symm) ∘ e = y by ext; simp,hz] at hm
    exact hm.symm
  apply hy
  funext k
  simpa using congrFun he (e k)

omit [Fintype β] [DecidableEq β] in
theorem cofactor_congr (e : Others q ≃ β) {v w : ι → Local β}
    (hc : ∀ j, j ≠ i → v j = w j) : cofactor e i v = cofactor e i w := by
  have he : square e (v ∘ swap q i) = square e (w ∘ swap q i) := by
    ext j k
    rw [square,square,Matrix.of_apply,Matrix.of_apply,Function.comp_apply,Function.comp_apply,
      hc _ (not_site q i j)]
  rw [cofactor,cofactor,he]

def transform (R : Mat β) (v : Local β) : Local β := WithLp.toLp 2 (v.ofLp ᵥ* R)

theorem cofactor_transform (e : Others q ≃ β) (i : ι) (R : Mat β) (v : ι → Local β) :
    cofactor e i (transform R ∘ v) = cofactor e i v * R.det := by
  have he : square e (transform R ∘ v ∘ swap q i) =
      square e (v ∘ swap q i) * R.submatrix e e := by
    ext j k
    symm
    rw [Matrix.mul_apply]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  unfold cofactor
  rw [Function.comp_assoc,he,Matrix.det_mul,Matrix.det_submatrix_equiv_self,mul_assoc]

end WBBoundary.Production
