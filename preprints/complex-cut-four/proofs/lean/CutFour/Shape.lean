import CutFour.Model

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
namespace CutFour

abbrev Out := Matrix (Fin 4) (Fin 4) ℂ
def pick : Fin 4 → J := ![(false,0),(false,1),(false,2),(true,0)]

def project : Big →ₗ[ℝ] Out where
  toFun T := T.submatrix pick pick
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def anchor : J := (false,0)
def mass : Big →ₗ[ℝ] ℝ :=
  Complex.reLm.comp (Matrix.entryLinearMap ℝ ℂ anchor anchor)

def shape : Submodule ℝ Big where
  carrier := {T | T.IsHermitian ∧ (∀ i, T i i = T anchor anchor) ∧
    (∀ i j, T (false,i) (false,j) = T (true,i) (true,j)) ∧
    ∀ i j, T (false,i) (true,i) = T (false,j) (true,j)}
  add_mem' := by
    rintro A B ⟨ha,hda,hba,hca⟩ ⟨hb,hdb,hbb,hcb⟩
    exact ⟨ha.add hb,fun i => congrArg₂ (· + ·) (hda i) (hdb i),
      fun i j => congrArg₂ (· + ·) (hba i j) (hbb i j),
      fun i j => congrArg₂ (· + ·) (hca i j) (hcb i j)⟩
  zero_mem' := ⟨Matrix.isHermitian_zero, fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  smul_mem' := by
    rintro r A ⟨ha,hda,hba,hca⟩
    exact ⟨ha.smul (star_trivial r), fun i => congrArg (r • ·) (hda i),
      fun i j => congrArg (r • ·) (hba i j),
      fun i j => congrArg (r • ·) (hca i j)⟩

variable {X T : Big}

theorem shape_one : (1 : Big) ∈ shape := by
  refine ⟨Matrix.isHermitian_one, ?_, ?_, ?_⟩
  · intro i; simp
  · intro i j; simp [Matrix.one_apply]
  · intro i j; simp

theorem shape_of (hp : T.PosSemidef) (ht : Paired T) : T ∈ shape :=
  ⟨hp.isHermitian, fun i => (ht.1 i).trans (ht.1 anchor).symm,ht.2⟩

theorem mass_one (ht : Paired T) : mass T = 1 := by
  change (T anchor anchor).re = 1
  rw [ht.1,Complex.one_re]

theorem diag_mass (hs : X ∈ shape) (hp : X.PosSemidef) (i : J) :
    X i i = (mass X : ℂ) := by
  rw [hs.2.1 i]
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp hp.diag_nonneg).2.symm

theorem mass_nonneg (hp : X.PosSemidef) : 0 ≤ mass X :=
  (Complex.nonneg_iff.mp (hp.diag_nonneg (i := anchor))).1

theorem mass_zero (hs : X ∈ shape) (hp : X.PosSemidef) (hm : mass X = 0) : X = 0 := by
  have hd (j : J) : X j j = 0 := by rw [diag_mass hs hp,hm,Complex.ofReal_zero]
  ext i j
  have hz : X *ᵥ Pi.single j (1 : ℂ) = 0 := by
    apply (hp.dotProduct_mulVec_zero_iff _).mp
    rw [← Pi.single_star, star_one, single_dotProduct,one_mul, Matrix.mulVec_single_one]
    exact hd j
  rw [Matrix.mulVec_single_one] at hz
  exact congrFun hz i

theorem paired_normalize (hs : X ∈ shape) (hp : X.PosSemidef) (hm : 0 < mass X) :
    Paired ((mass X)⁻¹ • X) := by
  refine ⟨?_,fun i j => congrArg ((mass X)⁻¹ • ·) (hs.2.2.1 i j),
    fun i j => congrArg ((mass X)⁻¹ • ·) (hs.2.2.2 i j)⟩
  intro i
  rw [Matrix.smul_apply, diag_mass hs hp, Complex.real_smul,Complex.ofReal_inv,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hm.ne')]

end CutFour

