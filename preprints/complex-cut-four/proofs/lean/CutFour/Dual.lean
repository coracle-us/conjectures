import CutFour.Hidden
import CutFour.Optimal

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
namespace CutFour

/-- An objective centered at its attained minimum on the normalized section. -/
def offset (f : Out →ₗ[ℝ] ℝ) (T : Big) : Big →ₗ[ℝ] ℝ :=
  f.comp project - f (project T) • mass

def Least (f : Out →ₗ[ℝ] ℝ) (T : Big) : Prop :=
  ∀ X : Big, X.PosSemidef → Paired X → f (project T) ≤ f (project X)

variable (f : Out →ₗ[ℝ] ℝ) {T : Big}

theorem offset_apply (X : Big) :
    offset f T X = f (project X) - f (project T) * mass X := rfl

theorem offset_nonneg (h : Least f T) (X : Big) (hs : X ∈ shape)
    (hp : X.PosSemidef) : 0 ≤ offset f T X := by
  rcases (mass_nonneg hp).eq_or_lt with he|hm
  · rw [mass_zero hs hp he.symm, map_zero]
  have ha := h _ (hp.smul (inv_nonneg.mpr hm.le)) (paired_normalize hs hp hm)
  rw [map_smul,map_smul,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ hm] at ha
  rw [offset_apply]
  exact sub_nonneg.mpr ha

theorem dual (hp : T.PosSemidef) (ht : Paired T) (h : Least f T) :
    ∃ Z : Big, Z.PosSemidef ∧ Sparse Z ∧ T * Z = 0 ∧
      ∀ X ∈ shape, f (project X) - f (project T) * mass X = (Z * X).trace.re := by
  obtain ⟨Z,hz,he⟩ := CutSlater.positive_extension shape shape_one (fun _ hs => hs.1)
    (offset f T) (offset_nonneg f h)
  refine ⟨Z,hz,sparse_of_trace hz.isHermitian ?_,?_,he⟩
  · intro X hX h₁ h₂
    rw [← he X hX,offset_apply,h₁,h₂,map_zero,mul_zero,sub_zero]
  · apply CutSlater.zero_mul hp hz
    rw [← he T (shape_of hp ht), offset_apply,mass_one ht,mul_one,sub_self]

def atom {ι : Type} (v : ι → ℂ) := Matrix.vecMulVec v (star v)

theorem atom_psd {ι : Type} [Fintype ι] (v : ι → ℂ) : (atom v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

theorem unit_mul {a : ℂ} (h : ‖a‖ = 1) : a * star a = 1 := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one]

theorem phase_unit {s : ℂ} {u : N → ℂ} (hs : ‖s‖ = 1) (hu : ∀ i, ‖u i‖ = 1)
    (p : J) : ‖phase s u p‖ = 1 := by
  unfold phase
  split
  · rw [norm_mul,hs,hu,one_mul]
  · exact hu _

theorem atom_paired {s : ℂ} {u : N → ℂ} (hs : ‖s‖ = 1) (hu : ∀ i, ‖u i‖ = 1) :
    Paired (atom (phase s u)) := by
  refine ⟨fun p => unit_mul (phase_unit hs hu p), ?_, ?_⟩
  · intro i j
    change u i * star (u j) = s * u i * star (s * u j)
    rw [star_mul, show s * u i * (star (u j) * star s) = s * star s * (u i * star (u j)) by
      ring,unit_mul hs,one_mul]
  · intro i j
    change u i * star (s * u i) = u j * star (s * u j)
    rw [star_mul,star_mul,← mul_assoc,← mul_assoc,unit_mul (hu i),unit_mul (hu j)]

/-- Exact replacement of a minimizing matrix for an arbitrary observed objective. -/
theorem optimal_atom (hp : T.PosSemidef) (ht : Paired T) (h : Least f T) :
    ∃ X ∈ ordinaryAtoms 4, f X = f (project T) := by
  obtain ⟨Z,hz,hs,hc,he⟩ := dual f hp ht h
  obtain ⟨s,u,hs',hu,hx⟩ := optimal_contact hp ht hz.isHermitian hs hc
  let v := phase s u
  have ha : Paired (atom v) := atom_paired hs' hu
  refine ⟨project (atom v), ⟨v ∘ pick, fun _ => phase_unit hs' hu _, rfl⟩, ?_⟩
  specialize he _ (shape_of (atom_psd v) ha)
  have hz' : Z * atom v = 0 := by
    rw [atom,Matrix.mul_vecMulVec,show Z *ᵥ v = 0 from hx, Matrix.zero_vecMulVec]
  rw [mass_one ha,mul_one,hz',Matrix.trace_zero,Complex.zero_re] at he
  exact sub_eq_zero.mp he

end CutFour

