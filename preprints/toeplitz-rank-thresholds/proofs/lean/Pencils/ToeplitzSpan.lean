import Pencils.ToeplitzInterpolation
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The span of the phase projectors

The multiplication of torus characters keeps their index set fixed.
A primitive root of order 2mᵢ+1 distinguishes all possible differences
in coordinate i. Finite interpolation recovers every Toeplitz table.
-/
noncomputable section
namespace Pencils.Cayley
open Matrix Finset
open scoped ComplexConjugate ComplexOrder

variable {ι : Type}

abbrev Torus (ι : Type) := {ζ : ι → ℂ // ∀ i, ‖ζ i‖ = 1}

def times (ζ η : Torus ι) : Torus ι :=
  ⟨fun i ↦ ζ.val i * η.val i,fun i ↦ by rw [norm_mul,ζ.property,η.property,one_mul]⟩

theorem unit_cancel {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  simp

theorem cancel_powers {z : ℂ} (hz : ‖z‖ = 1) {a b c d : ℕ}
    (h : z^a * conj (z^b) = z^c * conj (z^d)) : z^(a+d) = z^(c+b) := by
  have he (j : ℕ) : conj (z^j) * z^j = 1 := by
    rw [mul_comm,map_pow,← mul_pow,unit_cancel hz,one_pow]
  calc
    _ = (z^a * conj (z^b)) * (z^b * z^d) := by
      rw [pow_add,← mul_assoc, mul_assoc (z^a),he,mul_one]
    _ = (z^c * conj (z^d)) * (z^d * z^b) := by rw [h,mul_comm (z^b)]
    _ = _ := by rw [pow_add,← mul_assoc, mul_assoc (z^c),he,mul_one]

variable [Fintype ι] {m : ι → ℕ}

abbrev Mat (m : ι → ℕ) := Matrix (Grid m) (Grid m) ℂ

def outer {J : Type} (x : J → ℂ) : Matrix J J ℂ := Matrix.vecMulVec x (star x)

theorem outer_apply {J : Type} (x : J → ℂ) (i j : J) : outer x i j = x i * conj (x j) := rfl

def phase (m : ι → ℕ) (ζ : Torus ι) : Mat m := outer (evalPhase m ζ.val)

def table (m : ι → ℕ) (ζ : Torus ι) (p : Grid m × Grid m) : ℂ := phase m ζ p.1 p.2

def tables (m : ι → ℕ) : Submodule ℂ (Grid m × Grid m → ℂ) :=
  Submodule.span ℂ (Set.range (table m))

theorem table_product (ζ η : Torus ι) : ∃ ξ, table m ξ = table m ζ * table m η := by
  refine ⟨times ζ η,?_⟩
  funext p
  simp only [table,phase,outer_apply,evalPhase,times,mul_pow,prod_mul_distrib,map_mul,Pi.mul_apply]
  ring

theorem table_one : 1 ∈ tables m := by
  apply Submodule.subset_span
  refine ⟨⟨fun _ ↦ 1,fun _ ↦ norm_one⟩,?_⟩
  funext p
  simp [table,phase,outer_apply,evalPhase]

theorem table_closed : ∀ f ∈ tables m, ∀ g ∈ tables m, f*g ∈ tables m :=
  span_pointwise_closed (table m) table_product

variable [DecidableEq ι]

def probe (i : ι) (z : ℂ) (hz : ‖z‖ = 1) : Torus ι :=
  ⟨fun j ↦ if j = i then z else 1,fun j ↦ by by_cases h : j = i <;> simp [h,hz]⟩

theorem probe_eval (i : ι) (z : ℂ) (hz : ‖z‖ = 1) (x : Grid m) :
    evalPhase m (probe i z hz).val x = z ^ (x i).val := by
  rw [evalPhase,prod_eq_single i]
  · simp [probe]
  · intro j _ hj
    simp [probe,hj]
  · simp

theorem same_difference {x y u v : Grid m}
    (h : ∀ ζ : Torus ι, phase m ζ x y = phase m ζ u v) (i : ι) :
    (x i).val + (v i).val = (u i).val + (y i).val := by
  have hp := Complex.isPrimitiveRoot_exp (2*m i+1) (by omega)
  have hz := hp.norm'_eq_one (by omega)
  have hh := h (probe i _ hz)
  simp only [phase,outer_apply,probe_eval] at hh
  exact hp.pow_inj (by omega) (by omega) (cancel_powers hz hh)

theorem table_mem {M : Mat m} (h : MatrixToeplitz m M) :
    (fun p : Grid m × Grid m ↦ M p.1 p.2) ∈ tables m := by
  apply finite_interpolation _ table_one table_closed
  intro p q he
  exact h _ _ _ _ (same_difference fun ζ ↦ he (table m ζ) (Submodule.subset_span ⟨ζ,rfl⟩))

def matrixOf (f : Grid m × Grid m → ℂ) : Mat m := Matrix.of fun x y ↦ f (x,y)

omit [DecidableEq ι] in
theorem span_tables {f : Grid m × Grid m → ℂ} (hf : f ∈ tables m) :
    matrixOf f ∈ Submodule.span ℂ (Set.range (phase m)) := by
  let V := Submodule.span ℂ (Set.range (phase m))
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨ζ,rfl⟩ := h
    exact Submodule.subset_span ⟨ζ,rfl⟩
  | zero => exact V.zero_mem
  | add f g _ _ ih ik => exact V.add_mem ih ik
  | smul c f _ ih => exact V.smul_mem c ih

theorem toeplitz_span {M : Mat m} (h : MatrixToeplitz m M) :
    M ∈ Submodule.span ℂ (Set.range (phase m)) := span_tables (table_mem h)

omit [DecidableEq ι] in
theorem toeplitz_one (m : ι → ℕ) : MatrixToeplitz m 1 := by
  intro x y u v h
  have he : x = y ↔ u = v := by
    constructor
    · rintro rfl
      funext i
      have hi := h i
      exact Fin.ext (by omega)
    · rintro rfl
      funext i
      have hi := h i
      exact Fin.ext (by omega)
  simp only [Matrix.one_apply,he]

end Pencils.Cayley
