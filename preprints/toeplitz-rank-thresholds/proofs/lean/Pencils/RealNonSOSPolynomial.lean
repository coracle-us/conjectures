import Pencils.RealNonSOSModel
import Mathlib.Algebra.MvPolynomial.Eval

/-! An actual polynomial in the two real variables at each site. The
supported factors below have degree m i in every pair i. -/
noncomputable section
namespace Pencils.RealNonSOS
open MvPolynomial

variable {ι : Type} [Fintype ι] {m : ι → ℕ}

abbrev PolynomialOn (ι : Type) := MvPolynomial (ι × Bool) ℝ

def powerPair (m : ι → ℕ) (x : Grid m) : PolynomialOn ι :=
  ∏ i, X (i,false) ^ (m i - (x i).val) * X (i,true) ^ (x i).val

def factor (m : ι → ℕ) [DecidableEq ι] (b : Grid m → ℝ) : PolynomialOn ι :=
  ∑ x, C (b x) * powerPair m x

def coords (u v : ι → ℝ) (j : ι × Bool) := if j.2 then v j.1 else u j.1

theorem eval_powerPair (u v : ι → ℝ) (x : Grid m) :
    eval (coords u v) (powerPair m x) = evalReal m u v x := by
  simp [powerPair,evalReal,coords]

variable [DecidableEq ι] {H : Matrix (Grid m) (Grid m) ℝ}

def polynomial (m : ι → ℕ) (H : Matrix (Grid m) (Grid m) ℝ) : PolynomialOn ι :=
  ∑ x, ∑ y, C (H x y) * powerPair m x * powerPair m y

def SupportedSOS (m : ι → ℕ) (p : PolynomialOn ι) : Prop :=
  ∃ (n : ℕ) (b : Fin n → Grid m → ℝ), p = ∑ t, (factor m (b t))^2

theorem eval_factor (u v : ι → ℝ) (b : Grid m → ℝ) :
    eval (coords u v) (factor m b) = ∑ x, b x * evalReal m u v x := by
  simp only [factor,map_sum,map_mul,eval_C,eval_powerPair]

theorem eval_polynomial (u v : ι → ℝ) (H : Matrix (Grid m) (Grid m) ℝ) :
    eval (coords u v) (polynomial m H) = binaryValue m H u v := by
  simp only [polynomial,map_sum,map_mul,eval_C,eval_powerPair,expansion]

theorem polynomial_scaled (u v r : ι → ℝ) (H : Matrix (Grid m) (Grid m) ℝ) :
    eval (coords (r * u) (r * v)) (polynomial m H) =
      (∏ i, r i ^ (2*m i)) * eval (coords u v) (polynomial m H) := by
  rw [eval_polynomial,eval_polynomial,scaled]

theorem supported_to_binary (h : SupportedSOS m (polynomial m H)) :
    BinarySOS m (binaryValue m H) := by
  obtain ⟨n,b,hb⟩ := h
  refine ⟨n,b,?_⟩
  intro u v _
  rw [← eval_polynomial,hb]
  simp only [map_sum,map_pow,eval_factor]

end Pencils.RealNonSOS
