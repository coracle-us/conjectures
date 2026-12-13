import Multiplier.Powers

/-! A positive summand of a pure maximally entangled output vanishes whenever
it has strictly smaller Schmidt number. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Multiplier
open Matrix Finset
open scoped Kronecker ComplexOrder

variable {d r : ℕ} {q : ℝ} {X Y : Op (Fin d) (Fin d)}

theorem vanishes (hk : r < d) (hx : Bound r X) (hy : Y.PosSemidef)
    (he : X + Y = q • P d) : X = 0 := by
  obtain ⟨m,M,hm,rfl⟩ := hx.ensemble
  obtain ⟨n,N,_,rfl⟩ := (positive_bound hy).ensemble
  have h : ∑ i, Schmidt.pureOp (Fin.append M N i) =
      ((q:ℂ) * (d:ℂ)⁻¹) • Schmidt.pureOp (1 : Ket (Fin d) (Fin d)) := by
    simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right]
    rw [P_schmidt,Schmidt.P,←smul_assoc,Complex.real_smul] at he
    exact he
  refine sum_eq_zero fun i _ => ?_
  have hi := Schmidt.scalar_summands (by omega) (Fin.append M N) h (Fin.castAdd n i)
  rw [Fin.append_left] at hi
  let c := (M i).trace / (d:ℂ)
  by_cases hc : c = 0
  · unfold c at hc; rw [hi,hc,zero_smul,pure_zero]
  · have hinv : c⁻¹ • M i = (1 : Ket (Fin d) (Fin d)) := by
      calc
        _ = c⁻¹ • (c • (1 : Ket (Fin d) (Fin d))) := congrArg (c⁻¹ • ·) hi
        _ = _ := inv_smul_smul₀ hc _
    have hr := (rank_scale_le c⁻¹ (M i)).trans (hm i)
    rw [hinv,rank_one,Fintype.card_fin] at hr
    omega

open scoped MatrixOrder in
theorem zero_of_positive_add {I : Type} {X Y : Matrix I I ℂ} (hx : X.PosSemidef)
    (hy : Y.PosSemidef) (he : X + Y = 0) : X = 0 :=
  le_antisymm (he ▸ le_add_of_nonneg_right hy.nonneg) hx.nonneg

variable {A B K L : Type}

/-- A real-linear operation that raises each Schmidt bound by at most a factor c. -/
def Gain [Fintype B] [Fintype L] (c : ℕ) (E : Op A B →ₗ[ℝ] Op K L) :=
  ∀ r : ℕ, ∀ X, Bound r X → Bound (r*c) (E X)

variable [Fintype A] [Fintype B] [Fintype K] [Fintype L]
variable {c : ℕ} {E : Op A B →ₗ[ℝ] Op K L}

theorem Gain.positive (hg : Gain c E) {X : Op A B} (hx : X.PosSemidef) :
    (E X).PosSemidef := (hg _ _ (positive_bound hx)).positive

def TraceBound (E : Op A B →ₗ[ℝ] Op K L) : Prop :=
  ∀ X, X.PosSemidef → (E X).trace.re ≤ X.trace.re

omit [Fintype A] [Fintype B] [Fintype K] [Fintype L] in
def appendMap (Y : Op K L) : Op A B →ₗ[ℝ] Op (A × K) (B × L) where
  toFun X := par X Y
  map_add' X X' := par_add_left X X' Y
  map_smul' a X := par_scale_left a X Y

omit [Fintype A] [Fintype B] [Fintype K] [Fintype L] in
def prependMap (X : Op A B) : Op K L →ₗ[ℝ] Op (A × K) (B × L) where
  toFun Y := par X Y
  map_add' Y Y' := par_add_right X Y Y'
  map_smul' a Y := par_scale_right a X Y

variable {R S : Type} [Fintype R] [Fintype S]

omit [Fintype R] in
theorem Gain.append {s : ℕ} {Y : Op K L} (hy : Bound s Y)
    {F : Op (A × K) (B × L) →ₗ[ℝ] Op R S} (hg : Gain c F) :
    Gain (s*c) (F.comp (appendMap Y)) := by
  intro r X hx
  rw [←Nat.mul_assoc]
  exact hg _ _ (hx.par hy)

end Multiplier
