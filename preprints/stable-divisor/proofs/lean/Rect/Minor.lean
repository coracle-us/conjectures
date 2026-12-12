/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Block

/-!
# Minor Cayley identity
The formula is classical. We reduce the principal case to the full identity
in AlonTarsiConstants.Cayley, evaluated in Schur complement coordinates.
-/

open Finset MvPolynomial Matrix AlonTarsiConstants

noncomputable section
namespace Rect

variable {k n m : ℕ}

lemma agree_blocks (e : Fin k ⊕ Fin n ≃ Fin m) (P Q : MatPoly m)
    (h : ∀ (B : Matrix (Fin k) (Fin n) ℂ) (G : Matrix (Fin n) (Fin k) ℂ)
         (D : Matrix (Fin n) (Fin n) ℂ) [Invertible D],
       aeval (blockVars e (B * ⅟D * G) B G D) P =
       aeval (blockVars e (B * ⅟D * G) B G D) Q) :
    P = Q := by
  have H : (P - Q) * subdet (right e) = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_sub, map_zero, eval_subdet]
    let A := Matrix.of fun i j => x (e i, e j)
    change (_ - _) * A.toBlocks₂₂.det = 0
    by_cases hd : A.toBlocks₂₂.det = 0
    · rw [hd, mul_zero]
    let _ : Invertible A.toBlocks₂₂ :=
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)).invertible
    have H₀ := h A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂
    have H₁ := congrArg
      (eval (fun w : Cell k =>
        (A.toBlocks₁₁ - A.toBlocks₁₂ * ⅟(A.toBlocks₂₂) * A.toBlocks₂₁) w.1 w.2)) H₀
    rw [block_evaluate, block_evaluate, fromBlocks_toBlocks] at H₁
    have hx : (fun w : Cell m => A (e.symm w.1) (e.symm w.2)) = x := by
      ext w
      simp [A]
    rw [hx] at H₁
    rw [H₁, sub_self, zero_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right
    (subdet_ne _ (fun _ _ h0 => Sum.inr.inj (e.injective h0))))

def rising (r k : ℕ) := ∏ j ∈ range k, (r + j)

/-- Minor Cayley identity over ℂ, with an arbitrary ordered principal block. -/
theorem cayley_minor (e : Fin k ⊕ Fin n ≃ Fin m) (hk : 0 < k) (r : ℕ) :
    minorOp (left e) (detC m ^ (r + 1)) =
      C (rising (r + 1) k : ℂ) * detC m ^ r * subdet (right e) := by
  apply agree_blocks e
  intro B G D _
  rw [specialize_minor _ _ (deriv_block e _ _ _ _), map_pow,
    map_mul, map_mul, map_pow, block_tail, block_det,
    aeval_C, algebraMap_eq, mul_pow, ← map_pow, omega_C_mul,
    omega_detC_pow hk _ (by omega), Nat.add_sub_cancel]
  rw [rising, Nat.cast_prod, pow_succ, map_mul, map_pow]
  ring

end Rect
end
