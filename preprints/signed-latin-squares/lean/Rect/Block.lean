/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Partial

/-!
# Generic matrices with one free block

To differentiate in a principal block, keep the other three blocks fixed
and use the Schur complement as the coordinates for the free block.
-/

open Finset MvPolynomial Matrix AlonTarsiConstants

noncomputable section
namespace Rect

variable {k n m : ℕ}

def left (e : Fin k ⊕ Fin n ≃ Fin m) (i : Fin k) := e (Sum.inl i)
def right (e : Fin k ⊕ Fin n ≃ Fin m) (i : Fin n) := e (Sum.inr i)

lemma eval_subdet (x : Cell m → ℂ) (u : Fin n → Fin m) :
    eval x (subdet u) = (Matrix.of (fun i j => x (u i, u j))).det := by
  rw [subdet, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.mvPolynomialX]

lemma subdet_ne (u : Fin n → Fin m) (hu : Function.Injective u) : subdet u ≠ 0 := by
  intro h
  let x : Cell m → ℂ := fun w => (1 : Matrix (Fin m) (Fin m) ℂ) w.1 w.2
  have H := eval_subdet x u
  rw [h, map_zero] at H
  change 0 = (Matrix.submatrix (1 : Matrix (Fin m) (Fin m) ℂ) u u).det at H
  rw [submatrix_one _ hu, det_one] at H
  exact zero_ne_one H

def blockVars (e : Fin k ⊕ Fin n ≃ Fin m) (T : Matrix (Fin k) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin n) ℂ) (G : Matrix (Fin n) (Fin k) ℂ)
    (D : Matrix (Fin n) (Fin n) ℂ) (w : Cell m) : MatPoly k :=
  fromBlocks (Matrix.mvPolynomialX (Fin k) (Fin k) ℂ + T.map C)
    (B.map C) (G.map C) (D.map C) (e.symm w.1) (e.symm w.2)

variable (e : Fin k ⊕ Fin n ≃ Fin m) (T : Matrix (Fin k) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin n) ℂ) (G : Matrix (Fin n) (Fin k) ℂ)
    (D : Matrix (Fin n) (Fin n) ℂ)

lemma deriv_block (i : Cell k) (w : Cell m) :
    pderiv i (blockVars e T B G D w) = if w = embed (left e) i then 1 else 0 := by
  rcases i with ⟨i,j⟩
  rcases w with ⟨x,y⟩
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  cases x <;> cases y <;>
    simp [blockVars, left, embed, Matrix.mvPolynomialX, pderiv_X, Pi.single_apply]

lemma block_tail :
    aeval (blockVars e T B G D) (subdet (right e)) = C D.det := by
  rw [subdet, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.mvPolynomialX, right, blockVars]

lemma block_det [Invertible D] :
    aeval (blockVars e (B * ⅟D * G) B G D) (detC m) = C D.det * detC k := by
  let c : ℂ →+* MatPoly k := C
  let _ : Invertible (D.map c) := Invertible.map c.mapMatrix D
  have hinv : (⅟D).map c = ⅟(D.map c) := by
    symm
    apply invOf_eq_right_inv
    rw [← Matrix.map_mul, mul_invOf_self, Matrix.map_one _ (map_zero c) (map_one c)]
  rw [detC, AlgHom.map_det, ← det_submatrix_equiv_self e]
  have h : ((aeval (blockVars e (B * ⅟D * G) B G D)).mapMatrix
      (Matrix.mvPolynomialX (Fin m) (Fin m) ℂ)).submatrix e e =
      fromBlocks (Matrix.mvPolynomialX (Fin k) (Fin k) ℂ + (B * ⅟D * G).map c)
        (B.map c) (G.map c) (D.map c) := by
    ext i j
    simp [Matrix.mvPolynomialX, blockVars, c]
  rw [h, det_fromBlocks₂₂, Matrix.map_mul, Matrix.map_mul, hinv, add_sub_cancel_right,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

lemma block_evaluate (Y : Matrix (Fin k) (Fin k) ℂ) (P : MatPoly m) :
    eval (fun w => (Y - T) w.1 w.2) (aeval (blockVars e T B G D) P) =
    eval (fun w => (fromBlocks Y B G D) (e.symm w.1) (e.symm w.2)) P := by
  have H : ∀ w : Cell m, eval (fun v : Cell k => (Y - T) v.1 v.2) (blockVars e T B G D w) =
      (fromBlocks Y B G D) (e.symm w.1) (e.symm w.2) := by
    rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    cases x <;> cases y <;> simp [blockVars, Matrix.mvPolynomialX]
  induction P using MvPolynomial.induction_on with
  | C x => simp [algebraMap_eq]
  | add p q ih ih' => simp only [map_add, ih, ih']
  | mul_X p w ih => rw [map_mul, map_mul, map_mul, ih, aeval_X, eval_X, H]

end Rect
end
