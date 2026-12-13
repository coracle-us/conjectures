/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Factor

/-!
# A finite family of multiples of the rectangular content

Apply a chain of leading principal minor operators in nonincreasing size.
The already extracted trailing determinants are constant at the next step.
-/

open Finset MvPolynomial Equiv AlonTarsiConstants
open scoped Nat
noncomputable section
namespace Rect

variable {m k j : ℕ}

/-- Independent of variables from the first k rows, in the needed sense. -/
def Clear (k : ℕ) (P : MatPoly m) := ∀ w : Cell m, w.1.val < k → pderiv w P = 0

lemma Clear.mono {P : MatPoly m} (h : Clear k P) (hle : j ≤ k) : Clear j P :=
  fun w hw => h w (lt_of_lt_of_le hw hle)

lemma Clear.mul {P Q : MatPoly m} (h : Clear k P) (g : Clear k Q) : Clear k (P * Q) := by
  intro w hw
  rw [pderiv_mul, h w hw, g w hw, mul_zero, zero_mul, add_zero]

lemma Clear.pow {P : MatPoly m} (h : Clear k P) (n : ℕ) : Clear k (P^n) := by
  intro w hw
  rw [pderiv_pow, h w hw, mul_zero]

lemma clear_const (m k : ℕ) (x : ℂ) : Clear k (C x : MatPoly m) :=
  fun _ _ => pderiv_C

lemma clear_prod {ι : Type} (s : Finset ι) (P : ι → MatPoly m) (h : ∀ i, Clear k (P i)) :
    Clear k (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact fun _ _ => pderiv_one
  | insert i s hi ih => rw [prod_insert hi]; exact (h i).mul ih

lemma clear_tail (m k : ℕ) : Clear k (tailDet m k) := by
  rw [tailDet, subdet, Matrix.det_apply]
  intro w hw
  rw [map_sum]
  refine sum_eq_zero fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have H : Clear k (∏ i, (Matrix.mvPolynomialX (Fin m) (Fin m) ℂ).submatrix
      (shift m k) (shift m k) (σ i) i) := by
    refine clear_prod _ _ fun i v hv => ?_
    apply pderiv_X_of_ne
    intro he
    change (shift m k (σ i), shift m k i) = v at he
    rw [← he] at hv
    simp [shift] at hv
  rw [pderiv_mul, H w hw]
  simp

def cutting (h : k ≤ m) : Fin k ⊕ Fin (m-k) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))

lemma cutting_right (h : k ≤ m) : right (cutting h) = shift m k := by
  funext i
  ext
  simp [cutting, right, shift]

lemma cutting_left (h : k ≤ m) (i : Fin k) :
    (left (cutting h) i).val < k := by simp [left, cutting]

lemma minor_step (hk : k ≤ m) (hk' : 0 < k) (r c : ℕ)
    {Q : MatPoly m} (hQ : Clear k Q) {a : ℤ}
    (h : Multiple a (C (c : ℂ) * (detC m ^ (r+1) * Q))) :
    Multiple a (C ((c * rising (r+1) k : ℕ) : ℂ) * (detC m ^ r * (tailDet m k * Q))) := by
  have H := h.minor (left (cutting hk))
  have hfree : ∀ i : Cell k, pderiv (embed (left (cutting hk)) i) (C (c : ℂ) * Q) = 0 :=
    fun i => ((clear_const m k c).mul hQ) _ (cutting_left hk i.1)
  rw [mul_left_comm, minorOp_mul_right _ _ _ hfree, cayley_minor _ hk',
    cutting_right] at H
  rw [tailDet, Nat.cast_mul, map_mul]
  convert H using 1
  ring

def blockCost (k b s : ℕ) := ∏ i ∈ range s, rising (b+i+1) k

theorem layer (hk : k ≤ m) (hk' : 0 < k) (b s c : ℕ)
    {Q : MatPoly m} (hQ : Clear k Q) {a : ℤ}
    (h : Multiple a (C (c : ℂ) * (detC m ^ (b+s) * Q))) :
    Multiple a (C ((c * blockCost k b s : ℕ) : ℂ) *
      (detC m ^ b * (tailDet m k ^ s * Q))) := by
  induction s generalizing c Q with
  | zero => simpa [blockCost] using h
  | succ s ih =>
    rw [← add_assoc] at h
    have hs := minor_step hk hk' _ _ hQ h
    have hc := ih _ ((clear_tail m k).mul hQ) hs
    rw [show blockCost k b (s+1) = blockCost k b s * rising (b+s+1) k
      by rw [blockCost, blockCost, prod_range_succ], pow_succ,
      mul_comm (blockCost _ _ _), ← mul_assoc c, mul_assoc (_ ^ s)]
    exact hc

def totalTo (n : ℕ → ℕ) (l : ℕ) := ∑ i ∈ range l, n i
def content (n : ℕ → ℕ) (l : ℕ) :=
  ∏ j ∈ range l, blockCost (j+1) (totalTo n (j+1)) (n (j+1))

theorem chain (n : ℕ → ℕ) (l : ℕ) (hℓ : l ≤ m) (c : ℕ)
    {Q : MatPoly m} (hQ : Clear l Q) {a : ℤ}
    (h : Multiple a (C (c : ℂ) * (detC m ^ totalTo n (l+1) * Q))) :
    Multiple a (C ((c * content n l : ℕ) : ℂ) * (residue m (l+1) n * Q)) := by
  induction l generalizing c Q with
  | zero => simpa [content, residue, totalTo, tailDet_zero] using h
  | succ l ih =>
    rw [show totalTo n (l+1+1) = totalTo n (l+1) + n (l+1)
      by rw [totalTo, totalTo, sum_range_succ]] at h
    have hs := layer hℓ (by omega) _ _ _ hQ h
    have hc := ih (by omega) _ ((((clear_tail m (l+1)).pow _).mul hQ).mono (by omega)) hs
    rw [content, prod_range_succ, residue, prod_range_succ,
      mul_comm (∏ j ∈ range l, blockCost (j+1) (totalTo n (j+1)) (n (j+1))),
      ← mul_assoc c, mul_assoc (∏ _ ∈ range (l+1), _)]
    exact hc

/-- A finite upper multiple. No primality, positivity or width-asymptotic
assumption on the multiplicities. -/
theorem chain_multiple (n : ℕ → ℕ) (l : ℕ) (hℓ : l ≤ m) (a : ℤ)
    (h : ∀ d : Table m, a ∣ signed (totalTo n (l+1)) d) :
    a ∣ ((content n l * fees m (l+1) n : ℕ) : ℤ) := by
  have hQ : Clear l (1 : MatPoly m) := fun _ _ => pderiv_one
  have hs := chain n l hℓ 1 hQ (a := a) (by simpa using Multiple.det h)
  apply residual_factor
  simpa using hs

end Rect
end
