import ThresholdAlign
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Rotation of the cyclic word and of the matrix indices -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
namespace Bell.Threshold

open Bell.Gauge
variable {n : ℕ}

theorem s_rotate (w : Word n) : s (w ∘ finRotate n) = s w := by
  cases n with
  | zero => rfl
  | succ n =>
    have hr : w ∘ finRotate (n+1) = Fin.snoc (Fin.tail w) (w 0) := by
      rw [Fin.snoc_eq_cons_rotate,Fin.cons_self_tail]
      rfl
    have hl : pauliProduct (Fin.snoc (Fin.tail w) (w 0)) =
        pauliProduct (Fin.tail w) * sigma (w 0) := by
      unfold pauliProduct
      rw [List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton]
      simp only [Fin.snoc_castSucc,Fin.snoc_last]
    have hu : pauliProduct w = sigma (w 0) * pauliProduct (Fin.tail w) := by
      rw [← pauli_cons,Fin.cons_self_tail]
    apply Complex.ofReal_injective
    rw [s_trace,s_trace,hr,hl,hu,Matrix.trace_mul_comm]

theorem s_rotations (k : ℕ) (w : Word n) : s (w ∘ (⇑((finRotate n)^k))) = s w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    exact (s_rotate (w ∘ (⇑((finRotate n)^k)))).trans ih

def shift (n k : ℕ) (α : Type) : Equiv.Perm (Fin n → α) :=
  ((finRotate n)^k).symm.arrowCongr (Equiv.refl α)

def bits (n k : ℕ) : Equiv.Perm (Unit × (Fin n → Fin 2)) :=
  Equiv.prodCongr (Equiv.refl _) (shift n k _)

theorem rotate_word (k : ℕ) (w : Word n) (p q : Fin n → Fin 2) :
    word (shift n k _ w) (shift n k _ p) (shift n k _ q) = word w p q :=
  Equiv.prod_comp ((finRotate n)^k) (fun i => sigma (w i) (p i) (q i))

theorem rotated_entry (k : ℕ) (p q : Unit × (Fin n → Fin 2)) :
    body (scalar n) (bits n k p) (bits n k q) = body (scalar n) p q := by
  rw [body]
  simp only [Matrix.sum_apply]
  conv_lhs => rw [← Equiv.sum_comp (shift n k (Fin 3))]
  apply Finset.sum_congr rfl
  intro w _
  have hs : s (shift n k (Fin 3) w) = s w := s_rotations k w
  change scalar n (shift n k _ w) p.1 q.1 * word (shift n k _ w) (shift n k _ p.2) (shift n k _ q.2) =
    scalar n w p.1 q.1 * word w p.2 q.2
  rw [rotate_word,scalar,scalar,hs]

theorem rotation (t : ℝ) (k : ℕ) :
    (singleState n t).submatrix (bits n k) (bits n k) = singleState n t := by
  ext p q : 1
  have hi : (1:Full Unit (Fin n)) (bits n k p) (bits n k q) =
      (1:Full Unit (Fin n)) p q := by simp [Matrix.one_apply]
  simp only [singleState,state,body_smul,submatrix_apply,Matrix.smul_apply,
    Matrix.add_apply,hi,rotated_entry]

def cut (g h k : ℕ) := (grouping g h).trans (bits (lengthOf g h) k)

theorem aligned (g h k : ℕ) (t : ℝ) :
    (singleState (lengthOf g h) t).submatrix (cut g h k) (cut g h k) = pairState g h t := by
  rw [← regrouped]
  exact congrArg (fun A => A.submatrix (grouping g h) (grouping g h))
    (rotation (n := lengthOf g h) t k)

end Bell.Threshold
